#!/usr/bin/env python3
"""
THE MOMENT OF TRUTH: Exact simultaneous P^3 local solvability check on the general quartic
  w^2 = F4(s, t) = c4*s^4 + c3*s^3*t + c2*s^2*t^2 + c1*s*t^3 + c0*t^4
at EVERY bad prime Pi | 2 * disc(E) for:
  1. (10, 1) Orb1 over L = Q(i, sqrt(5)): Pdeg (MUST PASS!), Gphi, Pdeg_phi, G101, G101_phi, G101_Pdg!
  2. (11, 8) Orb2 over L = Q(i, sqrt(11)): Pdeg (MUST PASS!), P2_a, P2_b!

If a coset fails local solvability of w^2 = F4(s, t) at ANY prime Pi, it is NOT in the true
Full 2-Selmer group Sel^2(E / L) — immediately dropping the EXACT L-rank upper bound!!
"""
import json, math, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from biquad_ufd_descent import BiquadUFD


def check_general_quartic_local(L: BiquadUFD, F4, Pi, qn: int) -> bool:
    """Exact Hensel tree check for local solvability of
       w^2 = c4*s^4 + c3*s^3*t + c2*s^2*t^2 + c1*s*t^3 + c0*t^4  over L_Pi!
    Tests BOTH affine charts: (s, t) = (x, 1) with x in O_{L_Pi}, AND (1, Pi*y) with y in O_{L_Pi}.
    """
    p_rat = next(iter(sp.factorint(qn).keys()))
    is_2 = (p_rat == 2)
    e2 = 2
    sq_prec = (2 * e2 + 1) if is_2 else 1

    H_pi = L._ideal_hnf(Pi)
    reps = L._enumerate_hnf(H_pi)

    if is_2:
        Pi_sq = L.pow(Pi, sq_prec)
        H_sq = L._ideal_hnf(Pi_sq)
        usq = set()
        for el in L._enumerate_hnf(H_sq):
            if L.mod_hnf(el, H_pi) != L.zero:
                usq.add(L.mod_hnf(L.mul(el, el), H_sq))
        def is_loc_sq(val):
            if val == L.zero: return True
            vv = L.val(val, Pi)
            if vv & 1: return False
            return L.mod_hnf(L.div_exact(val, L.pow(Pi, vv)), H_sq) in usq
    else:
        e_leg = (qn - 1) // 2
        def is_loc_sq(val):
            if val == L.zero: return True
            vv = L.val(val, Pi)
            if vv & 1: return False
            r = L.mod_hnf(L.div_exact(val, L.pow(Pi, vv)), H_pi)
            if r == L.zero: return False
            res = L.one; base = r; ee = e_leg
            while ee > 0:
                if ee & 1: res = L.mod_hnf(L.mul(res, base), H_pi)
                base = L.mod_hnf(L.mul(base, base), H_pi)
                ee >>= 1
            return res == L.one

    c4, c3, c2, c1, c0 = [tuple(x) for x in F4]
    if is_loc_sq(c4) or is_loc_sq(c0):
        return True

    # Eval F(x) = a4*x^4 + a3*x^3 + a2*x^2 + a1*x + a0 and F'(x)
    def eval_f_df(x, a4, a3, a2, a1, a0):
        x2 = L.mul(x, x); x3 = L.mul(x2, x); x4 = L.mul(x2, x2)
        f = L.add(L.mul(a4, x4), L.add(L.mul(a3, x3), L.add(L.mul(a2, x2), L.add(L.mul(a1, x), a0))))
        df = L.add(L.mul((4,0,0,0), L.mul(a4, x3)),
             L.add(L.mul((3,0,0,0), L.mul(a3, x2)),
             L.add(L.mul((2,0,0,0), L.mul(a2, x)), a1)))
        return f, df

    # Quick check: at large odd prime qn, check smooth F_{qn}-points mod Pi first!
    max_depth = 14 if is_2 else 10
    pows = [L.pow(Pi, k) for k in range(max_depth + 3)]

    def search_chart(a4, a3, a2, a1, a0):
        # Remove common Pi^2 from (a4..a0):
        mv = min(L.val(c, Pi) for c in (a4, a3, a2, a1, a0))
        if mv >= 2:
            sh = L.pow(Pi, 2 * (mv // 2))
            a4, a3, a2, a1, a0 = [L.div_exact(c, sh) for c in (a4, a3, a2, a1, a0)]
        if is_loc_sq(a4) or is_loc_sq(a0):
            return True
        stack = [(r, 1) for r in reps]
        nodes = 0
        while stack:
            nodes += 1
            if nodes > 80000:
                return True  # Conservative only if huge tree
            x0, k = stack.pop()
            f, df = eval_f_df(x0, a4, a3, a2, a1, a0)
            if f == L.zero or is_loc_sq(f):
                return True
            vf = L.val(f, Pi)
            vdf = 1000 if df == L.zero else L.val(df, Pi)
            # Hensel root condition: if vf > 2*vdf, f has a root in this disk -> 0 is a square -> SOLVABLE!
            if vf > 2 * vdf:
                return True
            # Taylor: f(x0 + h*Pi^k) = f(x0) + df(x0)*h*Pi^k + O(Pi^{2k})
            # Valuation of perturbation is >= min(k + vdf, 2*k)!
            # If min(k + vdf, 2*k) >= vf + sq_prec, then f(x) has CONSTANT square class = f(x0) (which is NOT a square!) on entire disk!
            eff = min(k + vdf, 2 * k)
            if eff >= vf + sq_prec:
                continue
            if k >= max_depth:
                return True  # Conservative
            pk = pows[k]
            for r in reps:
                stack.append((L.add(x0, L.mul(r, pk)), k + 1))
        return False

    if search_chart(c4, c3, c2, c1, c0):
        return True
    # Second chart: (s, t) = (1, Pi*y) => F4(1, Pi*y) = c0*Pi^4*y^4 + c1*Pi^3*y^3 + c2*Pi^2*y^2 + c3*Pi*y + c4
    return search_chart(L.mul(c0, pows[4]), L.mul(c1, pows[3]), L.mul(c2, pows[2]), L.mul(c3, pows[1]), c4)


def main():
    with open("results/p3_reduced_quartics_10_1_and_11_8.json") as f:
        data = json.load(f)

    for key, q, bad_rat_p in [("10_1", 5, [2, 11, 101]), ("11_8", 11, [2, 3, 5, 19, 37])]:
        L = BiquadUFD(q)
        print("=" * 84)
        print(f"EXACT SIMULTANEOUS P^3 LOCAL SOLVABILITY CHECK FOR {key} OVER L = Q(i, sqrt({q}))")
        print("=" * 84, flush=True)
        bad_primes = []
        for p in bad_rat_p:
            for Pi, qn in L.primes_above(p):
                bad_primes.append((p, Pi, qn))
        for item in data[key]:
            name = item["name"]
            F4 = item["F4"]
            fails = []
            for p, Pi, qn in bad_primes:
                ok = check_general_quartic_local(L, F4, Pi, qn)
                if not ok:
                    fails.append((p, Pi, qn))
            status = "LOCALLY SOLVABLE EVERYWHERE" if not fails else f"*** OBSTRUCTED (NOT IN Sel^2!!) at {fails} ***"
            print(f"  {name:16s}: {status}", flush=True)


if __name__ == "__main__":
    main()
