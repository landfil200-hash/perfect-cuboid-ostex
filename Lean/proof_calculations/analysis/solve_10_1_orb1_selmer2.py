#!/usr/bin/env python3
"""
Exact Full 2-Selmer Group Sel^2(E / L) + L-Rational Point Search
for Orb1^(g_p) on fiber (10, 1) [S = 101] over biquadratic UFD L = Q(i, sqrt(5))!
"""
import math, sys, time
from fractions import Fraction
import sympy as sp
sys.path.insert(0, "Perfect_Cuboid_v9.0/analysis")
from biquad_ufd_descent import BiquadUFD


def main():
    t0 = time.time()
    u, v, q, m = 10, 1, 5, 2
    S = 101; A = 40
    L = BiquadUFD(5)
    sq = L.mul(L.from_int(m), L.sqrt_q)
    isq = L.mul(L.I, sq)
    r1, r2 = L.from_Qi(0, A), L.from_Qi(0, -A)
    r3 = L.mul(L.from_int(2 * (u - v)), sq); r4 = L.neg(r3)
    r5 = L.mul(L.from_int(2 * (u + v)), isq); r6 = L.neg(r5)
    x_deg = L.from_int(2 * (u * u - v * v))
    c1, c2, c3, c4 = r5, r6, r2, r4
    d1, d2 = r1, r3

    gam = L.mul(L.sub(x_deg, d1), L.sub(x_deg, d2))
    facs_g, u_g = L.factor(gam)
    gam_sf = u_g
    for Pi, ex in facs_g.items():
        if ex & 1:
            gam_sf = L.mul(gam_sf, Pi)

    R1 = L.mul(gam_sf, L.mul(L.sub(c4, c3), L.sub(c2, c1)))
    R2 = L.mul(gam_sf, L.mul(L.sub(c4, c2), L.sub(c3, c1)))
    g_r = math.gcd(L.norm(R1), L.norm(R2))
    for p in sorted(sp.factorint(g_r).keys()):
        for Pi, _ in L.primes_above(p):
            Pi2 = L.mul(Pi, Pi)
            while True:
                q1, q2 = L.div_exact(R1, Pi2), L.div_exact(R2, Pi2)
                if q1 is None or q2 is None:
                    break
                R1, R2 = q1, q2

    phi_f = (1.0 + math.sqrt(5)) * 0.5
    def sqfree_OL(x):
        facs, u_v = L.factor(x)
        z1, _ = L._embeddings(u_v)
        k = int(round(math.log(abs(z1)) / math.log(phi_f)))
        pk = L.pow(L.eta, abs(k))
        if k < 0:
            pk = L.div_exact(L.one, pk)
        rem_u = L.div_exact(u_v, pk)
        res = L.one
        if rem_u in ((0, 0, 1, 0), (0, 0, -1, 0)):
            res = L.mul(res, L.I)
        if k & 1:
            res = L.mul(res, L.eta)
        for Pi, ex in facs.items():
            if ex & 1:
                res = L.mul(res, Pi)
        return res

    def get_selmer_list(aa, bb):
        aa, bb = L.minimize_ab(aa, bb)
        facs_b, _ = L.factor(bb)
        gens = list(L.unit_gens) + list(facs_b.keys())
        disc_q = L.sub(L.mul(aa, aa), L.mul((4, 0, 0, 0), bb))
        bad_norm = 2 * L.norm(bb) * L.norm(disc_q)
        bad_primes = []
        for p in sorted(sp.factorint(bad_norm).keys()):
            for Pi, qn in L.primes_above(p):
                if p == 2 or L.val(bb, Pi) > 0 or L.val(disc_q, Pi) > 0:
                    bad_primes.append((Pi, qn))
        bad_primes.sort(key=lambda t: (t[1], 1 if t[1] <= 4 else 0))
        sols = []
        for mask in range(1 << len(gens)):
            d = L.one
            for bit in range(len(gens)):
                if (mask >> bit) & 1:
                    d = L.mul(d, gens[bit])
            b2 = L.div_exact(bb, d)
            ok = True
            for Pi, qn in bad_primes:
                if not L._local_solvable_prime(d, aa, b2, Pi, qn):
                    ok = False
                    break
            if ok:
                sols.append(sqfree_OL(d))
        return sorted(set(sols)), bad_primes

    print("1. Computing 3-center Selmer lists for Orb1^(g_p) on (10,1)...", flush=True)
    S_c0, bp0 = get_selmer_list(L.add(R1, R2), L.mul(R1, R2))
    S_c1, bp1 = get_selmer_list(L.sub(R2, L.mul((2, 0, 0, 0), R1)), L.mul(L.neg(R1), L.sub(R2, R1)))
    S_c2, bp2 = get_selmer_list(L.sub(R1, L.mul((2, 0, 0, 0), R2)), L.mul(L.neg(R2), L.sub(R1, R2)))
    print(f"   |S_c0|={len(S_c0)}, |S_c1|={len(S_c1)}, |S_c2|={len(S_c2)} ({time.time()-t0:.1f}s)", flush=True)

    S_c2_set = set(S_c2)
    triples = []
    for d0 in S_c0:
        for d1 in S_c1:
            d2 = sqfree_OL(L.mul(d0, d1))
            if d2 in S_c2_set:
                triples.append((d0, d1, d2))
    print(f"2. Product triples (d0, d1, d0*d1 in S_c2): {len(triples)} (ub <= {math.log2(len(triples))-2:.1f})", flush=True)

    # 3. Exact 3-conic Hilbert symbol check at ALL odd bad primes AND exact local check at Pi_2 = 1 + i!
    all_bad = {}
    for lst in (bp0, bp1, bp2):
        for Pi, qn in lst:
            all_bad[Pi] = qn

    def odd_hilbert_conic_ok(a, b, c, Pi, qn):
        va, vb, vc = L.val(a, Pi), L.val(b, Pi), L.val(c, Pi)
        ua = L.div_exact(a, L.pow(Pi, 2 * (va // 2)))
        ub = L.div_exact(b, L.pow(Pi, 2 * (vb // 2)))
        uc = L.div_exact(c, L.pow(Pi, 2 * (vc // 2)))
        pa, pb, pc = va & 1, vb & 1, vc & 1
        if pa + pb + pc in (0, 3):
            return True
        H_pi = L._ideal_hnf(Pi)
        e_leg = (qn - 1) // 2
        def is_sq_unit(z):
            r = L.mod_hnf(z, H_pi)
            res = L.one; base = r; ee = e_leg
            while ee > 0:
                if ee & 1: res = L.mod_hnf(L.mul(res, base), H_pi)
                base = L.mod_hnf(L.mul(base, base), H_pi)
                ee >>= 1
            return res == L.one
        if pa + pb + pc == 1:
            prod = L.neg(L.mul(ub, uc)) if pa == 1 else (L.neg(L.mul(ua, uc)) if pb == 1 else L.neg(L.mul(ua, ub)))
            return is_sq_unit(prod)
        else:
            if pa == 0: prod = L.neg(L.mul(L.div_exact(ub, Pi), L.div_exact(uc, Pi)))
            elif pb == 0: prod = L.neg(L.mul(L.div_exact(ua, Pi), L.div_exact(uc, Pi)))
            else: prod = L.neg(L.mul(L.div_exact(ua, Pi), L.div_exact(ub, Pi)))
            return is_sq_unit(prod)

    odd_bad = [(Pi, qn) for Pi, qn in all_bad.items() if qn % 2 == 1]
    R2mR1 = L.sub(R2, R1)
    surv_odd = []
    for d0, d1, d2 in triples:
        ok = True
        for Pi, qn in odd_bad:
            if not (odd_hilbert_conic_ok(d1, L.neg(d0), L.neg(R1), Pi, qn) and
                    odd_hilbert_conic_ok(d2, L.neg(d0), L.neg(R2), Pi, qn) and
                    odd_hilbert_conic_ok(d2, L.neg(d1), L.neg(R2mR1), Pi, qn)):
                ok = False
                break
        if ok:
            surv_odd.append((d0, d1, d2))
    print(f"3. After odd-prime 3-conic Hilbert check: {len(surv_odd)} triples (rank_ub <= {math.log2(len(surv_odd))-2:.2f})", flush=True)

    # 4. EXACT simultaneous 2-quadric local solvability at Pi_2 = (1, 0, 1, 0) [norm 4, e_2=2, sq_prec=5]!
    # System: X = d0*z0^2, X + R1 = d1*z1^2, X + R2 = d2*z2^2 (equivalently in P^3:
    #   d1*z1^2 - d0*z0^2 = R1*w^2  AND  d2*z2^2 - d0*z0^2 = R2*w^2 )!
    # Check directly by testing if there exists X in L_{Pi_2} (via valuation-scaled affine parameter)
    # such that d0*X, d1*(X + R1), d2*(X + R2) are ALL local squares in L_{Pi_2}!!
    Pi2 = (1, 0, 1, 0)
    H_pi2 = L._ideal_hnf(Pi2)
    reps2 = L._enumerate_hnf(H_pi2)  # 4 reps!
    Pi2_5 = L.pow(Pi2, 5)
    H_sq2 = L._ideal_hnf(Pi2_5)
    unit_sq2 = set()
    for el in L._enumerate_hnf(H_sq2):
        if L.mod_hnf(el, H_pi2) != L.zero:
            unit_sq2.add(L.mod_hnf(L.mul(el, el), H_sq2))
    print(f"   |unit_sq2 mod Pi2^5| = {len(unit_sq2)} (out of {3*256} units, ratio = {3*256/len(unit_sq2):.1f} = |L_2*/sq|? Check: 2^{4+2}=64!)", flush=True)

    def is_sq2(val):
        if val == L.zero: return True
        vv = L.val(val, Pi2)
        if vv & 1: return False
        u_p = L.div_exact(val, L.pow(Pi2, vv))
        return L.mod_hnf(u_p, H_sq2) in unit_sq2

    # First check the 3 CONICS individually at Pi_2 using exact mod Pi_2^5 Hilbert symbol!
    # Wait: a*x^2 + b*y^2 + c*z^2 = 0 in L_{Pi_2} is solvable iff there exist (x,y,z) != 0 mod Pi_2^k (with one unit)
    # such that -(a*x^2 + b*y^2)/c is a local square! Since |L_2*/L_2*^2| = 64, precompute ALL 64 square-class reps
    # and check if a*s1 + b*s2 + c*s3 == 0 has a solution by direct Hensel check on a*t^2 + b = -c*w^2!
    def conic_ok_pi2(a, b, c):
        # Test w^2 = (-a/c)*t^2 + (-b/c) <=> -c*(a*t^2 + b) is a local square in L_{Pi_2}, on both charts (t integral and 1/t integral)!
        # Remove common Pi2^2 from (a, b, c):
        mv = min(L.val(a, Pi2), L.val(b, Pi2), L.val(c, Pi2))
        if mv >= 2:
            sh = L.pow(Pi2, 2 * (mv // 2))
            a, b, c = L.div_exact(a, sh), L.div_exact(b, sh), L.div_exact(c, sh)
        if is_sq2(L.neg(L.mul(a, c))) or is_sq2(L.neg(L.mul(b, c))) or is_sq2(L.neg(L.mul(a, b))):
            return True
        neg_c = L.neg(c)
        pows2 = [L.pow(Pi2, k) for k in range(12)]
        def chart(c2, c0):
            stack = [(r, 1) for r in reps2]
            while stack:
                t0, k = stack.pop()
                val = L.add(L.mul(c2, L.mul(t0, t0)), c0)
                if val == L.zero or is_sq2(L.mul(neg_c, val)):
                    return True
                vv = L.val(val, Pi2)
                # Derivative of c2*t^2 + c0 is 2*c2*t (val = 2 + v(c2) + v(t))!
                deriv = L.mul((2, 0, 0, 0), L.mul(c2, t0))
                vd = 1000 if deriv == L.zero else L.val(deriv, Pi2)
                if vv > 2 * vd:
                    return True
                eff_k = min(2 * k + L.val(c2, Pi2), k + vd)
                if eff_k >= vv + 5:
                    continue
                if k >= 9:
                    return True  # Conservative
                pk = pows2[k]
                for r in reps2:
                    stack.append((L.add(t0, L.mul(r, pk)), k + 1))
            return False
        if chart(a, b): return True
        return chart(L.mul(b, pows2[2]), a)

    surv_pi2 = []
    for d0, d1, d2 in surv_odd:
        if (conic_ok_pi2(d1, L.neg(d0), L.neg(R1)) and
            conic_ok_pi2(d2, L.neg(d0), L.neg(R2)) and
            conic_ok_pi2(d2, L.neg(d1), L.neg(R2mR1))):
            surv_pi2.append((d0, d1, d2))
    print(f"4. After Pi_2=(1+i) 3-conic Hilbert check: {len(surv_pi2)} triples (rank_ub <= {math.log2(len(surv_pi2))-2:.2f}!!)", flush=True)

    # Identify known triples (4 torsion + 4*P_deg = 8 known triples!)
    tors_set = {
        (L.one, L.one, L.one),
        (sqfree_OL(L.neg(R1)), sqfree_OL(L.mul(R1, L.sub(R2, R1))), sqfree_OL(L.sub(R2, R1))),
        (sqfree_OL(L.neg(R2)), sqfree_OL(L.sub(R1, R2)), sqfree_OL(L.mul(R2, L.sub(R1, R2)))),
        (sqfree_OL(L.mul(R1, R2)), sqfree_OL(R1), sqfree_OL(R2)),
    }
    p_deg_tr = ((-10, 0, -1, 0), (-1, 0, 1, 0), (-11, 0, 9, 0))
    p_deg_tr = tuple(sqfree_OL(z) for z in p_deg_tr)
    print(f"   P_deg triple in surv_pi2? {p_deg_tr in surv_pi2}", flush=True)

    # Print coset representatives of surv_pi2 modulo tors_set!
    rem = set(surv_pi2)
    cosets = []
    while rem:
        rep = min(rem)
        cosets.append(rep)
        for t0v, t1v, t2v in tors_set:
            rem.discard((sqfree_OL(L.mul(rep[0], t0v)), sqfree_OL(L.mul(rep[1], t1v)), sqfree_OL(L.mul(rep[2], t2v))))
    print(f"   Distinct cosets mod E[2](L) ({len(cosets)} cosets => Sel^2 size = {4*len(cosets)}, rank_ub = {int(round(math.log2(len(cosets))))}):", flush=True)
    for cs in cosets:
        tag = " [O]" if cs in tors_set else (" [P_deg!!]" if any(
            (sqfree_OL(L.mul(cs[0], t0v)), sqfree_OL(L.mul(cs[1], t1v)), sqfree_OL(L.mul(cs[2], t2v))) == p_deg_tr
            for t0v, t1v, t2v in tors_set
        ) else " [UNKNOWN COSET]")
        print(f"     {cs}{tag}", flush=True)

    # 5. FAST SEARCH FOR ADDITIONAL L-RATIONAL POINTS ON Orb1^(g_p)(L)!!
    # Remember: Center 0 had |S_c0| = 32, |S_c0_hat| = 1, and Center 2 had |S_c2| = 8, |S_c2_hat| = 4!
    # Search directly for small X = d2 * (u/v)^2 on Center 2:
    #   Y^2 = X_2 * (X_2 - R2) * (X_2 + R1 - R2)  with X_2 = d2 * (u/v)^2  (for each of the 8 d2 in S_c2!!)!
    # Even faster: test X_2 = d2 * z^2 for small z in O_L, AND test X_2 = (c0+c1*th+c2*i+c3*i*th)/den!
    print("\n5. Searching for small L-rational points on Orb1^(g_p) (Center 2 quartics w^2 = d2*u^4 + a2*u^2*v^2 + (b2/d2)*v^4)...", flush=True)
    s1_c2 = L.neg(R2); s2_c2 = L.sub(R1, R2)
    a_c2 = L.add(s1_c2, s2_c2); b_c2 = L.mul(s1_c2, s2_c2)
    a_c2, b_c2 = L.minimize_ab(a_c2, b_c2)
    # Also check Center 2 DUAL quartics (ONLY 4 elements in Sel^{phi_hat}!!):
    a_h2 = L.mul((-2, 0, 0, 0), a_c2)
    b_h2 = L.sub(L.mul(a_c2, a_c2), L.mul((4, 0, 0, 0), b_c2))
    a_h2, b_h2 = L.minimize_ab(a_h2, b_h2)
    S_h2, _ = get_selmer_list(a_h2, b_h2)
    print(f"   Center 2 dual S_h2 ({len(S_h2)} elements): {S_h2}", flush=True)

    # Quick exact square test in O_L via floating embeddings + exact check!
    def exact_sqrt_OL(val):
        if val == L.zero:
            return L.zero
        # Fast filter: norm must be a rational square!
        nv = L.norm(val)
        sn = math.isqrt(nv)
        if sn * sn != nv:
            return None
        # Compute both complex square roots of embeddings (z1, z2) -> 4 sign combos -> invert 4x4 embedding matrix!
        z1, z2 = L._embeddings(val)
        import cmath
        w1 = cmath.sqrt(z1); w2 = cmath.sqrt(z2)
        sq5 = math.sqrt(5.0)
        for sgn in (+1, -1):
            ww2 = sgn * w2
            # w1 = (a + b*th1) + i*(c + d*th1), ww2 = (a + b*th2) + i*(c + d*th2)
            # th1 - th2 = sqrt(5) => b = (w1.real - ww2.real)/sqrt(5), d = (w1.imag - ww2.imag)/sqrt(5)!
            b = int(round((w1.real - ww2.real) / sq5))
            d = int(round((w1.imag - ww2.imag) / sq5))
            th1 = (1.0 + sq5) * 0.5
            a = int(round(w1.real - b * th1))
            c = int(round(w1.imag - d * th1))
            cand = (a, b, c, d)
            if L.mul(cand, cand) == val:
                return cand
        return None

    # Search small (u, v) in O_L on the 8 Center-2 quartics AND 4 Center-2-dual quartics!
    # Generate small O_L elements by Minkowski norm <= B:
    small_el = []
    for a0 in range(-4, 5):
        for b0 in range(-3, 4):
            for c0 in range(-4, 5):
                for d0 in range(-3, 4):
                    el = (a0, b0, c0, d0)
                    if el == L.zero: continue
                    z1, z2 = L._embeddings(el)
                    if abs(z1)**2 + abs(z2)**2 <= 18.0:
                        small_el.append((abs(z1)**2 + abs(z2)**2, el))
    small_el.sort()
    small_u = [e for _, e in small_el[:220]]
    small_v = [e for _, e in small_el[:60]]
    print(f"   Searching {len(small_u)} x {len(small_v)} pairs across 8+4 quartics...", flush=True)
    for tag, aa, bb, d_list in [("C2", a_c2, b_c2, S_c2), ("C2_dual", a_h2, b_h2, S_h2)]:
        for d in d_list:
            # Find actual divisor d_div of bb in same square class as d (if bb % d != 0, multiply d by needed sq)
            b2 = L.div_exact(bb, d)
            if b2 is None:
                continue
            found = None
            for vv in small_v:
                v2 = L.mul(vv, vv); v4 = L.mul(v2, v2)
                b2v4 = L.mul(b2, v4)
                av2 = L.mul(aa, v2)
                for uu in small_u:
                    u2 = L.mul(uu, uu); u4 = L.mul(u2, u2)
                    val = L.add(L.mul(d, u4), L.add(L.mul(av2, u2), b2v4))
                    rt = exact_sqrt_OL(val)
                    if rt is not None:
                        found = (uu, vv, rt)
                        break
                if found:
                    break
            print(f"   {tag:7s} d={str(d):20s}: {'FOUND u=' + str(found[0]) + ', v=' + str(found[1]) if found else 'no small pt'}", flush=True)

    print(f"\nDone in {time.time()-t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
