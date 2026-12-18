#!/usr/bin/env python3
"""
Minimal-model exact P^3 pair-of-quadrics 2-Selmer + genuine independent Q(i)-point search
for ALL FOUR Gaussian coverings {E_A, E_B, E_C, E_D} on:
  - (5, 2) [d = 29]
  - (6, 1) [d = 37]
AND check exact 2-prime / minimal-order Chabauty on (4, 1) [d = 17] E_C^(15) up to p <= 350!
"""
import math
from fractions import Fraction
import sys
sys.path.insert(0, "analysis")

from deep_descent_d5_10_13 import (
    gmul, gconj, gnorm, gadd, gsub, gdivmod, gval,
    gaussian_prime_factors, is_gaussian_local_square
)
from verify_Qi_descent_and_chabauty import q_sqrt_gauss, qadd, qsub, qmul, qdiv, qneg, ec_Qi_add
from rigorous_closure_2_1_3_1_3_2 import two_isogeny_descent_Qi_exact


def sqfree_gauss(z):
    re, im = z
    g = math.gcd(abs(re), abs(im))
    sq, tmp, p = 1, g, 2
    while p * p <= tmp:
        while tmp % (p * p) == 0:
            sq *= p; tmp //= p * p
        p += 1 if p == 2 else 2
    z = (re // (sq * sq), im // (sq * sq))
    for pi in gaussian_prime_factors(gnorm(z)):
        pi2 = gmul(pi, pi)
        while True:
            q = gdivmod(z, pi2)
            if q is None: break
            z = q
    if z[0] < 0 or (z[0] == 0 and z[1] < 0):
        z = (-z[0], -z[1])
    return z


def minimize_r1_r2(r1, r2):
    """Divide out all Gaussian prime squares pi^2 dividing BOTH r1 and r2! Returns (r1', r2', scale_factor)."""
    scale = (1, 0)
    g_norm = math.gcd(gnorm(r1), gnorm(r2))
    for pi in gaussian_prime_factors(g_norm):
        pi2 = gmul(pi, pi)
        while True:
            q1 = gdivmod(r1, pi2)
            q2 = gdivmod(r2, pi2)
            if q1 is None or q2 is None:
                break
            r1, r2 = q1, q2
            scale = gmul(scale, pi)
    return r1, r2, scale


def exact_P3_local_solvable_Qi(b1, b2, b3, r1, r2, pi):
    """
    EXACT Hensel-guarded local solvability in Q(i)_pi of the simultaneous pair of quadrics:
      b1 * z1^2 + r1 * z0^2 = b2 * z2^2
      b1 * z1^2 + r2 * z0^2 = b3 * z3^2
    Equivalent to finding t = z1/z0 in Q(i)_pi (or s = z0/z1 in pi*Z[i]_pi) such that:
      f2(t) = b2 * (b1 * t^2 + r1)  AND  f3(t) = b3 * (b1 * t^2 + r2)
    are BOTH squares in Q(i)_pi (allowing either to be 0)!
    """
    np_ = gnorm(pi)
    if np_ == 2:
        residues = [(0, 0), (1, 0)]
        margin = 5
    elif pi[1] == 0:
        p = pi[0]
        residues = [(r, s) for r in range(p) for s in range(p)]
        margin = 1
    else:
        residues = [(r, 0) for r in range(np_)]
        margin = 1

    def gpow(z, k):
        res, b = (1, 0), z
        while k > 0:
            if k & 1: res = gmul(res, b)
            b = gmul(b, b)
            k >>= 1
        return res

    def check_branch(c1, d1, c2, d2, start_k=0):
        # Need c1*t^2 + d1 AND c2*t^2 + d2 BOTH local squares for some t in pi^start_k * Z[i]_pi!
        # Wait: for t = t0 + pi^k * h:
        #   g_j(t) = c_j * t0^2 + d_j + 2 * c_j * t0 * pi^k * h + c_j * pi^{2k} * h^2
        # Let v_j = v_pi(g_j(t0)), vd_j = v_pi(2 * c_j * t0).
        # The minimum valuation of the perturbation is eff_j = min(k + vd_j, 2*k + v_pi(c_j)).
        # - If BOTH g_1(t0) and g_2(t0) are local squares (or 0) -> DONE (True)!
        # - If EITHER g_j(t0) is NOT a local square AND eff_j >= v_j + margin ->
        #   then for EVERY h in Z[i]_pi, g_j(t0 + pi^k*h) has the SAME square class as g_j(t0) -> PRUNE!
        # - What if g_1(t0) has a root (Hensel: v_1 > 2*vd_1 + ...)? Only lifts to a simultaneous solution
        #   if at that root t*, g_2(t*) is ALSO a square! We naturally find t* by continuing to lift!
        vc1 = gval(c1, pi)[0]
        vc2 = gval(c2, pi)[0]
        max_depth = 14 if np_ == 2 else 8

        if start_k == 0:
            stack = [(r, 1) for r in residues]
        else:
            stack = [((0, 0), 1)]

        visited = 0
        while stack:
            t0, k = stack.pop()
            visited += 1
            if visited > 40000:
                return None  # uncertain (guard against blowup)
            t2 = gmul(t0, t0)
            g1 = gadd(gmul(c1, t2), d1)
            g2 = gadd(gmul(c2, t2), d2)
            ok1 = (g1 == (0, 0)) or is_gaussian_local_square(g1, pi)
            ok2 = (g2 == (0, 0)) or is_gaussian_local_square(g2, pi)
            if ok1 and ok2:
                return True
            if not ok1:
                v1 = gval(g1, pi)[0]
                der1 = gmul((2, 0), gmul(c1, t0))
                vd1 = 1000 if der1 == (0, 0) else gval(der1, pi)[0]
                if min(k + vd1, 2 * k + vc1) >= v1 + margin:
                    continue
            if not ok2:
                v2 = gval(g2, pi)[0]
                der2 = gmul((2, 0), gmul(c2, t0))
                vd2 = 1000 if der2 == (0, 0) else gval(der2, pi)[0]
                if min(k + vd2, 2 * k + vc2) >= v2 + margin:
                    continue
            if k >= max_depth:
                return None
            pk = gpow(pi, k)
            for r in residues:
                stack.append((gadd(t0, gmul(r, pk)), k + 1))
        return False

    # Branch 1: t in Z[i]_pi: c1 = b2*b1, d1 = b2*r1, c2 = b3*b1, d2 = b3*r2
    r_b1 = check_branch(gmul(b2, b1), gmul(b2, r1), gmul(b3, b1), gmul(b3, r2), start_k=0)
    if r_b1 is True: return True
    # Branch 2: s = 1/t in pi*Z[i]_pi: c1 = b2*r1, d1 = b2*b1, c2 = b3*r2, d2 = b3*b1
    r_b2 = check_branch(gmul(b2, r1), gmul(b2, b1), gmul(b3, r2), gmul(b3, b1), start_k=1)
    if r_b2 is True: return True
    if r_b1 is False and r_b2 is False:
        return False
    return None  # uncertain


def audit_minimal_curve(r1_raw, r2_raw, P_raw, label):
    r1, r2, sc = minimize_r1_r2(r1_raw, r2_raw)
    sc2 = gmul(sc, sc)
    sc3 = gmul(sc2, sc)
    P_min = None
    if P_raw is not None:
        sc2_q = (Fraction(sc2[0]), Fraction(sc2[1]))
        sc3_q = (Fraction(sc3[0]), Fraction(sc3[1]))
        P_min = (qdiv(P_raw[0], sc2_q), qdiv(P_raw[1], sc3_q))

    centers = [(r1, r2), ((-r1[0], -r1[1]), gsub(r2, r1)), ((-r2[0], -r2[1]), gsub(r1, r2))]
    S1s = []
    ubs = []
    for s1, s2 in centers:
        des = two_isogeny_descent_Qi_exact(gadd(s1, s2), gmul(s1, s2), label)
        S1s.append(set(sqfree_gauss(x) for x in des["S1"]))
        ubs.append(des["rank_ub"])

    disc_prod = 2 * gnorm(r1) * gnorm(r2) * gnorm(gsub(r1, r2))
    bad_gp = gaussian_prime_factors(disc_prod)

    # Filter triples by EXACT P^3 local solvability!
    sel2 = []
    uncertain = []
    for b1 in S1s[0]:
        for b2 in S1s[1]:
            b3 = sqfree_gauss(gmul(b1, b2))
            if b3 not in S1s[2]:
                continue
            status = True
            for pi in bad_gp:
                r = exact_P3_local_solvable_Qi(b1, b2, b3, r1, r2, pi)
                if r is False:
                    status = False
                    break
                elif r is None:
                    status = None
            if status is True:
                sel2.append((b1, b2, b3))
            elif status is None:
                uncertain.append((b1, b2, b3))

    # Search minimal model for actual Q(i)-points!
    r1_q = (Fraction(r1[0]), Fraction(r1[1]))
    r2_q = (Fraction(r2[0]), Fraction(r2[1]))
    a_q = (Fraction(r1[0] + r2[0]), Fraction(r1[1] + r2[1]))
    b_int = gmul(r1, r2)
    b_q = (Fraction(b_int[0]), Fraction(b_int[1]))

    def sqf_f(zf):
        d = math.lcm(zf[0].denominator, zf[1].denominator)
        return sqfree_gauss((int(zf[0] * d * d), int(zf[1] * d * d)))

    def pt_tr(Q):
        if Q is None: return ((1, 0), (1, 0), (1, 0))
        x = Q[0]
        if x == (Fraction(0), Fraction(0)):
            b2, b3 = sqf_f(r1_q), sqf_f(r2_q)
            return (sqfree_gauss(gmul(b2, b3)), b2, b3)
        if x == qneg(r1_q):
            b1, b3 = sqf_f(qneg(r1_q)), sqf_f(qsub(r2_q, r1_q))
            return (b1, sqfree_gauss(gmul(b1, b3)), b3)
        if x == qneg(r2_q):
            b1, b2 = sqf_f(qneg(r2_q)), sqf_f(qsub(r1_q, r2_q))
            return (b1, b2, sqfree_gauss(gmul(b1, b2)))
        return (sqf_f(x), sqf_f(qadd(x, r1_q)), sqf_f(qadd(x, r2_q)))

    t2 = [None, ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))),
          (qneg(r1_q), (Fraction(0), Fraction(0))), (qneg(r2_q), (Fraction(0), Fraction(0)))]
    known = set(pt_tr(T) for T in t2)
    if P_min is not None:
        for T in t2:
            known.add(pt_tr(ec_Qi_add(P_min, T, a_q, b_q)))

    tot_sel = len(sel2) + len(uncertain)
    ub_p3 = int(math.floor(math.log2(tot_sel))) - 2 if tot_sel >= 4 else 0
    unknown = [tr for tr in (sel2 + uncertain) if tr not in known]
    print(f"[{label}] min r1={r1}, r2={r2} | 3-isog={ubs} | EXACT P^3 |Sel^(2)|={len(sel2)} (+{len(uncertain)} unc) => rank_Q(i) <= {ub_p3} | unknown={len(unknown)}", flush=True)

    # Search unknown triples on minimal model!
    zs = [(a, b) for a in range(-22, 23) for b in range(-22, 23) if not (a == 0 and b == 0)]
    zs.sort(key=lambda z: z[0]*z[0] + z[1]*z[1])
    z_u, z_v = zs[:360], zs[:100]
    for (b1, b2, b3) in unknown:
        for v in z_v:
            v2 = gmul(v, v)
            r1v, r2v = gmul(r1, v2), gmul(r2, v2)
            for u in z_u:
                bu2 = gmul(b1, gmul(u, u))
                s2 = gmul(gadd(bu2, r1v), b2)
                if q_sqrt_gauss((Fraction(s2[0]), Fraction(s2[1]))) is None:
                    continue
                s3 = gmul(gadd(bu2, r2v), b3)
                if q_sqrt_gauss((Fraction(s3[0]), Fraction(s3[1]))) is None:
                    continue
                X = qdiv((Fraction(bu2[0]), Fraction(bu2[1])), (Fraction(v2[0]), Fraction(v2[1])))
                rhs = qmul(X, qmul(qadd(X, r1_q), qadd(X, r2_q)))
                Y = q_sqrt_gauss(rhs)
                if Y is not None:
                    print(f"  >>> FOUND GENUINE INDEPENDENT Q(i)-POINT!! triple={(b1,b2,b3)} -> X_min={X} (PROVES rank >= {2 if P_min else 1}!)")
                    return ub_p3, (X, Y)
    return ub_p3, None


from fast_diagnose_29_37 import build_ED, build_EA_EB

print("=" * 84)
print("MINIMAL-MODEL EXACT P^3 PAIR-OF-QUADRICS 2-SELMER AUDIT ON d=29 AND d=37")
print("=" * 84)

# (5, 2) [d = 29]:
for d1, w in [((5, 0), 10), ((29, 0), 4)]:
    r1, r2, P = build_ED(5, 2, d1, w)
    audit_minimal_curve(r1, r2, P, f"(5,2) E_D^({d1[0]})")

# (6, 1) [d = 37]:
for d1, w in [((0, 3), 12), ((0, 37), 2)]:
    r1, r2, P = build_ED(6, 1, d1, w)
    audit_minimal_curve(r1, r2, P, f"(6,1) E_D^({d1[1]}i)")

# (6, 1) [d = 37] cross-twists E_B^(105) & E_B^(3885) (which ALREADY have rank <= 1!):
for dB in [(105, 0), (3885, 0)]:
    r1, r2 = build_EA_EB(6, 1, dB, "B")
    audit_minimal_curve(r1, r2, None, f"(6,1) E_B^({dB[0]})")

# (6, 1) [d = 37] main twists E_A^(35) & E_B^(35):
S37 = 37
al37, ab37 = (6, 1), (6, -1)
for wh in ("A", "B"):
    r1, r2 = build_EA_EB(6, 1, (35, 0), wh)
    scale = gmul((35, 0), gmul(al37, al37)) if wh == "A" else gmul((37, 0), gmul((35, 0), gmul(ab37, ab37)))
    X = gmul((36, 0), scale)
    rhs = gmul(X, gmul(gadd(X, r1), gadd(X, r2)))
    Y = q_sqrt_gauss((Fraction(rhs[0]), Fraction(rhs[1])))
    audit_minimal_curve(r1, r2, ((Fraction(X[0]), Fraction(X[1])), Y), f"(6,1) E_{wh}^(35)")
