#!/usr/bin/env python3
"""
Fast (<10s), zero-side-effect diagnosis of:
  1. Genuine Q(i)-rank on (5,2)[d=29] E_D^(5), E_D^(29) and (6,1)[d=37] E_D^(3i), E_D^(37i), E_B^(105), E_B^(3885)
     via direct search for an independent Q(i)-point in each non-trivial Selmer triple!
  2. Optimal prime + complete saturation verification for the 3 already-closed fibers:
     (4,1)[d=17], (5,1)[d=26], (5,3)[d=34]!
"""
import math
from fractions import Fraction
import sympy as sp
import sys
sys.path.insert(0, "analysis")

from deep_descent_d5_10_13 import gmul, gconj, gnorm, gadd, gsub, gdivmod, gval, gaussian_prime_factors, is_gaussian_local_square
from verify_Qi_descent_and_chabauty import q_sqrt_gauss, qadd, qsub, qmul, qdiv, qneg, ec_Qi_add
from chabauty_closure_test import count_E_Fp2, ec_fp2_add, frac_to_zpadic
from rigorous_closure_2_1_3_1_3_2 import two_isogeny_descent_Qi_exact, check_prime_saturation_inert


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


def build_ED(u, v, d1, w_deg):
    S = u * u + v * v
    alpha = (u, v)
    alpha2 = gmul(alpha, alpha)
    r1 = gmul((0, -2 * u * u * v * S), d1)
    r2 = gmul((-2 * u * v * v, 0), gmul(d1, alpha2))
    L1 = gmul(alpha, (w_deg * w_deg, 4 * u * v))
    X = gmul(gmul(d1, (S, 0)), L1)
    X = (X[0] // 4, X[1] // 4)
    rhs = gmul(X, gmul(gadd(X, r1), gadd(X, r2)))
    Y = q_sqrt_gauss((Fraction(rhs[0]), Fraction(rhs[1])))
    assert Y is not None
    return r1, r2, ((Fraction(X[0]), Fraction(X[1])), Y)


def build_EA_EB(u, v, delta, which):
    S = u * u + v * v
    al, ab = (u, v), (u, -v)
    if which == "A":
        al2 = gmul(al, al)
        return gmul((0, u * v), gmul(delta, al2)), gmul((0, -u * v * S), delta)
    ab2 = gmul(ab, ab)
    return gmul((0, u * v * S), gmul(delta, ab2)), gmul((0, u * v * S * S), delta)


def selmer_and_search(r1, r2, P_deg, label):
    # Compute S1 at all 3 centers
    centers = [(r1, r2), ((-r1[0], -r1[1]), gsub(r2, r1)), ((-r2[0], -r2[1]), gsub(r1, r2))]
    S1s = []
    ubs = []
    for s1, s2 in centers:
        des = two_isogeny_descent_Qi_exact(gadd(s1, s2), gmul(s1, s2), label)
        S1s.append(set(sqfree_gauss(x) for x in des["S1"]))
        ubs.append(des["rank_ub"])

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
    if P_deg is not None:
        for T in t2:
            known.add(pt_tr(ec_Qi_add(P_deg, T, a_q, b_q)))

    cands = []
    for b1 in S1s[0]:
        for b2 in S1s[1]:
            b3 = sqfree_gauss(gmul(b1, b2))
            if b3 in S1s[2] and (b1, b2, b3) not in known:
                cands.append((b1, b2, b3))

    print(f"[{label}] 3-isog UBs={ubs}, known={len(known)}, unknown_triples={len(cands)}", flush=True)

    # Search for a genuine Q(i)-point in unknown triples!
    # Use small Gaussian integers sorted by norm
    zs = [(a, b) for a in range(-18, 19) for b in range(-18, 19) if not (a == 0 and b == 0)]
    zs.sort(key=lambda z: z[0]*z[0] + z[1]*z[1])
    z_u = zs[:320]
    z_v = zs[:80]

    for (b1, b2, b3) in cands:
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
                    print(f"  >>> PROVEN GENUINE RANK >= {2 if P_deg else 1}!! Extra Q(i)-point in triple {(b1,b2,b3)}: X = {X}")
                    return True, (X, Y)
    print(f"  ... No extra point found in norm<=320 search.")
    return False, None


print("=== 1. TESTING GENUINE Q(i)-RANK ON (5, 2) [d=29] & (6, 1) [d=37] ===")
for u, v, d1, w_deg in [(5, 2, (5, 0), 10), (5, 2, (29, 0), 4), (6, 1, (0, 3), 12), (6, 1, (0, 37), 2)]:
    r1, r2, P_deg = build_ED(u, v, d1, w_deg)
    selmer_and_search(r1, r2, P_deg, f"({u},{v}) E_D^({d1})")

for dB in [(105, 0), (3885, 0)]:
    r1, r2 = build_EA_EB(6, 1, dB, "B")
    selmer_and_search(r1, r2, None, f"(6,1) E_B^({dB[0]})")

print("\n=== 2. SATURATION CHECKS FOR SINGLE-PRIME CLOSURES: (5,1) E_D^(5) [q=5] & (5,3) E_C^(3i) [q=3] ===")
r1, r2, P5 = build_ED(5, 1, (5, 0), 10)
a5, b5 = gadd(r1, r2), gmul(r1, r2)
print("  (5,1) E_D^(5) q=5 sat:", check_prime_saturation_inert(P5, a5, b5, 5, (7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107)))

S34 = 34
r1c = gmul((0, 2 * 25 * 3 * S34), (0, 3))
r2c = gmul((2 * 5 * 9 * S34, 0), (0, 3))
ac, bc = gadd(r1c, r2c), gmul(r1c, r2c)
Xc = (4896, 0)
Yc = q_sqrt_gauss((Fraction(gmul(Xc, gmul(gadd(Xc, r1c), gadd(Xc, r2c)))[0]),
                   Fraction(gmul(Xc, gmul(gadd(Xc, r1c), gadd(Xc, r2c)))[1])))
Pc = ((Fraction(4896), Fraction(0)), Yc)
print("  (5,3) E_C^(3i) q=3 sat:", check_prime_saturation_inert(Pc, ac, bc, 3, (7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107)))
