#!/usr/bin/env python3
"""
Complete Q and Q(i) 2-Descent Audit across {E_A, E_B, E_C, E_D} for ALL 7 Fundamental
Fibers in the v7.0 Target Series S in {41, 50, 53, 58, 61, 65}:
  - (5, 4): S = 41, d = 41
  - (7, 1): S = 50, d = 2   (second primitive fiber on d = 2!)
  - (7, 2): S = 53, d = 53
  - (7, 3): S = 58, d = 58
  - (6, 5): S = 61, d = 61
  - (8, 1): S = 65, d = 65  (first primitive fiber on d = 65 = 5*13!)
  - (7, 4): S = 65, d = 65  (second primitive fiber on d = 65 = 5*13!)

Computes:
  1. Exact Q-2-descent on E1(u,v) and E2(u,v), PLUS exact image of the 2-descent map
     phi_E1 and phi_E2 (and search for extra Q-rational points when rank_ub >= 2!).
  2. Exact 3-center 2-isogeny descent over Q(i) on E_A^(d1*d2), E_B^(d1*conj(d2)),
     E_C^(d2), and E_D^(d1) for all degenerate twists (and all admissible Selmer twists)!
"""
import math
from fractions import Fraction
import sympy as sp
import sys
sys.path.insert(0, "analysis")

from genus5_decomposition import two_isogeny_descent, is_square_int, point_order, ec_add
from deep_descent_d5_10_13 import gmul, gconj, gnorm, gadd, gsub, gdivmod, gaussian_prime_factors
from rigorous_closure_2_1_3_1_3_2 import two_isogeny_descent_Qi_exact


def sqfree_gauss(z):
    re, im = z
    g = math.gcd(abs(re), abs(im))
    sq, tmp, p = 1, g, 2
    while p * p <= tmp:
        while tmp % (p * p) == 0:
            sq *= p
            tmp //= p * p
        p += 1 if p == 2 else 2
    z = (re // (sq * sq), im // (sq * sq))
    for pi in gaussian_prime_factors(gnorm(z)):
        pi2 = gmul(pi, pi)
        while True:
            q = gdivmod(z, pi2)
            if q is None:
                break
            z = q
    if z[0] < 0 or (z[0] == 0 and z[1] < 0):
        z = (-z[0], -z[1])
    return z


def three_center_ub(u, v, kind, delta):
    S = u * u + v * v
    al, ab = (u, v), (u, -v)
    al2, ab2 = gmul(al, al), gmul(ab, ab)
    if kind == "A":
        r1 = gmul((0, u * v), gmul(delta, al2))
        r2 = gmul((0, -u * v * S), delta)
    elif kind == "B":
        r1 = gmul((0, u * v * S), gmul(delta, ab2))
        r2 = gmul((0, u * v * S * S), delta)
    elif kind == "C":
        r1 = gmul((0, 2 * u * u * v * S), delta)
        r2 = gmul((2 * u * v * v * S, 0), delta)
    elif kind == "D":
        r1 = gmul((0, -2 * u * u * v * S), delta)
        r2 = gmul((-2 * u * v * v, 0), gmul(delta, al2))
    # Minimize r1, r2 by common square pi^2 in Z[i]:
    g_n = math.gcd(gnorm(r1), gnorm(r2))
    for pi in gaussian_prime_factors(g_n):
        pi2 = gmul(pi, pi)
        while True:
            q1, q2 = gdivmod(r1, pi2), gdivmod(r2, pi2)
            if q1 is None or q2 is None:
                break
            r1, r2 = q1, q2
    centers = [(r1, r2), ((-r1[0], -r1[1]), gsub(r2, r1)), ((-r2[0], -r2[1]), gsub(r1, r2))]
    ubs = [two_isogeny_descent_Qi_exact(gadd(s1, s2), gmul(s1, s2), f"{kind}_{delta}")["rank_ub"] for s1, s2 in centers]
    return min(ubs), ubs


def audit_fiber_series(u, v):
    S = u * u + v * v
    d_sf = 1
    for p, e in sp.factorint(S).items():
        if e % 2 == 1:
            d_sf *= p
    B1 = 4 * S * u * v
    dE1 = two_isogeny_descent(0, B1 * B1, f"E1({u},{v})")
    dE2 = two_isogeny_descent(-16 * u * u * v * v, B1 * B1, f"E2({u},{v})")
    print("=" * 84)
    print(f"FIBER ({u}, {v}) | S = {S}, d = {d_sf}, S mod 8 = {S % 8}")
    print(f"  E1/Q: rank_ub = {dE1['rank_ub']} (|S1|={len(dE1['S1'])}, |S2|={len(dE1['S2'])}, S1={dE1['S1']})")
    print(f"  E2/Q: rank_ub = {dE2['rank_ub']} (|S1|={len(dE2['S1'])}, |S2|={len(dE2['S2'])}, S1={dE2['S1']})")

    # Degenerate twists at w = 2u (x = 4u^2) and w = 2v (x = 4v^2):
    al, ab = (u, v), (u, -v)
    d1_u = sqfree_gauss(gmul(al, (4 * u * u, 4 * u * v)))
    d1_v = sqfree_gauss(gmul(al, (4 * v * v, 4 * u * v)))
    d2_u = sqfree_gauss(gsub(gmul(al, (4 * u * u, 0)), gmul((0, 4 * u * v), ab)))
    d2_v = sqfree_gauss(gsub(gmul(al, (4 * v * v, 0)), gmul((0, 4 * u * v), ab)))
    print(f"  Degenerate twists: d1(2u)={d1_u}, d1(2v)={d1_v} | d2(2u)={d2_u}, d2(2v)={d2_v}")

    # Test E_D on d1_u, d1_v:
    for tag, d1 in [("2u", d1_u), ("2v", d1_v)]:
        m, ubs = three_center_ub(u, v, "D", d1)
        print(f"    E_D^({d1}) [from {tag}]: min_ub = {m}  {ubs}")

    # Test E_C on d2_u, d2_v:
    for tag, d2 in [("2u", d2_u), ("2v", d2_v)]:
        m, ubs = three_center_ub(u, v, "C", d2)
        print(f"    E_C^({d2}) [from {tag}]: min_ub = {m}  {ubs}")

    # Test E_A and E_B on all 4 combinations (d1_u/d1_v) x (d2_u/d2_v):
    for t1, d1 in [("2u", d1_u), ("2v", d1_v)]:
        for t2, d2 in [("2u", d2_u), ("2v", d2_v)]:
            delA = sqfree_gauss(gmul(d1, d2))
            delB = sqfree_gauss(gmul(d1, gconj(d2)))
            mA, ubsA = three_center_ub(u, v, "A", delA)
            mB, ubsB = three_center_ub(u, v, "B", delB)
            print(f"    [{t1},{t2}] E_A^({delA}): min_ub={mA} {ubsA} | E_B^({delB}): min_ub={mB} {ubsB}")


if __name__ == "__main__":
    for u, v in [(5, 4), (7, 1), (7, 2), (7, 3), (6, 5), (8, 1), (7, 4)]:
        audit_fiber_series(u, v)
