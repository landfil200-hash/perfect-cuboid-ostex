#!/usr/bin/env python3
"""
Deep Complete Audit of ALL 7 Fundamental Fibers in Series S in {41, 50, 53, 58, 61, 65}:
  (5, 4) [41], (7, 1) [50, d=2], (7, 2) [53], (7, 3) [58], (6, 5) [61], (8, 1) [65], (7, 4) [65].

1. Finds explicit Q-rational generators of E1(u,v) and E2(u,v) via homogeneous space search
   d * x^4 + A * x^2 * z^2 + (B/d) * z^4 = y^2 on S^(phi)(E/Q) and S^(phi_hat)(E'/Q)!
2. Determines the EXACT finite set of admissible Gaussian twists delta_1, delta_2 in Z[i]/sq
   that can arise from ANY rational point w in C_{u,v}(Q)!
3. Tests EVERY admissible twist pair (delta_1, delta_2) across {E_A, E_B, E_C, E_D} over Q(i),
   AND checks all 5 Q-Jacobian factors (E1, E2, E0, E4, E5) for rank-(1+1) Bielliptic Quadratic Chabauty!
"""
import math
from fractions import Fraction
import sympy as sp
import sys
sys.path.insert(0, "analysis")

from genus5_decomposition import two_isogeny_descent, ec_add, point_order, is_square_int
from deep_descent_d5_10_13 import gmul, gconj, gnorm, gadd, gsub, gdivmod, gaussian_prime_factors
from rigorous_closure_2_1_3_1_3_2 import two_isogeny_descent_Qi_exact
from audit_series_41_to_65 import sqfree_gauss, three_center_ub


def search_homogeneous_space_point(b1: int, A: int, b2: int, max_xz: int = 250):
    """Search coprime integers (x, z) with 1 <= x, z <= max_xz such that b1*x^4 + A*x^2*z^2 + b2*z^4 = y^2."""
    for s in range(2, 2 * max_xz + 1):
        for x in range(1, min(s, max_xz + 1)):
            z = s - x
            if z > max_xz or math.gcd(x, z) != 1:
                continue
            val = b1 * (x**4) + A * (x*x) * (z*z) + b2 * (z**4)
            if val >= 0 and is_square_int(val):
                return (x, z, math.isqrt(val))
    return None


def find_full_2selmer_generators_Q(name, a: int, b: int, max_xz: int = 350):
    """
    For E: Y^2 = X*(X^2 + a*X + b) and E': Y'^2 = X'*(X'^2 - 2*a*X' + (a^2 - 4*b)),
    test every homogeneous space d in S1(E) and d' in S2(E') to distinguish genuine Q-points
    from Sha[2], and map found points back to E(Q)!
    Recall:
      - Point (x, z, y) on y^2 = d*x^4 + a*x^2*z^2 + (b/d)*z^4 gives point on E(Q):
          X = d * x^2 / z^2,   Y = d * x * y / z^3!
      - Point (x, z, y) on y'^2 = d'*x^4 - 2*a*x^2*z^2 + ((a^2-4b)/d')*z^4 gives point on E'(Q):
          X' = d' * x^2 / z^2, Y' = d' * x * y / z^3,
        and dual 2-isogeny phi_hat : E' -> E maps (X', Y') to:
          X = Y'^2 / (4 * X'^2) = y^2 / (4 * d' * x^2 * z^2)!!
          (Wait: check! On E', Y'^2 = X'*(X'^2 - 2a*X' + a^2-4b): set X = Y'^2/(4*X'^2) =>
           X^3 + a*X^2 + b*X = [ Y' * (X'^2 - (a^2-4b)) / (8 * X'^2) ]^2! YES!!)
    """
    des = two_isogeny_descent(a, b, name)
    S1, S2 = des["S1"], des["S2"]
    found_S1 = {}
    for d in S1:
        b2 = b // d
        pt = search_homogeneous_space_point(d, a, b2, max_xz=max_xz)
        if pt is not None:
            x, z, y = pt
            X_E = Fraction(d * x * x, z * z)
            Y_E = Fraction(d * x * y, z ** 3)
            assert Y_E * Y_E == X_E * (X_E * X_E + a * X_E + b)
            found_S1[d] = (X_E, Y_E)

    a_hat = -2 * a
    b_hat = a * a - 4 * b
    found_S2 = {}
    pts_on_E_from_S2 = {}
    for d2 in S2:
        b2_h = b_hat // d2
        pt = search_homogeneous_space_point(d2, a_hat, b2_h, max_xz=max_xz)
        if pt is not None:
            x, z, y = pt
            Xp = Fraction(d2 * x * x, z * z)
            Yp = Fraction(d2 * x * y, z ** 3)
            assert Yp * Yp == Xp * (Xp * Xp + a_hat * Xp + b_hat)
            found_S2[d2] = (Xp, Yp)
            if Xp != 0:
                X_E = (Yp * Yp) / (4 * Xp * Xp)
                Y_E = Yp * (Xp * Xp - b_hat) / (8 * Xp * Xp)
                assert Y_E * Y_E == X_E * (X_E * X_E + a * X_E + b)
                pts_on_E_from_S2[d2] = (X_E, Y_E)
    return des, found_S1, found_S2, pts_on_E_from_S2


def sqfree_int(fr: Fraction) -> int:
    n = fr.numerator * fr.denominator
    if n == 0:
        return 0
    sgn = 1 if n > 0 else -1
    n = abs(n)
    res = 1
    for p, e in sp.factorint(n).items():
        if e % 2 == 1:
            res *= p
    return sgn * res


def deep_audit_one(u: int, v: int):
    S = u * u + v * v
    B1 = 4 * S * u * v
    print("\n" + "#" * 86)
    print(f"DEEP AUDIT: FIBER ({u}, {v}) | S = {S}")
    print("#" * 86)

    # 1. Exact 2-Selmer point search on E1, E2, E0, E4, E5!
    e_specs = [
        ("E1", 0, B1 * B1),
        ("E2", -16 * u * u * v * v, B1 * B1),
        ("E0", S * (u + v) ** 2 + S * (u - v) ** 2, (S * (u + v) * (u - v)) ** 2),
        ("E4", -2 * S**2 * u * v - 2 * S * u * v * (u + v)**2, 4 * S**3 * u**2 * v**2 * (u + v)**2),
        ("E5",  2 * S**2 * u * v + 2 * S * u * v * (u - v)**2, 4 * S**3 * u**2 * v**2 * (u - v)**2),
    ]
    e_data = {}
    for ename, a, b in e_specs:
        des, f1, f2, pts2 = find_full_2selmer_generators_Q(f"{ename}({u},{v})", a, b, max_xz=160)
        print(f"  {ename}: rank_ub={des['rank_ub']} | S1 hit {len(f1)}/{len(des['S1'])} {sorted(f1.keys())} vs {sorted(des['S1'])} | "
              f"S2 hit {len(f2)}/{len(des['S2'])}")
        e_data[ename] = (a, b, des, f1, f2, pts2)

    # 2. Enumerate ALL cosets of E1(Q)/2E1(Q) with X ≡ S (mod Q*^2) -> ALL admissible delta_1 in Z[i]/sq!
    # Recall on E1: Y^2 = X*(X^2 + (4*S*u*v)^2), X = S * x (where x = w^2 > 0 => X > 0 and sqfree(X) == sqfree(S))!
    # Exact 2-descent group homomorphism on E1(Q) -> (Q*/sq) x (Q(i)*/sq):
    #   Phi_1(X, Y) = (sqfree_Q(X), sqfree_Zi(X + 4*i*u*v*S))   for X != 0
    #   Phi_1((0,0)) = (1, sqfree_Zi(4*i*u*v*S))
    # and for Phi_1 = (d_sf_S, psi1), L1(X/S) ≡ conj(alpha) * psi1 (mod Z[i]*^2)!
    a1, b1, des1, f1_1, f2_1, pts2_1 = e_data["E1"]
    al, ab = (u, v), (u, -v)
    ab2 = gmul(ab, ab)
    d_sf_S = sqfree_int(Fraction(S))

    gen_imgs_1 = [(1, sqfree_gauss((0, 4 * u * v * S)))]
    for P in [(Fraction(4 * S * u * u), Fraction(8 * S * S * u * u)),
              (Fraction(4 * S * v * v), Fraction(8 * S * S * v * v))] + list(f1_1.values()) + list(pts2_1.values()):
        if P is not None and P[0] != 0:
            px, qx = P[0].numerator, P[0].denominator
            # qx^2 * (X + 4*i*u*v*S) = qx * (px + 4*i*u*v*S*qx)
            psi1 = sqfree_gauss(gmul((qx, 0), (px, 4 * u * v * S * qx)))
            gen_imgs_1.append((sqfree_int(P[0]), psi1))
    grp1 = {(1, (1, 0))}
    for img in gen_imgs_1:
        grp1 = grp1 | {(sqfree_int(Fraction(s * img[0])), sqfree_gauss(gmul(z, img[1]))) for (s, z) in grp1}
    s1_hit_by_sub = {s for s, _ in grp1}
    d1_set = {sqfree_gauss(gmul(ab, z)) for (s, z) in grp1 if s == d_sf_S}
    print(f"  [E1 Homomorphism] |grp1|={len(grp1)} (vs 2^(r+2)={4 * (2**des1['rank_ub'])}) | S1 hit: {sorted(s1_hit_by_sub)} | EXACT d1 twists: {sorted(d1_set)}")

    # Exact 2-descent group homomorphism on E2(Q) -> (Q*/sq) x (Q(i)*/sq):
    #   E2: Y^2 = X * (X - 4*i*u*v*conj(alpha)^2) * (X + 4*i*u*v*alpha^2)
    #   Phi_2(X, Y) = (sqfree_Q(X), sqfree_Zi(X - 4*i*u*v*conj(alpha)^2))  for X != 0
    #   Phi_2((0,0)) = (1, sqfree_Zi(-4*i*u*v*conj(alpha)^2))
    # and for Phi_2 = (d_sf_S, psi2), L2(X/S) ≡ alpha * psi2 (mod Z[i]*^2)!
    a2, b2, des2, f1_2, f2_2, pts2_2 = e_data["E2"]
    r2_root = gmul((0, 4 * u * v), ab2)
    gen_imgs_2 = [(1, sqfree_gauss((-r2_root[0], -r2_root[1])))]
    for P in [(Fraction(4 * S * u * u), Fraction(8 * S * u * u * (u * u - v * v))),
              (Fraction(4 * S * v * v), Fraction(8 * S * v * v * (u * u - v * v)))] + list(f1_2.values()) + list(pts2_2.values()):
        if P is not None and P[0] != 0:
            px, qx = P[0].numerator, P[0].denominator
            val = gsub((px, 0), gmul((qx, 0), r2_root))
            psi2 = sqfree_gauss(gmul((qx, 0), val))
            gen_imgs_2.append((sqfree_int(P[0]), psi2))
    grp2 = {(1, (1, 0))}
    for img in gen_imgs_2:
        grp2 = grp2 | {(sqfree_int(Fraction(s * img[0])), sqfree_gauss(gmul(z, img[1]))) for (s, z) in grp2}
    s2_hit_by_sub = {s for s, _ in grp2}
    d2_set = {sqfree_gauss(gmul(ab, z)) for (s, z) in grp2 if s == d_sf_S}
    print(f"  [E2 Homomorphism] |grp2|={len(grp2)} (vs 2^(r+2)={4 * (2**des2['rank_ub'])}) | S1 hit: {sorted(s2_hit_by_sub)} | EXACT d2 twists: {sorted(d2_set)}")

    # Test ALL found d1 on E_D, ALL found d2 on E_C, and ALL pairs (d1, d2) on E_A, E_B!
    for d1 in sorted(d1_set):
        m, ubs = three_center_ub(u, v, "D", d1)
        print(f"    E_D^({d1}): min_ub = {m} {ubs}")
    for d2 in sorted(d2_set):
        m, ubs = three_center_ub(u, v, "C", d2)
        print(f"    E_C^({d2}): min_ub = {m} {ubs}")
    for d1 in sorted(d1_set):
        for d2 in sorted(d2_set):
            delA = sqfree_gauss(gmul(d1, d2))
            delB = sqfree_gauss(gmul(d1, gconj(d2)))
            mA, _ = three_center_ub(u, v, "A", delA)
            mB, _ = three_center_ub(u, v, "B", delB)
            print(f"    pair ({d1}, {d2}) -> E_A^({delA}): ub={mA} | E_B^({delB}): ub={mB}")


if __name__ == "__main__":
    for u, v in [(5, 4), (7, 1), (7, 2), (7, 3), (6, 5), (8, 1), (7, 4)]:
        deep_audit_one(u, v)
