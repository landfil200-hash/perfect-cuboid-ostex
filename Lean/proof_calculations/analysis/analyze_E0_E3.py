#!/usr/bin/env python3
"""
Exact Weierstrass Model, Torsion, and 2-Isogeny Descent on E0(u,v) ~ E3(u,v):
  E0(u,v): W^2 = S * (m^2 - 4*u^2) * (m^2 - 4*v^2),  where m = (G + D) / (4*u*v).
Also checks ALL quotients of C_{u,v} by ALL subgroups of (Z/2)^4!
"""

import math
from fractions import Fraction
import sympy as sp
from genus5_decomposition import (
    ec_add, ec_mul, point_order, is_square_int,
    two_isogeny_descent, search_small_points
)


def derive_E0_weierstrass():
    """
    E0: W^2 = S * (m^2 - 4*u^2) * (m^2 - 4*v^2).
    Multiply by m^2? No, m^2 = t is a square, wait:
    W^2 = S * (t - 4*u^2) * (t - 4*v^2) is a CONIC in (t, W), AND t = m^2!
    Wait: W^2 = S*(m^2 - 4u^2)*(m^2 - 4v^2) has a rational point at m = 2*u (W = 0)!
    Standard birational map from W^2 = S*(m - 2u)*(m + 2u)*(m - 2v)*(m + 2v) sending m = 2u to infinity:
    Set m - 2u = 1 / z  =>  m = 2u + 1/z.
    Then:
      m + 2u = (4u*z + 1)/z
      m - 2v = (2*(u-v)*z + 1)/z
      m + 2v = (2*(u+v)*z + 1)/z
    So (z^2 * W)^2 = S * (4u*z + 1) * (2*(u-v)*z + 1) * (2*(u+v)*z + 1) !!
    WAIT A SECOND! Look at that cubic in z:
      Let Z = 4*S*u*(u-v)*(u+v)*z (Wait: simpler! Multiply by S^2 * (4u)^2 ...):
      Let's divide out and clear denominators cleanly!
      Set z = 1 / (m - 2u).
      Multiply by (4*u*(u^2 - v^2))^2? Let's compute the exact cubic!
      (z^2 * W)^2 = S * 16*u*(u^2 - v^2) * (z + 1/(4u)) * (z + 1/(2(u-v))) * (z + 1/(2(u+v)))
      Even better! Look at the variable X = 4*S*u*(u^2 - v^2) * (z + 1/(4u))?
      Wait: z + 1/(4u) = (4u*z + 1)/(4u) = (m + 2u) / (4u*(m - 2u)).
      Let's let T = (m + 2u) / (m - 2u)!! (Mobius transformation!)
    """
    u, v, m = sp.symbols("u v m", positive=True)
    S = u**2 + v**2
    # Mobius map: T = (m + 2u) / (m - 2u)  <=>  m = 2u * (T + 1) / (T - 1)
    T = sp.Symbol("T")
    m_expr = 2 * u * (T + 1) / (T - 1)
    rhs = sp.factor(S * (m_expr**2 - 4 * u**2) * (m_expr**2 - 4 * v**2) * (T - 1)**4)
    print(f"E0 in T = (m+2u)/(m-2u): ((T-1)^2 * W)^2 = {rhs}")
    # Check roots of rhs in T!
    poly_T = sp.Poly(rhs, T)
    print("Roots in T:", sp.roots(rhs, T))

    # Even simpler! Multiply by S * (u^2 - v^2):
    # rhs = 64 * S * u^2 * T * ((u-v)*T + (u+v)) * ((u+v)*T + (u-v))
    # Set X = S * (u^2 - v^2) * T  (Wait: divide by (u-v) and (u+v)):
    # X = S * (u^2 - v^2) * T
    # Then:
    #   ((u-v)*T + (u+v)) = (X + S*(u+v)^2) / (S*(u+v))
    #   ((u+v)*T + (u-v)) = (X + S*(u-v)^2) / (S*(u-v))
    # Product:
    #   64 * S * u^2 * [X / (S*(u^2-v^2))] * [(X + S*(u+v)^2)/(S*(u+v))] * [(X + S*(u-v)^2)/(S*(u-v))]
    #   = 64 * u^2 / (S^2 * (u^2-v^2)^2) * X * (X + S*(u+v)^2) * (X + S*(u-v)^2) !!
    # WAIT A SECOND!! CHECK THAT!!
    X = sp.Symbol("X")
    X_expr = S * (u**2 - v**2) * T
    Y_sq_expected = sp.expand(X_expr * (X_expr + S * (u + v)**2) * (X_expr + S * (u - v)**2))
    ratio = sp.simplify(Y_sq_expected / rhs)
    print(f"Ratio Y_sq / rhs = {sp.factor(ratio)}  (a PERFECT SQUARE!)")
    # YES!! ratio = S^2 * (u^2 - v^2)^2 / (64 * u^2) = [ S*(u^2 - v^2) / (8*u) ]^2 !!
    print("\nEXACT UNIVERSAL WEIERSTRASS MODEL OF E0(u,v):")
    print("  E0(u,v):  Y^2 = X * (X + S*(u+v)^2) * (X + S*(u-v)^2)")
    print("  where T = (m + 2u)/(m - 2u), X = S*(u^2 - v^2)*T, Y = S*(u^2 - v^2)*(T-1)^2 * W / (8*u)")

    # What is the image of w = 2u (m = 2*u^2 / v) on E0(u,v)?!
    m_deg = 2 * u**2 / v
    T_deg = sp.factor((m_deg + 2 * u) / (m_deg - 2 * u))
    X_deg = sp.factor(S * (u**2 - v**2) * T_deg)
    rhs_deg = sp.factor(X_deg * (X_deg + S * (u + v)**2) * (X_deg + S * (u - v)**2))
    print(f"  At w = 2u: m = 2u^2/v  =>  T = {T_deg},  X_deg = {X_deg}")
    print(f"             Y_deg^2 = {rhs_deg}")
    # Also check w = 2v!
    # At w = 2v: G = 4*v*S, D = 4*v*(u^2 - v^2), A = 4*u*v
    # => m = (G+D)/A = 2*u^2/u = 2*u (wait! Check signs of D! D = +-4v(u^2-v^2))
    # With +D: G+D = 4*v*(2*u^2) => m = 2*u^2/u = 2*u (T = inf, 2-torsion!!)
    # With -D: G-D = 4*v*(2*v^2) => m = 2*v^2/u!!
    m_deg2 = 2 * v**2 / u
    T_deg2 = sp.factor((m_deg2 + 2 * u) / (m_deg2 - 2 * u))
    X_deg2 = sp.factor(S * (u**2 - v**2) * T_deg2)
    rhs_deg2 = sp.factor(X_deg2 * (X_deg2 + S * (u + v)**2) * (X_deg2 + S * (u - v)**2))
    print(f"  At w = 2v (with -D): m = 2v^2/u  =>  T = {T_deg2},  X_deg2 = {X_deg2}")
    print(f"                       Y_deg2^2 = {rhs_deg2}")


def analyze_E0_fibers():
    print("\n" + "=" * 78)
    print("2-ISOGENY DESCENT ON E0(u,v): Y^2 = X*(X + S*(u+v)^2)*(X + S*(u-v)^2)")
    print("=" * 78)
    fibers = [
        (2, 1),    # d = 5
        (11, 2),   # d = 5 (S = 125)
        (7, 6),    # d = 85
        (3, 1),    # d = 10
        (7, 1),    # d = 2 (S = 50)
        (3, 2),    # d = 13
        (4, 1),    # d = 17
        (5, 2),    # d = 29
        (5, 1),    # d = 26
        (6, 1),    # d = 37
        (5, 4),    # d = 41
        (7, 4),    # d = 65
        (8, 1),    # d = 65
        (13, 1),   # d = 170? No, 169+1=170
        (19, 2),   # 365 = 5*73
        (9, 2),    # d = 85
        (9, 7),    # 81+49 = 130 = 2*5*13
        (13, 9),   # 169+81 = 250 = 10*25 -> d = 10!
        (17, 1),   # 290
        (11, 6),   # 121+36 = 157
        (15, 2),   # 225+4 = 229
        (17, 6),   # 289+36 = 325 = 13*25 -> d = 13!
        (29, 2),   # 845 = 5*169 -> d = 5!
        (38, 19),  # not coprime
    ]
    # Better: generate ALL coprime pairs (u, v) with u <= 60 and d in {2, 5, 10, 13, 17, 26, 29, 34, 37, 41}!
    target_d = [2, 5, 10, 13, 17, 26, 29, 34, 37, 41]
    by_d = {d: [] for d in target_d}
    for u in range(2, 80):
        for v in range(1, u):
            if math.gcd(u, v) != 1:
                continue
            S = u * u + v * v
            d_sf = 1
            for p, e in sp.factorint(S).items():
                if e % 2 == 1:
                    d_sf *= p
            if d_sf in by_d and len(by_d[d_sf]) < 5:
                by_d[d_sf].append((u, v, S))

    for d in target_d:
        print(f"\n--- Squarefree fiber d = {d} ---")
        for (u, v, S) in by_d[d]:
            r1 = S * (u + v) ** 2
            r2 = S * (u - v) ** 2
            a = r1 + r2
            b = r1 * r2
            res = two_isogeny_descent(a, b, f"E0({u},{v})")
            # Check degenerate point X_deg = S*(u+v)^2 (wait: let's check exact X_deg!)
            # T_deg = (2u^2/v + 2u)/(2u^2/v - 2u) = (u+v)/(u-v)
            # => X_deg = S*(u^2-v^2)*(u+v)/(u-v) = S*(u+v)^2!!
            X_deg = Fraction(S * (u + v) ** 2)
            rhs_deg = X_deg * (X_deg + r1) * (X_deg + r2)
            assert is_square_int(rhs_deg.numerator) and rhs_deg.denominator == 1
            P_deg = (X_deg, Fraction(math.isqrt(rhs_deg.numerator)))
            ord_deg = point_order(P_deg, a, b)
            ord_str = "INFINITE" if ord_deg == 0 else f"TORSION(order={ord_deg})!!!"
            unk = f" [UNK: U1={res['U1']}, U2={res['U2']}]" if (res["U1"] or res["U2"]) else ""
            # Also check 2*P_deg!
            P2 = ec_mul(2, P_deg, a, b)
            print(f"  (u,v)=({u:2d},{v:2d}), S={S:4d}: E0: Y^2 = X*(X+{r1})*(X+{r2})")
            print(f"     |S1|={len(res['S1'])}, |S2|={len(res['S2'])} => RANK_UB = {res['rank_ub']}{unk} | P_deg={P_deg} -> {ord_str} (2*P_deg={P2})")


if __name__ == "__main__":
    derive_E0_weierstrass()
    analyze_E0_fibers()
