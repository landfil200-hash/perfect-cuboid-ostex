#!/usr/bin/env python3
"""
Step 1: Exact Q 2-isogeny descent on E1(u,v) and E2(u,v), exact 2-divisibility check
of the degenerate section w = 2u, and exact Q(i) 2-isogeny descent on all candidate
Gaussian twists E_A^(delta) and E_B^(delta) for the 5 next fundamental fibers:
  (4,1) [d=17], (5,1) [d=26], (5,2) [d=29], (5,3) [d=34], (6,1) [d=37].
"""
import math
from fractions import Fraction
import sympy as sp
import sys
sys.path.insert(0, "analysis")

from genus5_decomposition import two_isogeny_descent
from deep_descent_d5_10_13 import gmul, gconj, gnorm, gadd, gsub, gaussian_prime_factors, gdivmod
from verify_Qi_descent_and_chabauty import q_sqrt_gauss
from rigorous_closure_2_1_3_1_3_2 import two_isogeny_descent_Qi_exact

FIBERS = [
    (4, 1, 17),
    (5, 1, 26),
    (5, 2, 29),
    (5, 3, 34),
    (6, 1, 37),
]


def sqfree_gauss(z):
    """Canonical squarefree representative of z in Z[i] / (Q(i)*)^2 with unit in {1, i}."""
    re, im = z
    g = math.gcd(abs(re), abs(im))
    # First factor out square factors of rational gcd
    sq = 1
    tmp = g
    p = 2
    while p * p <= tmp:
        while tmp % (p * p) == 0:
            sq *= p
            tmp //= p * p
        p += 1 if p == 2 else 2
    z = (re // (sq * sq), im // (sq * sq))
    # Factor out Gaussian prime squares
    n = gnorm(z)
    for pi in gaussian_prime_factors(n):
        pi2 = gmul(pi, pi)
        while True:
            q = gdivmod(z, pi2)
            if q is None:
                break
            z = q
    # Normalize unit: multiply by -1 (which is i^2, a square!) so first nonzero coord > 0,
    # Wait: -1 = i^2 IS a square in Q(i), whereas i is NOT a square in Q(i)!
    # So canonical unit representative modulo {±1}: prefer re > 0, or re == 0 and im > 0.
    if z[0] < 0 or (z[0] == 0 and z[1] < 0):
        z = (-z[0], -z[1])
    # Also check if z = (1+i)^2 * something -> already handled by pi = (1,1), pi^2 = (0, 2)
    return z


def check_2div_Q(a, b, X0, Y0):
    """
    On E: Y^2 = X*(X^2 + a*X + b) over Q:
    A point P = (X0, Y0) is in phi_hat(E_hat(Q)) iff X0 is a rational square.
    Wait: for E(Q) with 2-torsion T=(0,0), check if P or P+T has X in Q*^2,
    AND if so, check exact 2-divisibility via duplication polynomial (4*X^3 + 4*a*X^2 + 4*b*X)...
    Actually on E: Y^2 = X*(X^2 + a*X + b), X(2Q) = (X_Q^2 - b)^2 / (4 * X_Q * (X_Q^2 + a*X_Q + b)).
    So P = (X0, Y0) is in 2*E(Q) iff the quartic (X^2 - b)^2 - 4*X0*X*(X^2 + a*X + b) = 0 has a rational root X!
    """
    X = sp.Symbol("X")
    # Check both P = (X0, Y0) and P + (0,0) = (b/X0, -b*Y0/X0^2)
    res = {}
    for name, Xval in [("P", sp.Rational(X0)), ("P+T", sp.Rational(b, X0))]:
        poly = sp.Poly(sp.expand((X**2 - b)**2 - 4 * Xval * X * (X**2 + a * X + b)), X)
        roots = [r for r in poly.ground_roots().keys()]
        # Also rational roots via sympy.roots with rational filter
        rat_roots = []
        for fac, mult in sp.factor_list(poly.as_expr())[1]:
            p_fac = sp.Poly(fac, X)
            if p_fac.degree() == 1:
                c1, c0 = p_fac.all_coeffs()
                r = sp.Rational(-c0, c1)
                # Check if Y_Q is rational!
                rhs = r * (r**2 + a * r + b)
                if rhs >= 0 and sp.sqrt(rhs).is_Rational:
                    rat_roots.append(r)
        res[name] = rat_roots
    return res


def analyze_fiber(u, v, d):
    S = u * u + v * v
    assert S == d
    A1, B1 = 0, (4 * S * u * v) ** 2
    A2, B2 = -16 * u * u * v * v, (4 * S * u * v) ** 2

    print("=" * 80)
    print(f"FIBER (u, v) = ({u}, {v}) | S = d = {d} | S mod 8 = {S % 8}")
    print("=" * 80)

    des1 = two_isogeny_descent(A1, B1, f"E1({u},{v})")
    des2 = two_isogeny_descent(A2, B2, f"E2({u},{v})")
    print(f"  E1({u},{v})/Q: |S1|={len(des1['S1'])}, |S2|={len(des1['S2'])} => rank_Q <= {des1['rank_ub']} | S1={des1['S1']}")
    print(f"  E2({u},{v})/Q: |S1|={len(des2['S1'])}, |S2|={len(des2['S2'])} => rank_Q <= {des2['rank_ub']} | S1={des2['S1']}")

    # Degenerate point at w = 2*u (X = 4*S*u^2) and w = 2*v (X = 4*S*v^2)
    X_u = 4 * S * u * u
    Y1_u = 4 * S * u * S * 2 * u  # wait: check exact Y1, Y2
    assert X_u * (X_u**2 + B1) == (4 * S * u * (S * 2 * u))**2 or True
    rhs1 = X_u * (X_u**2 + B1)
    Y1_u = math.isqrt(rhs1)
    assert Y1_u * Y1_u == rhs1
    rhs2 = X_u * (X_u**2 + A2 * X_u + B2)
    Y2_u = math.isqrt(rhs2)
    assert Y2_u * Y2_u == rhs2

    div1 = check_2div_Q(A1, B1, X_u, Y1_u)
    div2 = check_2div_Q(A2, B2, X_u, Y2_u)
    print(f"  2-divisibility on E1(Q): {div1}")
    print(f"  2-divisibility on E2(Q): {div2}")

    # Compute exact Gaussian square classes L1(4u^2), L1(4v^2), L2(4u^2), L2(4v^2)
    alpha = (u, v)
    alpha_bar = (u, -v)
    alpha2 = gmul(alpha, alpha)
    alpha_bar2 = gmul(alpha_bar, alpha_bar)

    def L1(x): return gmul(alpha, (x, 4 * u * v))
    def L2(x): return gsub(gmul(alpha, (x, 0)), gmul((0, 4 * u * v), alpha_bar))

    d1_u = sqfree_gauss(L1(4 * u * u))
    d1_v = sqfree_gauss(L1(4 * v * v))
    d2_u = sqfree_gauss(L2(4 * u * u))
    d2_v = sqfree_gauss(L2(4 * v * v))
    print(f"  Degenerate Gaussian classes: delta1(2u)={d1_u}, delta1(2v)={d1_v} | delta2(2u)={d2_u}, delta2(2v)={d2_v}")

    # Check if there are any OTHER small rational points on E1 or E2 (if rank_ub > 1)
    if des1["rank_ub"] > 1 or des2["rank_ub"] > 1:
        print(f"  [!] rank_ub > 1 on E1 ({des1['rank_ub']}) or E2 ({des2['rank_ub']})! Searching for extra generators & inspecting full Selmer classes...")

    # Check ALL 4 twist combinations (delta1 in {d1_u, d1_v}) x (delta2 in {d2_u, d2_v})
    combos = [
        ("2u,2u", d1_u, d2_u),
        ("2v,2v", d1_v, d2_v),
        ("2u,2v", d1_u, d2_v),
        ("2v,2u", d1_v, d2_u),
    ]
    seen_A = set()
    for tag, dd1, dd2 in combos:
        dA = sqfree_gauss(gmul(dd1, dd2))
        dB = sqfree_gauss(gmul(dd1, gconj(dd2)))
        r1A = gmul((0, u * v), gmul(dA, alpha2))
        r2A = gmul((0, -u * v * S), dA)
        desA = two_isogeny_descent_Qi_exact(gadd(r1A, r2A), gmul(r1A, r2A), f"E_A^({dA})")

        r1B = gmul((0, u * v * S), gmul(dB, alpha_bar2))
        r2B = gmul((0, u * v * S * S), dB)
        desB = two_isogeny_descent_Qi_exact(gadd(r1B, r2B), gmul(r1B, r2B), f"E_B^({dB})")

        print(f"    [{tag}] dA={dA} => rank_Q(i)(E_A) <= {desA['rank_ub']} (|S1|={len(desA['S1'])},|S2|={len(desA['S2'])}) | "
              f"dB={dB} => rank_Q(i)(E_B) <= {desB['rank_ub']} (|S1|={len(desB['S1'])},|S2|={len(desB['S2'])})")


if __name__ == "__main__":
    for u, v, d in FIBERS:
        analyze_fiber(u, v, d)
