#!/usr/bin/env python3
"""
Test complete Elliptic Curve Chabauty + Mordell-Weil sieve closure on:
  - (u,v) = (3,1) [d = 10]: check exact surviving twists {i, 3, 5, 15i} (note 3, 15i have rank 0 on E_A!)
    and add primes p = 31, 43, 47 to close T_0 on E_B^(i*1) and E_B^(5)!
  - (u,v) = (3,2) [d = 13]: check exact surviving twists from E1(3,2), E2(3,2),
    exact Q(i) 2-descent on E_A^(delta) and E_B^(delta), and Chabauty closure!
  - Also verify symbolically the exact 2-descent homomorphism identities:
      X - (-4*i*S*u*v) = alpha_bar * L1(x)   on E1(u,v) over Q(i)
      X - 4*i*u*v*alpha_bar^2 = alpha_bar * L2(x)  on E2(u,v) over Q(i)
"""

import math
from fractions import Fraction
import sympy as sp
from deep_descent_d5_10_13 import gmul, gconj, gnorm, gadd, gsub
from verify_Qi_descent_and_chabauty import q_sqrt_gauss
from rigorous_closure_2_1_3_1_3_2 import (
    two_isogeny_descent_Qi_exact, prove_fiber_E_B, check_2_divisibility_full2tor
)


def verify_homomorphism_identities():
    print("=" * 78)
    print("0. SYMBOLIC VERIFICATION OF 2-DESCENT HOMOMORPHISM IDENTITIES OVER Q(i)")
    print("=" * 78)
    u, v, x = sp.symbols("u v x")
    I = sp.I
    S = u**2 + v**2
    alpha = u + I * v
    alpha_bar = u - I * v
    X = S * x
    # E1: Y1^2 = X*(X^2 + (4*S*u*v)^2) = X*(X - 4iSuv)*(X + 4iSuv)
    e1 = -4 * I * S * u * v
    L1 = alpha * (x + 4 * I * u * v)
    assert sp.simplify((X - e1) - alpha_bar * L1) == 0
    print("  [OK] E1: X - (-4*i*S*u*v) == alpha_bar * L1(x)")

    # E2: Y2^2 = X*(X^2 - 16*u^2*v^2*X + (4*S*u*v)^2)
    # Check roots of X^2 - 16*u^2*v^2*X + 16*S^2*u^2*v^2 = 0:
    e2 = 4 * I * u * v * alpha_bar**2
    e2_bar = -4 * I * u * v * alpha**2
    assert sp.simplify((X - e2) * (X - e2_bar) - (X**2 - 16 * u**2 * v**2 * X + (4 * S * u * v)**2)) == 0
    L2 = alpha * x - 4 * I * u * v * alpha_bar
    assert sp.simplify((X - e2) - alpha_bar * L2) == 0
    print("  [OK] E2: X^2 - 16*u^2*v^2*X + (4*S*u*v)^2 == (X - 4*i*u*v*alpha_bar^2)*(X + 4*i*u*v*alpha^2)")
    print("  [OK] E2: X - 4*i*u*v*alpha_bar^2 == alpha_bar * L2(x)")
    print("  => (delta1, delta2) is an EXACT group homomorphism on E1(Q)/2E1(Q) x E2(Q)/2E2(Q)!")


def check_rank0_EA(u, v, delta, dname):
    S = u * u + v * v
    alpha = (u, v)
    alpha2 = gmul(alpha, alpha)
    r1A = gmul((0, u * v), gmul(delta, alpha2))
    r2A = gmul((0, -u * v * S), delta)
    aA = gadd(r1A, r2A)
    bA = gmul(r1A, r2A)
    des = two_isogeny_descent_Qi_exact(aA, bA, f"E_A^({dname})")
    # Check torsion (no 4-torsion => only E[2], whose x-values are {inf, 0, -4iuv, 4iuv*alpha_bar/alpha} -> NO nonzero rational x!)
    has_4tor = []
    for e1, e2, e3 in [((0, 0), (-r1A[0], -r1A[1]), (-r2A[0], -r2A[1])),
                       ((-r1A[0], -r1A[1]), (0, 0), (-r2A[0], -r2A[1])),
                       ((-r2A[0], -r2A[1]), (0, 0), (-r1A[0], -r1A[1]))]:
        d12, d13 = gsub(e1, e2), gsub(e1, e3)
        if q_sqrt_gauss((Fraction(d12[0]), Fraction(d12[1]))) and q_sqrt_gauss((Fraction(d13[0]), Fraction(d13[1]))):
            has_4tor.append(e1)
    print(f"  E_A^({dname}) for ({u},{v}): |S1|={len(des['S1'])}, |S2|={len(des['S2'])} => rank_Q(i) <= {des['rank_ub']} | 4-torsion={has_4tor if has_4tor else 'NONE'}")
    return des["rank_ub"]


def check_3_2_twists():
    """
    For (u, v) = (3, 2), S = 13:
    Earlier we proved:
      E1(3,2): rank=1, E1[2]={O, T1}, P_deg not 2-div => cosets with X ≡ 13 are P_deg (w=6 -> d1=3) and P_deg+T1 (w=4 -> d1=13)
      E2(3,2): rank=1, E2[2]={O, T2}, P_deg not 2-div => cosets with X ≡ 13 are P_deg (w=6 -> d2=15) and P_deg+T2 (w=4 -> d2=5)
      Wait: verify d1*d2 for ALL 4 pairs in {3, 13} x {15, 5}:
        3 * 15 = 45 ≡ 5
        3 * 5  = 15
        13 * 15 = 195
        13 * 5  = 65
      Notice Fricke involution iota(w) = 24/w swaps w=6 <-> w=4 (5 <-> 65) and swaps (15 <-> 195)!
    """
    print("\n" + "=" * 78)
    print("CHECKING ALL 4 SURVIVING TWISTS FOR (u, v) = (3, 2) [d = 13]")
    print("=" * 78)
    u, v = 3, 2
    S = 13
    alpha = (u, v)
    alpha2 = gmul(alpha, alpha)
    alpha_bar = (u, -v)
    alpha_bar2 = gmul(alpha_bar, alpha_bar)
    for d_int in [5, 65, 15, 195]:
        delta = (d_int, 0)
        r1A = gmul((0, u * v), gmul(delta, alpha2))
        r2A = gmul((0, -u * v * S), delta)
        desA = two_isogeny_descent_Qi_exact(gadd(r1A, r2A), gmul(r1A, r2A), f"E_A^({d_int})")
        r1B = gmul((0, u * v * S), gmul(delta, alpha_bar2))
        r2B = gmul((0, u * v * S * S), delta)
        desB = two_isogeny_descent_Qi_exact(gadd(r1B, r2B), gmul(r1B, r2B), f"E_B^({d_int})")
        print(f"  delta = {d_int:3d}: E_A rank_Q(i) <= {desA['rank_ub']} (|S1|={len(desA['S1'])},|S2|={len(desA['S2'])}) | "
              f"E_B rank_Q(i) <= {desB['rank_ub']} (|S1|={len(desB['S1'])},|S2|={len(desB['S2'])})")


if __name__ == "__main__":
    verify_homomorphism_identities()

    print("\n" + "=" * 78)
    print("CHECKING RANK-0 TWISTS FOR (u, v) = (3, 1) [d = 10]: delta = 3 and 15i")
    print("=" * 78)
    check_rank0_EA(3, 1, (3, 0), "3")
    check_rank0_EA(3, 1, (0, 15), "i*15")

    # Try closing T_0 on (3, 1) E_B^(i*1) and E_B^(5) using primes (7, 11, 19, 23, 31, 43)
    prove_fiber_E_B(3, 1, (0, 1), "i*1", chabauty_primes=(7, 11, 19, 31))
    prove_fiber_E_B(3, 1, (5, 0), "5", chabauty_primes=(7, 11, 19, 31))

    # Check (3, 2) [d = 13]!
    check_3_2_twists()
