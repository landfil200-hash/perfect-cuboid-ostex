#!/usr/bin/env python3
"""
1. Check exact Q-ranks of ALL 5 Jacobian factors (E1, E2, E0, E4, E5) and their (-1)-twists
   for (5,2) [d=29] and (6,1) [d=37], PLUS search for actual Q(i)-points on E_D/E_A/E_B
   to separate genuine rank >= 2 from 2-Selmer / Sha[2] slack!
2. Also check E_B^(105), E_B^(3885) on (6,1) [d=37] (which ALREADY have rank_Q(i) <= 1!),
   and check smaller-order prime closures on (4,1) [d=17] via E_B^(15), E_B^(255), E_D^(1), E_D^(17i) and E_C!
"""
import math
from fractions import Fraction
import sys
sys.path.insert(0, "analysis")

from genus5_decomposition import two_isogeny_descent
from deep_descent_d5_10_13 import gmul, gconj, gnorm, gadd, gsub
from verify_Qi_descent_and_chabauty import q_sqrt_gauss, qadd, qsub, qmul, qinv, qneg, ec_Qi_add
from close_17_26_34 import check_general_chabauty_curve, make_EC_case, make_ED_case, make_EA_EB_case


def check_all_5_factors_Q(u, v):
    S = u * u + v * v
    print(f"\n=== ALL 5 JACOBIAN FACTORS OVER Q AND Q(i) FOR ({u}, {v}) [d = {S}] ===")
    factors = [
        ("E1", 0, (4 * S * u * v) ** 2),
        ("E2", -16 * u * u * v * v, (4 * S * u * v) ** 2),
        ("E0", S * (u + v) ** 2 + S * (u - v) ** 2, S * (u + v) ** 2 * S * (u - v) ** 2),
        ("E4", -2 * S**2 * u * v - 2 * S * u * v * (u + v)**2, 4 * S**3 * u**2 * v**2 * (u + v)**2),
        ("E5",  2 * S**2 * u * v + 2 * S * u * v * (u - v)**2, 4 * S**3 * u**2 * v**2 * (u - v)**2),
    ]
    for name, a, b in factors:
        dQ = two_isogeny_descent(a, b, f"{name}/Q")
        dQm1 = two_isogeny_descent(-a, b, f"{name}^(-1)/Q")
        print(f"  {name}: rank_Q <= {dQ['rank_ub']} (|S1|={len(dQ['S1'])},|S2|={len(dQ['S2'])}) | "
              f"rank_Q(E^-1) <= {dQm1['rank_ub']} (|S1|={len(dQm1['S1'])},|S2|={len(dQm1['S2'])}) | "
              f"sum (Q(i)) <= {dQ['rank_ub'] + dQm1['rank_ub']}")


def search_small_Qi_points_ED(u, v, d1, max_h=40):
    """Search for extra small rational/Gaussian points on E_D^(d1) : Y^2 = X*(X+r1)*(X+r2) over Q(i)
    (specifically checking if a second independent point exists, proving genuine rank >= 2!)."""
    r1, r2, scale, shift, P_deg = make_ED_case(u, v, d1, 2 * u if d1 in ((5, 0), (0, 3)) else 2 * v)
    # Also check ALL rational x = p/q (small p, q) and see if delta1 * L1 * L2 * L2bar is a square in Q(i)!
    S = u * u + v * v
    alpha = (u, v)
    alpha_bar = (u, -v)
    hits_xQ = []
    for p in range(-200, 201):
        for q in range(1, 35):
            if math.gcd(abs(p), q) != 1:
                continue
            # x = p/q -> scale L1, L2, L2bar by q:
            # q*L1 = alpha*(p + 4*i*u*v*q)
            # q*L2 = alpha*p - 4*i*u*v*q*alpha_bar
            # q*L2bar = alpha_bar*p + 4*i*u*v*q*alpha
            # Need q * d1 * (q*L1)*(q*L2)*(q*L2bar) to be a square in Z[i]!
            qL1 = gmul(alpha, (p, 4 * u * v * q))
            qL2 = gsub(gmul(alpha, (p, 0)), gmul((0, 4 * u * v * q), alpha_bar))
            qL2b = gadd(gmul(alpha_bar, (p, 0)), gmul((0, 4 * u * v * q), alpha))
            prod = gmul((q, 0), gmul(d1, gmul(qL1, gmul(qL2, qL2b))))
            if prod == (0, 0):
                continue
            rt = q_sqrt_gauss((Fraction(prod[0]), Fraction(prod[1])))
            if rt is not None:
                hits_xQ.append(Fraction(p, q))
    print(f"  Small rational-x points on E_D^({d1}) for ({u},{v}): {sorted(set(hits_xQ))}")
    return hits_xQ


def search_small_Qi_points_EA_EB(u, v, delta, which):
    """Search for small rational x = p/q with point on E_A^(delta) or E_B^(delta) over Q(i)."""
    S = u * u + v * v
    alpha = (u, v)
    alpha_bar = (u, -v)
    hits = []
    for p in range(-300, 301):
        if p == 0: continue
        for q in range(1, 30):
            if math.gcd(abs(p), q) != 1: continue
            qL1 = gmul(alpha, (p, 4 * u * v * q))
            qL2 = gsub(gmul(alpha, (p, 0)), gmul((0, 4 * u * v * q), alpha_bar))
            qL2b = gadd(gmul(alpha_bar, (p, 0)), gmul((0, 4 * u * v * q), alpha))
            fac = qL2 if which == "A" else qL2b
            prod = gmul((p * q, 0), gmul(delta, gmul(qL1, fac)))
            if prod == (0, 0): continue
            if q_sqrt_gauss((Fraction(prod[0]), Fraction(prod[1]))) is not None:
                hits.append(Fraction(p, q))
    print(f"  Small rational-x points on E_{which}^({delta}) for ({u},{v}): {sorted(set(hits))}")
    return hits


check_all_5_factors_Q(5, 2)
check_all_5_factors_Q(6, 1)

print("\n=== POINT SEARCH ON (5, 2) [d = 29] ===")
search_small_Qi_points_ED(5, 2, (5, 0))
search_small_Qi_points_ED(5, 2, (29, 0))
search_small_Qi_points_EA_EB(5, 2, (21, 0), "A")
search_small_Qi_points_EA_EB(5, 2, (21, 0), "B")
search_small_Qi_points_EA_EB(5, 2, (105, 0), "A")
search_small_Qi_points_EA_EB(5, 2, (105, 0), "B")

print("\n=== POINT SEARCH ON (6, 1) [d = 37] ===")
search_small_Qi_points_ED(6, 1, (0, 3))
search_small_Qi_points_ED(6, 1, (0, 37))
search_small_Qi_points_EA_EB(6, 1, (35, 0), "A")
search_small_Qi_points_EA_EB(6, 1, (35, 0), "B")
search_small_Qi_points_EA_EB(6, 1, (105, 0), "B")
search_small_Qi_points_EA_EB(6, 1, (3885, 0), "B")

print("\n=== CHECK FASTER PRIMES ON (4, 1) [d = 17] E_C^(15), E_C^(15i), E_B^(15), E_B^(255) ===")
WIDE_PRIMES = (7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151)
check_general_chabauty_curve("(4,1) E_C^(15)",  *make_EC_case(4, 1, (15, 0), 8), WIDE_PRIMES)
check_general_chabauty_curve("(4,1) E_C^(15i)", *make_EC_case(4, 1, (0, 15), 2), WIDE_PRIMES)
check_general_chabauty_curve("(4,1) E_B^(15)",  *make_EA_EB_case(4, 1, (15, 0), "B", 8), WIDE_PRIMES)
check_general_chabauty_curve("(4,1) E_B^(255)", *make_EA_EB_case(4, 1, (255, 0), "B", 2), WIDE_PRIMES)
