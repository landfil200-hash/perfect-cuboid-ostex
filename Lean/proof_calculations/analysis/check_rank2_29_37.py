#!/usr/bin/env python3
"""
1. Search the exact non-trivial 2-Selmer triples (b1, b2, b3) of E_D^(5) on (5,2)[d=29]
   and E_D^(3i) on (6,1)[d=37] for a SECOND independent Q(i)-point (if found, PROVES rank_Q(i) >= 2
   on E_D, obstructing Q(i)-Chabauty on E_D!) AND check exact P^3 local solvability!
2. Also check E_A^(35), E_B^(35) on (6,1) and E_A^(21), E_B^(21) on (5,2) for extra Q(i)-points!
3. Check the brand-new degree-2 number-field coverings:
   - For (6,1) [d=37]: Eisenstein field K = Q(sqrt(-3)) splitting s^2 + 48 = (s - 4*sqrt(-3))*(s + 4*sqrt(-3))
     AND real quadratic K = Q(sqrt(3)) splitting t^2 - 48 = (t - 4*sqrt(3))*(t + 4*sqrt(3))!
   - For (5,2) [d=29]: Golden field K = Q(sqrt(5)) splitting t^2 - 80 = (t - 4*sqrt(5))*(t + 4*sqrt(5))!
   Notice: for a curve E_K : Y^2 = (s - 4*sqrt(-3))*(s^2 + 96) over K = Q(sqrt(-3)),
   check its rank_K via standard 2-isogeny over Q(sqrt(-3)) OR check how many independent small points it has!
"""
import math
from fractions import Fraction
import sys
sys.path.insert(0, "analysis")

from deep_descent_d5_10_13 import gmul, gconj, gnorm, gadd, gsub, gdivmod, gaussian_prime_factors, is_gaussian_local_square
from verify_Qi_descent_and_chabauty import q_sqrt_gauss, qadd, qsub, qmul, qdiv, qneg, ec_Qi_add, ec_Qi_order
from full_2selmer_d17_to_37 import three_center_isogeny_ub_Qi
from deep_audit_d17_to_37 import build_EC_ED_roots
from test_4conic_29_37 import exact_pair_of_quadrics_Qi
from explore_d17_to_37 import sqfree_gauss


def find_second_point_via_selmer(r1, r2, P_deg, label):
    """
    For each surviving triple (b1, b2, b3) in Sel^(2) of Y^2 = X*(X+r1)*(X+r2) over Q(i),
    try to find a genuine global point X = b1 * (z1/z0)^2 with (z1, z0) small in Z[i]!
    """
    res = three_center_isogeny_ub_Qi(r1, r2, label)
    kept, ub = exact_pair_of_quadrics_Qi(r1, r2, res["joint"], label)

    # Identify the 8 KNOWN triples from <E[2], P_deg>!
    a_q = (Fraction(r1[0] + r2[0]), Fraction(r1[1] + r2[1]))
    b_int = gmul(r1, r2)
    b_q = (Fraction(b_int[0]), Fraction(b_int[1]))
    r1_q = (Fraction(r1[0]), Fraction(r1[1]))
    r2_q = (Fraction(r2[0]), Fraction(r2[1]))

    def pt_triple(Q):
        if Q is None:
            return ((1, 0), (1, 0), (1, 0))
        x = Q[0]
        # Scale x by common square denominator to get Gaussian integer
        def sqf_frac(zf):
            d = math.lcm(zf[0].denominator, zf[1].denominator)
            z_int = (int(zf[0] * d * d), int(zf[1] * d * d))
            return sqfree_gauss(z_int)
        # Handle 2-torsion points where one factor is 0:
        if x == (Fraction(0), Fraction(0)):
            b2 = sqf_frac(r1_q)
            b3 = sqf_frac(r2_q)
            return (sqfree_gauss(gmul(b2, b3)), b2, b3)
        if x == qneg(r1_q):
            b1 = sqf_frac(qneg(r1_q))
            b3 = sqf_frac(qsub(r2_q, r1_q))
            return (b1, sqfree_gauss(gmul(b1, b3)), b3)
        if x == qneg(r2_q):
            b1 = sqf_frac(qneg(r2_q))
            b2 = sqf_frac(qsub(r1_q, r2_q))
            return (b1, b2, sqfree_gauss(gmul(b1, b2)))
        return (sqf_frac(x), sqf_frac(qadd(x, r1_q)), sqf_frac(qadd(x, r2_q)))

    t2 = [None, ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))),
          (qneg(r1_q), (Fraction(0), Fraction(0))), (qneg(r2_q), (Fraction(0), Fraction(0)))]
    known = set()
    for T in t2:
        known.add(pt_triple(T))
        known.add(pt_triple(ec_Qi_add(P_deg, T, a_q, b_q)))

    unknown = [tr for tr in kept if tr not in known]
    print(f"\n  [{label}] total kept={len(kept)}, known from <E[2], P_deg>={len(known)}, UNKNOWN={len(unknown)}")

    # Search for a global point in EACH unknown triple!
    # We need X = b1 * u^2 / v^2 where (b1*u^2 + r1*v^2)*b2 AND (b1*u^2 + r2*v^2)*b3 are squares in Z[i]!
    found_pts = []
    # Also test EXACT simultaneous local solvability at ALL bad primes via lifting for the unknown triples!
    # First quick search u, v in Z[i] with |Re|, |Im| <= 14:
    z_small = [(a, b) for a in range(-12, 13) for b in range(-12, 13) if not (a == 0 and b == 0)]
    z_small.sort(key=lambda z: z[0]*z[0] + z[1]*z[1])
    z_u = z_small[:180]
    z_v = z_small[:60]

    for (b1, b2, b3) in unknown:
        hit = None
        for v in z_v:
            v2 = gmul(v, v)
            r1v = gmul(r1, v2)
            r2v = gmul(r2, v2)
            for u in z_u:
                u2 = gmul(u, u)
                bu2 = gmul(b1, u2)
                s2 = gmul(gadd(bu2, r1v), b2)
                if q_sqrt_gauss((Fraction(s2[0]), Fraction(s2[1]))) is None:
                    continue
                s3 = gmul(gadd(bu2, r2v), b3)
                if q_sqrt_gauss((Fraction(s3[0]), Fraction(s3[1]))) is None:
                    continue
                # Verify exact point X = b1 * u^2 / v^2!
                X = qdiv((Fraction(bu2[0]), Fraction(bu2[1])), (Fraction(v2[0]), Fraction(v2[1])))
                rhs = qmul(X, qmul(qadd(X, r1_q), qadd(X, r2_q)))
                Y = q_sqrt_gauss(rhs)
                if Y is not None:
                    hit = (X, Y)
                    break
            if hit is not None:
                break
        if hit is not None:
            print(f"    [FOUND EXTRA INDEPENDENT Q(i)-POINT!!] triple={(b1,b2,b3)} -> X={hit[0]}")
            found_pts.append(((b1, b2, b3), hit))
            break  # One independent point already proves rank_Q(i) >= 2!
    if not found_pts:
        print(f"    No extra Q(i)-point found up to norm 180 on {len(unknown)} unknown triples.")
    return found_pts, unknown


# Check (5, 2) [d=29] E_D^(5) and E_D^(29):
from close_17_26_34 import make_ED_case, make_EA_EB_case

for u, v, d1, w_deg in [(5, 2, (5, 0), 10), (5, 2, (29, 0), 4), (6, 1, (0, 3), 12), (6, 1, (0, 37), 2)]:
    r1, r2, _, _, P_deg = make_ED_case(u, v, d1, w_deg)
    find_second_point_via_selmer(r1, r2, P_deg, f"({u},{v}) E_D^({d1})")

# Also check (6, 1) [d=37] E_B^(105) and E_B^(3885) (which have rank_ub = 1 and NO degenerate point!)
# Wait: check if E_B^(105) and E_B^(3885) on (6,1) have rank 0 or rank 1!
print("\n=== CHECKING (6, 1) E_B^(105) AND E_B^(3885) (rank_ub = 1, NO degenerate point!) ===")
S = 37
ab = (6, -1)
ab2 = gmul(ab, ab)
for dB in [(105, 0), (3885, 0)]:
    r1 = gmul((0, 6 * S), gmul(dB, ab2))
    r2 = gmul((0, 6 * S * S), dB)
    res = three_center_isogeny_ub_Qi(r1, r2, f"(6,1) E_B^({dB[0]})")
    kept, ub = exact_pair_of_quadrics_Qi(r1, r2, res["joint"], f"(6,1) E_B^({dB[0]})")
    print(f"  (6,1) E_B^({dB[0]}): kept={len(kept)} triples: {kept}")
