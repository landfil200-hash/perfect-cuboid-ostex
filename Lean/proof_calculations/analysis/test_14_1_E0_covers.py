#!/usr/bin/env python3
"""
Test ALL 4-root elliptic covers pinned by RANK-1 E_0 on Fiber (14, 1) [S = 197]:
  1) On X_{E1, E2} over real quadratic UFD K = Q(sqrt(197)) [h(197) = 1]:
     The 3rd pairwise quartic E_{C3} ~ E_0 has EXACT Q-rank 1!
     Its 4-root covers drop one root from {p1, m1} and one from {ps, ms, p2, m2}?
     Let's check ALL 6 roots of X_{E1, E2} = (T^2 - (u^2-v^2)^2)*(T^2 - (u+v)^2*S)*(T^2 - (u-v)^2*S)
     and specifically the 4-root covers pinned ONLY by E_{C3} ~ E_0!
  2) On H_2 = X_{E4, E5} over Gaussian UFD Q(i) [h(-1) = 1]:
     H_2: y^2 = (1 - x^2)*(1 + x^2)*((u+v)^2*x^2 + (u-v)^2),
     where Q1 = 1 - x^2, Q2 = 1 + x^2, Q3 = (u+v)^2*x^2 + (u-v)^2.
     Check which pairwise quartic of H_2 is E_0 (rank 1!), compute its COMPLETE Q-image,
     and compute K-rank bounds over Q(i) for ALL 4-root covers pinned ONLY by E_0!
  3) Also check Model A's H_21 over Q(sqrt(26)) [h(26)=2] for (13, 4) where C_23 = E_2 has rank 1!
"""
import math, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from deep_audit_41_to_65 import find_full_2selmer_generators_Q, sqfree_int
from check_full_2selmer_58_61_65 import full_2selmer_P3_Q


def j_inv(a, b):
    return sp.Rational(256 * (a**2 - 3*b)**3, b**2 * (a**2 - 4*b))


def test_14_1_E0_covers():
    u, v = 14, 1
    S = u*u + v*v  # 197 (prime, 1 mod 4, h(197) = 1!)
    A = 4*u*v      # 56
    B1 = 4*S*u*v
    std = {
        "E1": (0, B1*B1),
        "E2": (-16*u*u*v*v, B1*B1),
        "E0": (S*(u+v)**2 + S*(u-v)**2, (S*(u+v)*(u-v))**2),
        "E4": (-2*S**2*u*v - 2*S*u*v*(u+v)**2, 4*S**3*u**2*v**2*(u+v)**2),
        "E5": ( 2*S**2*u*v + 2*S*u*v*(u-v)**2, 4*S**3*u**2*v**2*(u-v)**2),
    }

    print("=" * 84)
    print("PART A: H_2 = X_{E4, E5} OVER Q(i) — E_0-PINNED 4-ROOT COVERS ON (14, 1) [S=197]")
    print("=" * 84, flush=True)
    # H_2: y^2 = 4*A*S * (1 - x^2)*(1 + x^2)*((u+v)^2*x^2 + (u-v)^2),  x = (w^2 - A)/(w^2 + A)
    # On C_{u,v}:
    #   Q1 = 1 - x^2 = 4*A*w^2 / (w^2+A)^2             => A * sq = 14 * sq (actually 4*A = 16*u*v -> u*v * sq!)
    #   Q2 = 1 + x^2 = 2*G^2 / (S*(w^2+A)^2)           => 2*S * sq
    #   Q3 = (u+v)^2*x^2 + (u-v)^2 = 2*D^2 / (w^2+A)^2 => 2 * sq
    # Check pairwise quartics:
    #   Q1*Q2 = 2*A*S * sq -> (u*v*2*S) * sq  (Wait: 2*u*v*S = 28*197 ~ 7*197)
    #   Q1*Q3 = 2*A   * sq -> (2*u*v) * sq
    #   Q2*Q3 = S     * sq -> S * sq
    # Check which of Q1*Q2, Q1*Q3, Q2*Q3 is E_0!!
    # Note Q2*Q3 = (1 + x^2)*((u+v)^2*x^2 + (u-v)^2) = S * sq!
    # Wait: (1 + x^2)*((u+v)^2*x^2 + (u-v)^2) = (u+v)^2 * (x^2 + 1)*(x^2 + ((u-v)/(u+v))^2)!
    # Let p1 = 1, q1 = ((u-v)/(u+v))^2: B = 1 + q1, C = q1 =>
    # Jacobian of y^2 = S*(x^2 + 1)*(x^2 + q1) has roots 0, -S*(u+v)^2, -S*(u-v)^2?!
    # CHECK: B^2 - 4*C = (1 - q1)^2 = (4uv/(u+v)^2)^2!
    # Let's check j-invariants of all 3 pairwise quartics of H_2!
    h2_pairs = [
        ("H2_Q1Q2 (1-x^2)(1+x^2)", 2*u*v*S, -1, 1),   # Wait: (1-x^2)(1+x^2) = -(x^2-1)(x^2+1), twist by -2*u*v*S
        ("H2_Q1Q3 (1-x^2)((u+v)^2x^2+(u-v)^2)", -2*u*v, -1, Fraction((u-v)**2, (u+v)**2)),
        ("H2_Q2Q3 (1+x^2)((u+v)^2x^2+(u-v)^2)", S, 1, Fraction((u-v)**2, (u+v)**2)),
    ]
    for name, d_tw, p_q, q_q in h2_pairs:
        # y^2 = d_tw * (x^2 + p_q)*(x^2 + q_q)
        Bc = p_q + q_q; Cc = p_q * q_q
        aj = -2 * d_tw * Bc; bj = d_tw**2 * (Bc**2 - 4*Cc)
        jj = j_inv(aj, bj); jjd = j_inv(-2*aj, aj*aj - 4*bj)
        print(f"  {name:38s}: j=={[k for k,(a,b) in std.items() if j_inv(a,b)==jj]} dual=={[k for k,(a,b) in std.items() if j_inv(a,b)==jjd]}")

    # H2_Q2Q3 IS E_0 (EXACT RANK 1 ON (14, 1))!!
    # Look at H2_Q2Q3: y^2 = S * (x^2 + 1) * ((u+v)^2*x^2 + (u-v)^2)
    #   = S * (x - i)*(x + i) * ((u+v)*x - i*(u-v))*((u+v)*x + i*(u-v))!!
    # IT SPLITS COMPLETELY OVER Q(i) INTO 4 LINEAR FACTORS!!
    # AND BECAUSE E_0 HAS EXACT Q-RANK 1 ON (14, 1), ITS FULL 2-DESCENT IMAGE ON H2_Q2Q3(Q) / 2 H2_Q2Q3(Q)
    # PINS THE EXACT SQUARE CLASSES OF (x - i) AND ((u+v)*x - i*(u-v)) IN Q(i)*/(Q(i)*)^2!!
    # Let's compute the EXACT 2-descent image of H2_Q2Q3(Q) in Q(i)*/(Q(i)*)^2 AND test ALL 4-root covers
    # of H_2 that drop two roots from {i, -i, i*(u-v)/(u+v), -i*(u-v)/(u+v)} (i.e. KEEP 1-x^2 = (1-x)(1+x) AND 2 roots of Q2*Q3)!!
    # WAIT A SECOND!!
    # Dropping (r_a, r_b) from {i, -i, i*c, -i*c} (where c = (u-v)/(u+v)) leaves:
    #   - If we drop {i, i*c}: curve is Y^2 = gam * (1 - x^2) * (x + i) * ((u+v)*x + i*(u-v))!!
    #   - If we drop {i, -i*c}: curve is Y^2 = gam * (1 - x^2) * (x + i) * ((u+v)*x - i*(u-v))!!
    # Wait: those are LITERALLY the E_A and E_B curves over Q(i) — EXCEPT NOW PINNED BY RANK-1 E_0 (INSTEAD OF RANK-2 E_1, E_2),
    # SO ONLY **2** TWISTS (OR **1** CONJUGATE PAIR!) CAN OCCUR, INSTEAD OF 4 PAIRS!!
    # LET'S CHECK WHICH EXACT TWISTS OCCUR FOR (14, 1) FROM RANK-1 E_0!!
    Qi = QuadUFD(-1)
    # On H_2, degenerate point w = 2*u = 28 -> w^2 = 784, A = 56:
    #   x_deg = (w^2 - A)/(w^2 + A) = (784 - 56)/(784 + 56) = 728/840 = 13/15 = (u-v)/(u+v)?? No:
    #   (4u^2 - 4uv)/(4u^2 + 4uv) = (u - v)/(u + v)!!
    #   WAIT A SECOND!! x_deg = (u - v)/(u + v) ALWAYS!!
    #   Check at w = 2*v: x_deg' = (4v^2 - 4uv)/(4v^2 + 4uv) = -(u - v)/(u + v) = -x_deg!!
    #   Check Q2(x_deg) = 1 + ((u-v)/(u+v))^2 = 2*S / (u+v)^2!
    #   Check Q3(x_deg) = (u+v)^2*((u-v)/(u+v))^2 + (u-v)^2 = 2*(u-v)^2!
    #   Check Q1(x_deg) = 1 - ((u-v)/(u+v))^2 = 4*u*v / (u+v)^2!
    #   NOW COMPUTE THE EXACT 2-DESCENT OF H2_Q2Q3: y^2 = S*(x^2 + 1)*((u+v)^2*x^2 + (u-v)^2)!
    #   Wait: scale X_var = (u+v)*x -> y^2 = S/(u+v)^2 * (X^2 + (u+v)^2)*(X^2 + (u-v)^2)!
    #   Equivalently: Y^2 = S * (X^2 + (u+v)^2) * (X^2 + (u-v)^2)  with X_deg = u - v = 13!
    #   CHECK ITS JACOBIAN:
    #     p = (u+v)^2 = 225, q = (u-v)^2 = 169; B = 2*S = 394, C = (u^2-v^2)^2 = 195^2!
    #     E_J: V^2 = U * (U^2 - 2*S*B*U + S^2*(B^2 - 4*C))
    #              = U * (U^2 - 4*S^2*U + 16*S^2*u^2*v^2)!!
    #     Factor U^2 - 4*S^2*U + 16*S^2*u^2*v^2? Disc = 16*S^4 - 64*S^2*u^2*v^2 = 16*S^2*(u^2-v^2)^2 = PERFECT SQUARE!!
    #     Roots: 2*S^2 +- 2*S*(u^2-v^2) = 4*S*u^2 and 4*S*v^2!!
    #     SO E_J(H2_Q2Q3): V^2 = U * (U - 4*S*u^2) * (U - 4*S*v^2)!!
    #     Scale U = 4 * X_J: X_J * (X_J - S*u^2) * (X_J - S*v^2)!!
    #     CHECK: THAT HAS FULL RATIONAL 2-TORSION AND IS 2-ISOGENOUS TO E_0: X*(X+S(u+v)^2)*(X+S(u-v)^2)!!
    p3_ub, sel2 = full_2selmer_P3_Q("E_J(H2_Q2Q3, 14, 1)", -S*u*u, -S*v*v)
    print(f"\n  E_J(H2_Q2Q3): Y^2 = X*(X - {S*u*u})*(X - {S*v*v}) -> Full 2-Selmer rank_ub = {p3_ub} (|Sel^2|={len(sel2)})")
    assert p3_ub == 1

    # Compute the EXACT 4-element coset space E_J(Q)/2E_J(Q) -> Wait: |E_J[2](Q)| = 4 and rank = 1 => |E_J(Q)/2E_J(Q)| = 8!
    # Check 2-saturation of P_deg (X = u - v = 13, Y = S*(u-v)... wait: at X = u-v:
    #   (X^2 + (u+v)^2)*(X^2 + (u-v)^2) = (2*S)*(2*(u-v)^2) = 4*S*(u-v)^2 => Y_deg = 2*S*(u-v)!
    # Check the EXACT Q(i) classes of (X - i*(u+v)) and (X - i*(u-v)) at P_deg AND at all 2-torsion points of H2_Q2Q3!
    # Wait: the 4 rational points on H2_Q2Q3: Y^2 = S*(X^2+(u+v)^2)*(X^2+(u-v)^2) from X=0, X=inf, X=u-v, X=-(u-v)?
    # Wait: at X = 0: RHS = S*(u^2-v^2)^2 -> NOT rational (since S = 197 is not a square!).
    # At X = inf: leading coeff S = 197 -> NOT rational!
    # So H2_Q2Q3 has NO rational point at 0 or inf — its rational basepoint is P_deg = (u-v, 2*S*(u-v))!
    # And the 4 2-torsion translates of P_deg on H2_Q2Q3 are:
    #   (X, Y) -> (X, Y), (-X, Y), ((u^2-v^2)/X, ...), (-(u^2-v^2)/X, ...)!!
    # CHECK X2 = (u^2-v^2)/(u-v) = u + v = 15!!
    #   At X = u + v: (X^2+(u+v)^2)*(X^2+(u-v)^2) = (2*(u+v)^2)*(2*S) = 4*S*(u+v)^2 -> Y = 2*S*(u+v)!!
    # CHECK ALL 4 POINTS X in {+(u-v), -(u-v), +(u+v), -(u+v)} = {13, -13, 15, -15}!!
    # Wait: we need ALL 8 cosets of H2_Q2Q3(Q) / 2*E_J(Q)!!
    # Wait: the 4 points {+13, -13, +15, -15} give only 4 points — where are the OTHER 4 cosets?!
    # Check: (X, Y) -> (X, -Y)!! Does reversing Y change the 2-descent class (X - i*(u+v))? NO, X is the same!
    # Wait: a point P and -P have the SAME image in E/2E!
    # Let's map ALL 4 points (+-13, +-Y) and (+-15, +-Y) to E_J(Q) (with basepoint O = (13, +2*S*13))
    # and check WHICH of the 8 elements of Sel^2(E_J) they hit!!
    # Standard Jacobian map from Y^2 = S*(X^2+p)*(X^2+q) to E_J:
    #   Let z = (X - X0)/(X + X0)? Better: use the fact that for ANY (X, Y) on H2_Q2Q3,
    #   (X - i*(u+v)) * (X - i*(u-v)) mod Q(i)*^2 has norm = (X^2+(u+v)^2)*(X^2+(u-v)^2) = S^{-1}*Y^2 ~ S = 197 mod Q*^2!
    #   Wait: let's compute the exact pairs ( [X - i*(u+v)], [X - i*(u-v)] ) in Q(i)*/Q(i)*^2 for X in {13, -13, 15, -15},
    #   AND find a small non-degenerate point on H2_Q2Q3 if one exists (since rank = 1, P_deg + 2-torsion ALREADY generates
    #   a finite-index subgroup; we just check if 2*Q = (P_1 - P_0) has a rational solution!)!
    print("  Testing 4 degenerate points X in {13, -13, 15, -15} on H2_Q2Q3:")
    for Xv in [u - v, -(u - v), u + v, -(u + v)]:
        c_plus  = Qi.sqfree((Xv, -(u + v)))  # X - i*(u+v)
        c_minus = Qi.sqfree((Xv, -(u - v)))  # X - i*(u-v)
        prod_pp = Qi.sqfree(Qi.mul(c_plus, c_minus))
        prod_pm = Qi.sqfree(Qi.mul(c_plus, Qi.conj(c_minus)))
        print(f"    X={Xv:+3d}: [X-i(u+v)]={str(c_plus):12s} [X-i(u-v)]={str(c_minus):12s} | prod++={str(prod_pp):12s} prod+-={str(prod_pm):12s}")

    # NOW CHECK PART B: X_{E1, E2} OVER REAL QUADRATIC UFD K = Q(sqrt(197)) [h(197) = 1]!!
    print("\n" + "=" * 84)
    print("PART B: X_{E1, E2} OVER Q(sqrt(197)) [UFD!] — ALL 15 4-ROOT COVERS AT P_deg (T = S = 197)")
    print("=" * 84, flush=True)
    # Recall X_{E1, E2}: Y^2 = (T - (u^2-v^2))*(T + (u^2-v^2))*(T - (u+v)*sqrt(S))*(T + (u+v)*sqrt(S))*(T - (u-v)*sqrt(S))*(T + (u-v)*sqrt(S))
    # WAIT A SECOND!
    # The 3 pairwise quartics of X_{E1, E2} are:
    #   Q1 = T^2 - (u^2-v^2)^2   [roots p1, m1 in Q]
    #   Q2 = T^2 - (u+v)^2*S     [roots ps, ms in K = Q(sqrt(S))]
    #   Q3 = T^2 - (u-v)^2*S     [roots p2, m2 in K = Q(sqrt(S))]
    #   - Q1*Q2 ~ E_{C1} ~ E_5 (rank 2 on (14, 1))
    #   - Q1*Q3 ~ E_{C2} ~ E_4 (rank 2 on (14, 1))
    #   - Q2*Q3 ~ E_{C3} ~ E_0 (EXACT RANK 1 ON (14, 1)!!)
    # CHECK WHICH 4-ROOT COVERS OF X_{E1, E2} ARE PINNED **ONLY** BY E_{C3} ~ E_0 (DROPPING ONE FROM Q2 AND ONE FROM Q3)!!
    # Those are the 4 covers dropping (ps, p2), (ps, m2), (ms, p2), (ms, m2) — i.e., KEEPING {p1, m1} AND ONE FROM Q2 AND ONE FROM Q3!
    # WAIT A SECOND!!
    # Earlier in certify_real_quad_ufd_band200.py we ONLY tested:
    #   F_e1/F_e2/F_f1/F_f2 (dropping one from Q1 and one from Q2 -> pinned by E_C1 = E_5)
    #   F_g1/F_g2/F_h1/F_h2 (dropping one from Q1 and one from Q3 -> pinned by E_C2 = E_4)
    # WE NEVER TESTED THE 4 FAMILIES DROPPING ONE FROM Q2 AND ONE FROM Q3 -> PINNED **ONLY** BY E_C3 = E_0 (RANK 1!!)!!
    # LET'S TEST THOSE 4 FAMILIES OVER K = Q(sqrt(197)) RIGHT NOW!!
    K197 = QuadUFD(197)
    print(f"  K = Q(sqrt(197)): theta=(1+sqrt(197))/2, fund_unit eps = {K197.fund_unit}, N(eps) = {K197.norm(K197.fund_unit)}")
    sqS = K197.from_ab_sqrtD(0, 1)  # sqrt(197) = (-1, 2)
    rt = {
        "p1": (u*u - v*v, 0),
        "m1": (-(u*u - v*v), 0),
        "ps": K197.mul((u + v, 0), sqS),
        "ms": K197.mul((-(u + v), 0), sqS),
        "p2": K197.mul((u - v, 0), sqS),
        "m2": K197.mul((-(u - v), 0), sqS),
    }
    # At T_deg = S = 197 (and T_deg' = -S = -197):
    # Recall on X_{E1, E2}:
    #   Q1(T) = T^2 - (u^2-v^2)^2  -> at T=S: S^2 - (u^2-v^2)^2 = 4*u^2*v^2 = sq!
    #   Q2(T) = (u+v)^2*S - T^2    -> at T=S: S*(2*u*v) = 2*u*v*S * sq!  (wait: T^2 - (u+v)^2*S = -2*u*v*S * sq!)
    #   Q3(T) = T^2 - (u-v)^2*S    -> at T=S: S*(2*u*v) = 2*u*v*S * sq!
    #   Product Q1*Q2*Q3 = (T^2 - (u^2-v^2)^2)*((u+v)^2*S - T^2)*(T^2 - (u-v)^2*S) = PERFECT SQUARE IN Q!
    #   So -(T-p1)(T-m1)(T-ps)(T-ms)(T-p2)(T-m2) = SQUARE IN Q!
    #   Therefore for ANY 4-root subset {c1,c2,c3,c4} dropping {d1,d2}:
    #     (T-c1)(T-c2)(T-c3)(T-c4) = - (T-d1)(T-d2) * SQUARE!!
    #   Test ALL 4 covers dropping (d1 in {ps, ms}, d2 in {p2, m2}) at T = +S AND T = -S!!
    for d1n, d2n, c4n in [
        ("ps", "p2", ("p1", "m1", "ms", "m2")),
        ("ps", "m2", ("p1", "m1", "ms", "p2")),
        ("ms", "p2", ("p1", "m1", "ps", "m2")),
        ("ms", "m2", ("p1", "m1", "ps", "p2")),
    ]:
        c1, c2, c3, c4 = [rt[n] for n in c4n]
        d1, d2 = rt[d1n], rt[d2n]
        R1_0 = K197.mul(K197.sub(c4, c3), K197.sub(c2, c1))
        R2_0 = K197.mul(K197.sub(c4, c2), K197.sub(c3, c1))
        for t_tag, Tv in [("+S", (S, 0)), ("-S", (-S, 0))]:
            gam = K197.sqfree(K197.neg(K197.mul(K197.sub(Tv, d1), K197.sub(Tv, d2))))
            R1 = K197.mul(gam, R1_0)
            R2 = K197.mul(gam, R2_0)
            # 3-center rank_ub over K197:
            ubs = []
            for s1, s2 in [(R1, R2), (K197.neg(R1), K197.sub(R2, R1)), (K197.neg(R2), K197.sub(R1, R2))]:
                ub, n1, n2 = K197.two_isogeny_rank_ub(K197.add(s1, s2), K197.mul(s1, s2))
                ubs.append((ub, n1, n2))
            mu = min(x[0] for x in ubs)
            mark = "  *** K-CHABAUTY READY (<= 1)!! ***" if mu <= 1 else ""
            print(f"  drop({d1n},{d2n}) T={t_tag}: gam={str(gam):14s} | min_ub={mu} {ubs}{mark}", flush=True)


if __name__ == "__main__":
    test_14_1_E0_covers()
