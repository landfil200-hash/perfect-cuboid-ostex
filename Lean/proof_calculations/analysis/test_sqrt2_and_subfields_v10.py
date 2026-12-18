#!/usr/bin/env python3
"""
BREAKTHROUGH TEST: Universal UFD Q(sqrt(2)) cubic covers on X_{E1, E4} and X_{E1, E5}
(plus Q(sqrt(uv)) on X_{E0, E5} and Q(sqrt(26)) check) across ALL 4 open S <= 200 fibers:
  - (10, 1) [S=101]: rank-1 E_5 is a pairwise quartic of X_{E1, E4} -> pins Q(sqrt(2)) cover!
  - (11, 8) [S=185]: rank-1 E_4 is a pairwise quartic of X_{E1, E5} -> pins Q(sqrt(2)) cover!
  - (14, 1) [S=197]: rank-1 E_0 is a pairwise quartic of BOTH X_{E1, E4} & X_{E1, E5} -> pins Q(sqrt(2)) covers!
  - (13, 4) [S=185]: rank-1 E_2 is a pairwise quartic of BOTH X_{E1, E4} & X_{E1, E5} -> pins Q(sqrt(2)) covers!
                     AND on X_{E0, E5}, x^2 - 4A splits over UFD Q(sqrt(13)) [h(13)=1]!
"""
import math, sys
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD


def j_inv(a, b):
    return sp.Rational(256 * (a**2 - 3*b)**3, b**2 * (a**2 - 4*b))


def test_sqrt2_and_subfields():
    K2 = QuadUFD(2)  # O_K = Z[sqrt(2)], fund_unit = 1 + sqrt(2) = (1, 1), N(eps) = -1!
    print(f"K2 = Q(sqrt(2)): eps = {K2.fund_unit}, N(eps) = {K2.norm(K2.fund_unit)}")

    # First verify pairwise quartic identifications on X_{E1, E4} and X_{E1, E5} symbolically for (13, 4):
    u, v = 13, 4; S = 185; A = 4*u*v; B1 = 4*S*u*v
    std = {
        "E1": (0, B1*B1),
        "E2": (-16*u*u*v*v, B1*B1),
        "E0": (S*(u+v)**2 + S*(u-v)**2, (S*(u+v)*(u-v))**2),
        "E4": (-2*S**2*u*v - 2*S*u*v*(u+v)**2, 4*S**3*u**2*v**2*(u+v)**2),
        "E5": ( 2*S**2*u*v + 2*S*u*v*(u-v)**2, 4*S**3*u**2*v**2*(u-v)**2),
    }

    # Recall X_{E1, E4}: x = D / (w^2 - A):
    #   2*A*S * (x^2 - S) * (x^2 - 2*u*v) * (2*x^2 - (u+v)^2) = y^2
    #   Check exact squares on C_{u,v} (from derive_all_10_bielliptic_quotients.py):
    #     Q1 = x^2 - S         = 8*u*v*(u-v)^2 * w^2 / (w^2-A)^2         => 2*u*v * sq
    #     Q2 = x^2 - 2*u*v     = (u-v)^2 * G^2 / (S*(w^2-A)^2)           => S * sq
    #     Q3 = 2*x^2 - (u+v)^2 = (u-v)^2 * (w^2+A)^2 / (w^2-A)^2         => 1 * sq  (PERFECT SQUARE!!)
    #   WAIT A SECOND!! Q3 = 2*x^2 - (u+v)^2 IS A PERFECT SQUARE IN Q!!
    #   Check pairwise quartics of X_{E1, E4}:
    #     Q1*Q2: (x^2 - S)*(x^2 - 2uv) = 2*u*v*S * sq
    #     Q1*Q3: (x^2 - S)*(2x^2 - (u+v)^2) = 2*u*v * sq
    #     Q2*Q3: (x^2 - 2uv)*(2x^2 - (u+v)^2) = S * sq
    print("\n=== IDENTIFYING PAIRWISE QUARTICS OF X_{E1, E4} ===")
    for name, d_tw, p_q, q_q in [
        ("X14_Q1Q2 (x^2-S)(x^2-2uv)", 2*u*v*S, -S, -2*u*v),
        ("X14_Q1Q3 (x^2-S)(2x^2-(u+v)^2)", 4*u*v, -S, Fraction(-(u+v)**2, 2)),
        ("X14_Q2Q3 (x^2-2uv)(2x^2-(u+v)^2)", 2*S, -2*u*v, Fraction(-(u+v)**2, 2)),
    ]:
        Bc = p_q + q_q; Cc = p_q * q_q
        aj = -2*d_tw*Bc; bj = d_tw**2*(Bc**2 - 4*Cc)
        jj = j_inv(aj, bj); jjd = j_inv(-2*aj, aj*aj - 4*bj)
        print(f"  {name:35s}: j=={[k for k,(a,b) in std.items() if j_inv(a,b)==jj]} dual=={[k for k,(a,b) in std.items() if j_inv(a,b)==jjd]}")

    # Recall X_{E1, E5}: x = D / (w^2 + A):
    #   2*A*S * (S - x^2) * (x^2 + 2*u*v) * (2*x^2 - (u-v)^2) = y^2
    #   Check exact squares on C_{u,v}:
    #     Q1 = S - x^2         = 8*u*v*(u+v)^2 * w^2 / (w^2+A)^2         => 2*u*v * sq
    #     Q2 = x^2 + 2*u*v     = (u+v)^2 * G^2 / (S*(w^2+A)^2)           => S * sq
    #     Q3 = 2*x^2 - (u-v)^2 = (u+v)^2 * (w^2-A)^2 / (w^2+A)^2         => 1 * sq  (PERFECT SQUARE!!)
    print("\n=== IDENTIFYING PAIRWISE QUARTICS OF X_{E1, E5} ===")
    for name, d_tw, p_q, q_q in [
        ("X15_Q1Q2 (S-x^2)(x^2+2uv)", -2*u*v*S, -S, 2*u*v),
        ("X15_Q1Q3 (S-x^2)(2x^2-(u-v)^2)", -4*u*v, -S, Fraction(-(u-v)**2, 2)),
        ("X15_Q2Q3 (x^2+2uv)(2x^2-(u-v)^2)", 2*S, 2*u*v, Fraction(-(u-v)**2, 2)),
    ]:
        Bc = p_q + q_q; Cc = p_q * q_q
        aj = -2*d_tw*Bc; bj = d_tw**2*(Bc**2 - 4*Cc)
        jj = j_inv(aj, bj); jjd = j_inv(-2*aj, aj*aj - 4*bj)
        print(f"  {name:35s}: j=={[k for k,(a,b) in std.items() if j_inv(a,b)==jj]} dual=={[k for k,(a,b) in std.items() if j_inv(a,b)==jjd]}")

    # Also identify pairwise quartics of X_{E0, E5}: S*(x^2 - 4A)*(x^2 - 2A)*(S*x^2 - 2A(u+v)^2) [x = w + A/w]
    #   Q1 = x^2 - 4A = (w - A/w)^2 => 1 * sq
    #   Q2 = x^2 - 2A = (w^4 + A^2)/w^2 = G^2/(S*w^2) => S * sq
    #   Q3 = S*x^2 - 2A(u+v)^2 = D^2/w^2 => 1 * sq
    print("\n=== IDENTIFYING PAIRWISE QUARTICS OF X_{E0, E5} ===")
    for name, d_tw, p_q, q_q in [
        ("X05_Q1Q2 (x^2-4A)(x^2-2A)", S, -4*A, -2*A),
        ("X05_Q1Q3 (x^2-4A)(Sx^2-2A(u+v)^2)", S, -4*A, Fraction(-2*A*(u+v)**2, S)),
        ("X05_Q2Q3 (x^2-2A)(Sx^2-2A(u+v)^2)", 1, -2*A, Fraction(-2*A*(u+v)**2, S)),
    ]:
        Bc = p_q + q_q; Cc = p_q * q_q
        aj = -2*d_tw*Bc; bj = d_tw**2*(Bc**2 - 4*Cc)
        jj = j_inv(aj, bj); jjd = j_inv(-2*aj, aj*aj - 4*bj)
        print(f"  {name:35s}: j=={[k for k,(a,b) in std.items() if j_inv(a,b)==jj]} dual=={[k for k,(a,b) in std.items() if j_inv(a,b)==jjd]}")

    # NOW TEST THE Q(sqrt(2)) CUBIC COVERS ON ALL 4 OPEN FRONTIER FIBERS!!
    # On X_{E1, E4}: let t = 2*x (so 2*x^2 - (u+v)^2 = (t^2 - 2*(u+v)^2)/2 = (t - (u+v)*sqrt(2))*(t + (u+v)*sqrt(2))/2)
    #   Then:
    #     Q1 = (t^2 - 4*S) / 4       ~ 2*u*v * sq
    #     Q2 = (t^2 - 8*u*v) / 4     ~ S * sq
    #     Q3 = (t^2 - 2*(u+v)^2) / 2 ~ 1 * sq  => (t - r_q3)*(t + r_q3) ~ 2 * sq  where r_q3 = (u+v)*sqrt(2)!!
    #   So [t - r_q3] = al in K2*/(K2*)^2 has NORM N_{K2/Q}(al) == 2 mod (Q*)^2!!
    #   And the two cubic covers over K2 = Q(sqrt(2)) are:
    #     C_14_a: y^2 = al * (2*u*v) * (t - r_q3) * (t^2 - 4*S)     [uses Q1 & Q3! Pinned by X14_Q2Q3!]
    #     C_14_b: y^2 = al * S       * (t - r_q3) * (t^2 - 8*u*v)   [uses Q2 & Q3! Pinned by X14_Q1Q3!]
    #   Shift X = al*d*(t - r_q3) to Weierstrass:
    #     For y^2 = al*d*(t - r)*(t^2 - M):
    #       X = al*d*(t - r) => t = r + X/(al*d) => t^2 - M = (X/(al*d))^2 + 2*r*(X/(al*d)) + (r^2 - M)
    #       Y^2 = X * (X^2 + 2*al*d*r*X + (al*d)^2*(r^2 - M))!!
    #   At degenerate point w = 2*u: D = 4*u*(u^2-v^2), w^2 - A = 4*u*(u - v) => x_deg = (u^2-v^2)/(u-v) = u + v!
    #   Wait: t_deg = 2*x_deg = 2*(u + v)!
    #   Check at w = 2*v: D = 4*v*(u^2-v^2), w^2 - A = 4*v*(v - u) => x_deg = -(u + v) => t_deg = -2*(u + v)!
    #   CHECK Q3(t_deg = 2(u+v)) = (4(u+v)^2 - 2(u+v)^2)/2 = (u+v)^2 = SQUARE!!
    #   And t_deg - (u+v)*sqrt(2) = (u+v)*(2 - sqrt(2)) => sqfree_{K2}(al) = (u+v)*(2 - sqrt(2))!
    #   CHECK NORM: N(2 - sqrt(2)) = 4 - 2 = 2!!
    #
    # On X_{E1, E5}: let t = 2*x, r_q3 = (u-v)*sqrt(2):
    #     Q1 = (4*S - t^2) / 4       ~ 2*u*v * sq
    #     Q2 = (t^2 + 8*u*v) / 4     ~ S * sq
    #     Q3 = (t^2 - 2*(u-v)^2) / 2 ~ 1 * sq
    #     At w = 2*u: w^2 + A = 4*u*(u+v), D = 4*u*(u^2-v^2) => x_deg = u - v => t_deg = 2*(u - v)!
    #     C_15_a: y^2 = al * (2*u*v) * (t - r_q3) * (4*S - t^2)     [note leading coeff -1! Shift X = -al*(2uv)*(t - r_q3)!]
    #     C_15_b: y^2 = al * S       * (t - r_q3) * (t^2 + 8*u*v)
    print("\n=== TESTING UNIVERSAL Q(sqrt(2)) CUBIC COVERS ON ALL 4 OPEN FRONTIER FIBERS ===")
    for u, v, rk1_name in [(10, 1, "E5"), (11, 8, "E4"), (14, 1, "E0"), (13, 4, "E2")]:
        S = u*u + v*v; A = 4*u*v
        print(f"\n--- ({u}, {v}) [S={S}, rank-1={rk1_name}] over K = Q(sqrt(2)) ---")
        # X_{E1, E4}: r = (u+v)*sqrt(2), t_deg = +-2*(u+v)
        r14 = (0, u + v)
        for t_sgn, t_lbl in [(+1, "+t_deg"), (-1, "-t_deg")]:
            t_deg = (t_sgn * 2 * (u + v), 0)
            al = K2.sqfree(K2.sub(t_deg, r14))
            # C_14_a: d = 2*u*v, M = 4*S
            d_a = (2 * u * v, 0)
            ald = K2.mul(al, d_a)
            a_c = K2.mul((2, 0), K2.mul(ald, r14))
            b_c = K2.mul(K2.mul(ald, ald), K2.sub(K2.mul(r14, r14), (4 * S, 0)))
            ub14a, s1, s2 = K2.two_isogeny_rank_ub(a_c, b_c)
            # C_14_b: d = S, M = 8*u*v
            d_b = (S, 0)
            ald = K2.mul(al, d_b)
            a_c = K2.mul((2, 0), K2.mul(ald, r14))
            b_c = K2.mul(K2.mul(ald, ald), K2.sub(K2.mul(r14, r14), (8 * u * v, 0)))
            ub14b, s1b, s2b = K2.two_isogeny_rank_ub(a_c, b_c)
            f1 = "  *** K2-CHABAUTY (<=1)!! ***" if ub14a <= 1 else ""
            f2 = "  *** K2-CHABAUTY (<=1)!! ***" if ub14b <= 1 else ""
            print(f"  X14 {t_lbl} al={str(al):12s}: C14a(Q1Q3) ub={ub14a}({s1},{s2}){f1} | C14b(Q2Q3) ub={ub14b}({s1b},{s2b}){f2}", flush=True)

        # X_{E1, E5}: r = (u-v)*sqrt(2), t_deg = +-2*(u-v)
        r15 = (0, u - v)
        for t_sgn, t_lbl in [(+1, "+t_deg"), (-1, "-t_deg")]:
            t_deg = (t_sgn * 2 * (u - v), 0)
            al = K2.sqfree(K2.sub(t_deg, r15))
            # C_15_a: y^2 = -al*(2uv)*(t-r)*(t^2 - 4*S) -> d = -2*u*v, M = 4*S
            d_a = (-2 * u * v, 0)
            ald = K2.mul(al, d_a)
            a_c = K2.mul((2, 0), K2.mul(ald, r15))
            b_c = K2.mul(K2.mul(ald, ald), K2.sub(K2.mul(r15, r15), (4 * S, 0)))
            ub15a, s1, s2 = K2.two_isogeny_rank_ub(a_c, b_c)
            # C_15_b: d = S, M = -8*u*v
            d_b = (S, 0)
            ald = K2.mul(al, d_b)
            a_c = K2.mul((2, 0), K2.mul(ald, r15))
            b_c = K2.mul(K2.mul(ald, ald), K2.sub(K2.mul(r15, r15), (-8 * u * v, 0)))
            ub15b, s1b, s2b = K2.two_isogeny_rank_ub(a_c, b_c)
            f1 = "  *** K2-CHABAUTY (<=1)!! ***" if ub15a <= 1 else ""
            f2 = "  *** K2-CHABAUTY (<=1)!! ***" if ub15b <= 1 else ""
            print(f"  X15 {t_lbl} al={str(al):12s}: C15a(Q1Q3) ub={ub15a}({s1},{s2}){f1} | C15b(Q2Q3) ub={ub15b}({s1b},{s2b}){f2}", flush=True)

    # ALSO TEST X_{E0, E5} OVER UFD K13 = Q(sqrt(13)) ON (13, 4)!!
    print("\n=== TESTING X_{E0, E5} OVER UFD K13 = Q(sqrt(13)) ON (13, 4) [S=185] ===")
    K13 = QuadUFD(13)
    u, v, S = 13, 4, 185; A = 208
    # x^2 - 4A = x^2 - 832 = (x - 8*sqrt(13))*(x + 8*sqrt(13)) = Q1 = (w - A/w)^2 ~ 1*sq!
    # x_deg = w + A/w at w = 2*u = 26 -> 26 + 208/26 = 26 + 8 = 34 = 2*(u+v)!
    # At w = 2*v = 8 -> 8 + 208/8 = 34! (and at w=-2u: -34!)
    r05 = K13.from_ab_sqrtD(0, 8)
    for x_sgn, x_lbl in [(+1, "+x_deg"), (-1, "-x_deg")]:
        x_deg = (x_sgn * 34, 0)
        al = K13.sqfree(K13.sub(x_deg, r05))
        # C05a: y^2 = al * S * (x - r05) * (x^2 - 2A)  [Q1 & Q2]
        ald = K13.mul(al, (S, 0))
        a_c = K13.mul((2, 0), K13.mul(ald, r05))
        b_c = K13.mul(K13.mul(ald, ald), K13.sub(K13.mul(r05, r05), (2 * A, 0)))
        ub_a, s1a, s2a = K13.two_isogeny_rank_ub(a_c, b_c)
        # C05b: y^2 = al * S * (x - r05) * (S*x^2 - 2A(u+v)^2) => multiply by S: (S*y)^2 = al*S^2*(x-r05)*(S^2 x^2 - 2AS(u+v)^2)
        # Better: X_v = S*x -> y^2 = al*(X_v - S*r05)*(X_v^2 - 2*A*S*(u+v)^2) [Wait: Q3 = S*x^2 - 2A(u+v)^2 = 1*sq =>
        #   y^2 = al * (x - r05) * (S*x^2 - 2A(u+v)^2) = (al/S) * (S*x - S*r05) * ((S*x)^2 - 2*A*S*(u+v)^2) ~ al*S*(X_v - S*r05)*(X_v^2 - 2AS(u+v)^2)!]
        Sr = K13.mul((S, 0), r05)
        ald_b = K13.mul(al, (S, 0))
        a_cb = K13.mul((2, 0), K13.mul(ald_b, Sr))
        b_cb = K13.mul(K13.mul(ald_b, ald_b), K13.sub(K13.mul(Sr, Sr), (2 * A * S * (u + v)**2, 0)))
        ub_b, s1b, s2b = K13.two_isogeny_rank_ub(a_cb, b_cb)
        f1 = "  *** K13-CHABAUTY (<=1)!! ***" if ub_a <= 1 else ""
        f2 = "  *** K13-CHABAUTY (<=1)!! ***" if ub_b <= 1 else ""
        print(f"  X05 {x_lbl} al={str(al):12s}: C05a(Q1Q2) ub={ub_a}({s1a},{s2a}){f1} | C05b(Q1Q3) ub={ub_b}({s1b},{s2b}){f2}", flush=True)


if __name__ == "__main__":
    test_sqrt2_and_subfields()
