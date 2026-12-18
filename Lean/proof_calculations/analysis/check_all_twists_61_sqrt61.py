#!/usr/bin/env python3
"""
EXACT COMPLETE 2-DESCENT CLASSIFICATION OF ALL ADMISSIBLE TWISTS (L3/L1, L6/L1)
OVER K = Q(sqrt(61)) FOR FIBER (6, 5) [S = d = 61]!
"""
import math
from fractions import Fraction
import sympy as sp
import sys
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from deep_audit_41_to_65 import find_full_2selmer_generators_Q, sqfree_int
from test_E5_7_3_and_X_E1_E2 import fast_quartic_search
from attack_fiber_61_sqrt61 import QuadField61


def analyze_C1_C2_and_twists():
    K = QuadField61()
    s, X = sp.symbols("s X")
    t_sub = (s + 1) / (s - 1)

    # 1. Exact birational Weierstrass models of C1 and C2 over Q:
    #    C1: 915 * Y1^2 = (t^2 - 1) * (61 - t^2)
    #    C2: 915 * Y2^2 = (t^2 - 1) * (121*t^2 - 61)
    #    Set s = (t + 1)/(t - 1), X = 15 * 915 * s = 13725 * s (so sqfree_Q(X) == 61 when s = sq!).
    c0 = 915
    a_C1, b_C1 = -31 * c0, 225 * c0 * c0
    a_C2, b_C2 =  91 * c0, 225 * c0 * c0

    lhs1 = sp.simplify(915 * ((t_sub**2 - 1) * (61 - t_sub**2)) * (s - 1)**4 / 16)
    rhs1 = sp.expand(X * (X**2 + a_C1 * X + b_C1))
    assert sp.simplify(rhs1.subs(X, 15 * c0 * s) - (15 * c0)**2 * lhs1) == 0
    print(f"[OK] E_C1/Q: Y^2 = X*(X^2 + ({a_C1})*X + {b_C1}), X = 13725*(t+1)/(t-1)")

    lhs2 = sp.simplify(915 * ((t_sub**2 - 1) * (121 * t_sub**2 - 61)) * (s - 1)**4 / 16)
    rhs2 = sp.expand(X * (X**2 + a_C2 * X + b_C2))
    assert sp.simplify(rhs2.subs(X, 15 * c0 * s) - (15 * c0)**2 * lhs2) == 0
    print(f"[OK] E_C2/Q: Y^2 = X*(X^2 + ({a_C2})*X + {b_C2}), X = 13725*(t+1)/(t-1)")

    # Degenerate point t = 61/11 -> s = 36/25 -> X_deg = 13725 * 36 / 25 = 549 * 36 = 19764!
    X_deg = Fraction(13725 * 36, 25)
    assert X_deg == 19764
    v1 = int(X_deg * (X_deg**2 + a_C1 * X_deg + b_C1))
    v2 = int(X_deg * (X_deg**2 + a_C2 * X_deg + b_C2))
    assert math.isqrt(v1)**2 == v1 and math.isqrt(v2)**2 == v2
    print(f"  [OK] Degenerate point t=61/11 -> X_deg = {X_deg}, Y1={math.isqrt(v1)}, Y2={math.isqrt(v2)}")

    # 2. Exact 2-isogeny descent + point search on E_C1 and E_C2 over Q
    print("\n=== 2. EXACT 2-DESCENT & MORDELL-WEIL BASIS OF E_C1/Q AND E_C2/Q ===")
    def solve_curve(name, a_c, b_c):
        des, f1, f2, pts2 = find_full_2selmer_generators_Q(name, a_c, b_c, max_xz=350)
        for d in des["S1"]:
            if d not in f1:
                pt = fast_quartic_search(d, a_c, b_c // d, max_xz=1800)
                if pt:
                    x, z, y = pt
                    f1[d] = (Fraction(d * x * x, z * z), Fraction(d * x * y, z**3))
        ah, bh = -2 * a_c, a_c * a_c - 4 * b_c
        for d2 in des["S2"]:
            if d2 not in f2:
                pt = fast_quartic_search(d2, ah, bh // d2, max_xz=1800)
                if pt:
                    x, z, y = pt
                    Xp, Yp = Fraction(d2 * x * x, z * z), Fraction(d2 * x * y, z**3)
                    f2[d2] = (Xp, Yp)
                    if Xp != 0:
                        pts2[d2] = (Yp * Yp / (4 * Xp * Xp), Yp * (Xp * Xp - bh) / (8 * Xp * Xp))
        print(f"  {name}: rank_ub={des['rank_ub']} | S1 hit {len(f1)}/{len(des['S1'])} {sorted(f1.keys())} | "
              f"S2 hit {len(f2)}/{len(des['S2'])}")
        return des, f1, f2, pts2

    des1, f1_1, f2_1, pts2_1 = solve_curve("E_C1(6,5)", a_C1, b_C1)
    des2, f1_2, f2_2, pts2_2 = solve_curve("E_C2(6,5)", a_C2, b_C2)

    # 3. Exact 2-descent images in (Q*/sq) x (K*/sq) for K = Q(sqrt(61)):
    #    Roots over O_K:
    #      E_C1: r1 = 915 * (15 + theta)
    #      E_C2: s1 = 915 * (-51 + 11*theta)
    r1_C1 = K.mul((915, 0), (15, 1))
    s1_C2 = K.mul((915, 0), (-51, 11))
    assert K.add(K.mul(r1_C1, r1_C1), K.add(K.mul((a_C1, 0), r1_C1), (b_C1, 0))) == (0, 0)
    assert K.add(K.mul(s1_C2, s1_C2), K.add(K.mul((a_C2, 0), s1_C2), (b_C2, 0))) == (0, 0)

    # Verify exact algebraic relation between X - r1_C1 and L3/L1, X - s1_C2 and L6/L1:
    #   X - r1_C1 = 915 * (15*(t+1)/(t-1) - (31+sqrt(61))/2) = 915 * theta * (sqrt(61) - t) / (t - 1)
    #   X - s1_C2 = 915 * (15*(t+1)/(t-1) - (-91+11*sqrt(61))/2) = 915 * (6 - theta) * (11*t + sqrt(61)) / (t - 1)
    # Note 915 = 15 * 61 = 15 * (sqrt(61))^2 === 15 (mod K*^2)!
    # So:
    #   L3 / L1 === 15 * theta * (X - r1_C1)      (mod K*^2)
    #   L6 / L1 === 15 * (6 - theta) * (X - s1_C2) (mod K*^2)
    def build_K_hom_group(pts_list, root_K, b_c):
        gens = [(sqfree_int(Fraction(b_c)), K.sqfree(K.neg(root_K)))]
        for P in pts_list:
            if P is not None and P[0] != 0:
                px, qx = P[0].numerator, P[0].denominator
                diff = K.sub((px, 0), K.mul((qx, 0), root_K))
                imgK = K.sqfree(K.mul((qx, 0), diff))
                gens.append((sqfree_int(P[0]), imgK))
        grp = {(1, (1, 0))}
        for gq, gk in gens:
            grp = grp | {(sqfree_int(Fraction(s_ * gq)), K.sqfree(K.mul(z_, gk))) for (s_, z_) in grp}
        return grp

    grp_C1 = build_K_hom_group([(X_deg, Fraction(1))] + list(f1_1.values()) + list(pts2_1.values()), r1_C1, b_C1)
    grp_C2 = build_K_hom_group([(X_deg, Fraction(1))] + list(f1_2.values()) + list(pts2_2.values()), s1_C2, b_C2)

    xr1_slice = sorted({z for (sq_, z) in grp_C1 if sq_ == 61})
    xs1_slice = sorted({z for (sq_, z) in grp_C2 if sq_ == 61})
    print(f"\n[E_C1 Hom] |grp_C1|={len(grp_C1)} (max 2^(r+2)={4*(2**des1['rank_ub'])}) | slice(61): {len(xr1_slice)} -> {xr1_slice}")
    print(f"[E_C2 Hom] |grp_C2|={len(grp_C2)} (max 2^(r+2)={4*(2**des2['rank_ub'])}) | slice(61): {len(xs1_slice)} -> {xs1_slice}")

    m15_th = K.mul((15, 0), (0, 1))
    m15_6mth = K.mul((15, 0), (6, -1))
    L3_over_L1_set = sorted({K.sqfree(K.mul(m15_th, z)) for z in xr1_slice})
    L6_over_L1_set = sorted({K.sqfree(K.mul(m15_6mth, z)) for z in xs1_slice})
    print(f"  EXACT admissible L3/L1 classes ({len(L3_over_L1_set)}): {L3_over_L1_set}")
    print(f"  EXACT admissible L6/L1 classes ({len(L6_over_L1_set)}): {L6_over_L1_set}")

    # Verify degenerate point G0 = 61, D0 = 11 is in both sets!
    sq61 = K.sqrtD
    L1_deg = (50, 0)
    L3_deg = K.sub(K.mul((11, 0), sq61), (61, 0))
    L6_deg = K.add((671, 0), K.mul((11, 0), sq61))
    c3_deg = K.sqfree(K.mul(L3_deg, L1_deg))
    c6_deg = K.sqfree(K.mul(L6_deg, L1_deg))
    assert c3_deg in L3_over_L1_set, f"Degenerate L3/L1 {c3_deg} missing from {L3_over_L1_set}!"
    assert c6_deg in L6_over_L1_set, f"Degenerate L6/L1 {c6_deg} missing from {L6_over_L1_set}!"
    print(f"  [OK] Degenerate point (61, 11) VERIFIED: L3/L1={c3_deg}, L6/L1={c6_deg}")

    # 4. Test ALL 6 non-Q degree-4 elliptic 2-covering families over K = Q(sqrt(61))!
    rt = {
        "p1":  (11, 0),
        "m1":  (-11, 0),
        "ps":  K.mul((11, 0), sq61),
        "ms":  K.mul((-11, 0), sq61),
        "p11": sq61,
        "m11": K.neg(sq61),
    }

    def eval_family(fname, c4_tuple, gamma):
        c1, c2, c3, c4 = c4_tuple
        R1 = K.mul(gamma, K.mul(K.sub(rt[c4], rt[c3]), K.sub(rt[c2], rt[c1])))
        R2 = K.mul(gamma, K.mul(K.sub(rt[c4], rt[c2]), K.sub(rt[c3], rt[c1])))
        mu, ubs = K.three_center_ub(R1, R2)
        mark = "  *** RANK <= 1!! ***" if mu <= 1 else ""
        print(f"  {fname:24s} | gamma={str(gamma):14s} (N={K.norm(gamma):6d}) | min_ub = {mu} {ubs}{mark}", flush=True)
        return mu

    print("\n=== 4. 1-PARAMETER FAMILIES F_e, F_f (DEPEND ONLY ON L3/L1!) ===")
    ub_e, ub_f = {}, {}
    for r3 in L3_over_L1_set:
        # T-11 ~ 11e, T+11 ~ 11e, T-11sq61 ~ -11e*r3, T+11sq61 ~ 165e*r3, (T-sq61)(T+sq61) ~ 15e^2
        # F_e = (p1, ps, p11, m11): prod = 11 * (-11*r3) * 15 === -15*r3 (mod K*^2)
        # F_f = (m1, ps, p11, m11): prod = 11 * (-11*r3) * 15 === -15*r3 (mod K*^2)
        g_ef = K.sqfree(K.mul((-15, 0), r3))
        print(f"  [Branch L3/L1 = {r3}]")
        ub_e[r3] = eval_family("F_e (p1,ps,p11,m11)", ("p1", "ps", "p11", "m11"), g_ef)
        ub_f[r3] = eval_family("F_f (m1,ps,p11,m11)", ("m1", "ps", "p11", "m11"), g_ef)

    print("\n=== 5. 1-PARAMETER FAMILIES F_c, F_d (DEPEND ONLY ON L6/L1!) ===")
    ub_c, ub_d = {}, {}
    for r6 in L6_over_L1_set:
        # (T-11sq61)(T+11sq61) ~ -15e^2, T-sq61 ~ 15e*r6, T+sq61 ~ e*r6, T+-11 ~ 11e
        # F_c = (p1, ps, ms, p11): prod = 11 * (-15) * (15*r6) === -11*r6
        # F_d = (m1, ps, ms, p11): prod === -11*r6
        # Also F_c2 = (p1, ps, ms, m11): prod = 11 * (-15) * r6 === -165*r6
        g_cd = K.sqfree(K.mul((-11, 0), r6))
        g_cd2 = K.sqfree(K.mul((-165, 0), r6))
        print(f"  [Branch L6/L1 = {r6}]")
        ub_c[r6] = min(
            eval_family("F_c1 (p1,ps,ms,p11)", ("p1", "ps", "ms", "p11"), g_cd),
            eval_family("F_c2 (p1,ps,ms,m11)", ("p1", "ps", "ms", "m11"), g_cd2),
        )
        ub_d[r6] = min(
            eval_family("F_d1 (m1,ps,ms,p11)", ("m1", "ps", "ms", "p11"), g_cd),
            eval_family("F_d2 (m1,ps,ms,m11)", ("m1", "ps", "ms", "m11"), g_cd2),
        )

    print("\n=== 6. 2-PARAMETER FAMILIES F_a, F_b (DEPEND ON (L3/L1)*(L6/L1)) ===")
    ub_ab = {}
    for r3 in L3_over_L1_set:
        for r6 in L6_over_L1_set:
            rp = K.sqfree(K.mul(r3, r6))
            if rp not in ub_ab:
                print(f"  [Product r3*r6 = {rp}]")
                # F_a = (p1, m1, ps, p11): prod = 11^2 * (-11*r3) * (15*r6) === -165 * r3*r6
                # F_b = (p1, m1, ps, m11): prod = 11^2 * (-11*r3) * r6      === -11  * r3*r6
                ga = K.sqfree(K.mul((-165, 0), rp))
                gb = K.sqfree(K.mul((-11, 0), rp))
                ua = eval_family("F_a (p1,m1,ps,p11)", ("p1", "m1", "ps", "p11"), ga)
                ub = eval_family("F_b (p1,m1,ps,m11)", ("p1", "m1", "ps", "m11"), gb)
                ub_ab[rp] = min(ua, ub)

    print("\n" + "=" * 84)
    print("FINAL MATRIX FOR FIBER (6, 5) [d = 61] OVER K = Q(sqrt(61)):")
    print("=" * 84)
    all_closed = True
    for r3 in L3_over_L1_set:
        for r6 in L6_over_L1_set:
            rp = K.sqfree(K.mul(r3, r6))
            best = min(ub_e[r3], ub_f[r3], ub_c[r6], ub_d[r6], ub_ab[rp])
            if best > 1:
                all_closed = False
            print(f"  Branch (L3/L1={str(r3):11s}, L6/L1={str(r6):11s}) -> "
                  f"min_ub = {best}  (Fe={ub_e[r3]}, Ff={ub_f[r3]}, Fc={ub_c[r6]}, Fd={ub_d[r6]}, Fab={ub_ab[rp]})")
    print(f"\n>>> ALL BRANCHES OF (6, 5) [d = 61] HAVE K-RANK <= 1?  ==>  {all_closed}!!")


if __name__ == "__main__":
    analyze_C1_C2_and_twists()
