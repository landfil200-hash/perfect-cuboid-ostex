#!/usr/bin/env python3
"""
HIGH-YIELD CHECK: Full 2-Selmer Sel^2 over UFD Q(i) across H_2 covers (E_A, E_B, E_C, E_D) for:
  1. Fiber (10, 1) [S=101]: E_A, E_B at delta in {11, 1111} (2-isogeny was 3 -> does Full Sel^2 drop to 1?!)
  2. Fiber (13, 4) [S=185]: Compute d1_set from E_1(13, 4) (NEVER computed in v9.0!) and test ALL E_D, E_A, E_B
     (both 2-isogeny and Full Sel^2 over Q(i)!)
  3. Fiber (11, 8) [S=185]: Full Sel^2 over Q(i) on E_D (which had ub=2,3) and E_B (which had ub=3)!
"""
import math, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from deep_audit_41_to_65 import find_full_2selmer_generators_Q, sqfree_int
from deep_descent_d5_10_13 import gmul, gsub
from audit_series_41_to_65 import sqfree_gauss, three_center_ub
from certify_Qi_series_41_53_65 import make_cover_model_only
from test_E5_7_3_and_X_E1_E2 import fast_quartic_search


def main():
    t0 = time.time()
    Qi = QuadUFD(-1)

    # 1. (10, 1) [S = 101]: Full Sel^2 on E_A, E_B for delta in {11, 1111, 55, 5555}
    print("=" * 84)
    print("1. FIBER (10, 1) [S=101]: Full Sel^2 over Q(i) on E_A, E_B (d1 in {5i, 101i}, d2 in {11i, 55i})")
    print("=" * 84, flush=True)
    for kind in ("A", "B"):
        for delta in [(55, 0), (11, 0), (1111, 0), (5555, 0)]:
            r1, r2, _, _ = make_cover_model_only(10, 1, kind, delta)
            rk, _, _, _ = full_2selmer_quad(Qi, r1, r2, f"(10,1) E_{kind}^({delta})")

    # 2. (13, 4) [S = 185]: Compute d1_set from E_1(13, 4) [p3_ub = 2] and test ALL E_D, E_A, E_B!!
    print("\n" + "=" * 84)
    print("2. FIBER (13, 4) [S=185]: Computing MISSING d1_set from E_1(13,4) & testing E_D, E_A, E_B over Q(i)!")
    print("=" * 84, flush=True)
    u, v, S = 13, 4, 185
    B1 = 4 * S * u * v
    # E1: Y^2 = X*(X^2 + B1^2) = X*(X - i*B1)*(X + i*B1), roots over Q(i) are 0, +-i*B1!
    # Also on E1_hat: Y^2 = X*(X - 2*B1)*(X + 2*B1) [full Q-2-torsion, p3_ub = 2!]
    des1, f1_1, f2_1, pts2_1 = find_full_2selmer_generators_Q("E1(13,4)", 0, B1 * B1, max_xz=300)
    # Try harder on missing S2 if needed (remember p3_ub = 2, so |E1(Q)/2E1(Q)| = 2^(2+1) = 8!):
    ah1, bh1 = 0, -4 * B1 * B1
    for d2 in des1["S2"]:
        if d2 not in f2_1:
            pt = fast_quartic_search(d2, ah1, bh1 // d2, max_xz=600)
            if pt:
                x, z, y = pt
                Xp, Yp = Fraction(d2 * x * x, z * z), Fraction(d2 * x * y, z**3)
                f2_1[d2] = (Xp, Yp)
                if Xp != 0:
                    pts2_1[d2] = (Yp*Yp/(4*Xp*Xp), Yp*(Xp*Xp - bh1)/(8*Xp*Xp))
    print(f"  E1(13,4): isog_ub={des1['rank_ub']} | S1={len(f1_1)}/{len(des1['S1'])}, S2={len(f2_1)}/{len(des1['S2'])}")

    # Compute exact Q(i) image psi1(P) = [X - i*B1] in Q(i)*/Q(i)*^2 (where B1 = 4*S*u*v)!
    # Recall from audit_series_101_to_200.py:
    #   r1_root = (0, 4*S*u*v), al = (u, v), d1 = sqfree_gauss(al * psi1(P)) for s == S!
    al = (u, v)
    r1_root = (0, B1)
    gen_imgs_1 = [(1, sqfree_gauss((-r1_root[0], -r1_root[1])))]
    P_u1 = (Fraction(4 * S * u * u), Fraction(8 * S * u * u * S))
    P_v1 = (Fraction(4 * S * v * v), Fraction(8 * S * v * v * S))
    for P in [P_u1, P_v1] + list(f1_1.values()) + list(pts2_1.values()):
        if P is not None and P[0] != 0:
            px, qx = P[0].numerator, P[0].denominator
            val = gsub((px, 0), gmul((qx, 0), r1_root))
            psi1 = sqfree_gauss(gmul((qx, 0), val))
            gen_imgs_1.append((sqfree_int(P[0]), psi1))
    grp1 = {(1, (1, 0))}
    for img in gen_imgs_1:
        grp1 = grp1 | {(sqfree_int(Fraction(s * img[0])), sqfree_gauss(gmul(z, img[1]))) for (s, z) in grp1}
    d1_set = sorted({sqfree_gauss(gmul(al, z)) for (s, z) in grp1 if s == S})
    d2_set = [(0, 17), (221, 0)]  # from rank-1 E2(13,4)!
    print(f"  |grp1| = {len(grp1)} (expected 8 if E1 rank=2 & complete!), d1_set = {d1_set}")
    print(f"  d2_set (from rank-1 E2) = {d2_set}")

    print("\n  Testing E_D^(d1) over Q(i):")
    for d1 in d1_set:
        mD, ubsD = three_center_ub(u, v, "D", d1)
        print(f"    E_D^({d1}): 3-center ub = {mD} {ubsD}", flush=True)
        if mD <= 3:
            r1, r2, _, _ = make_cover_model_only(u, v, "D", d1)
            full_2selmer_quad(Qi, r1, r2, f"(13,4) E_D^({d1})")

    print("\n  Testing E_A^(d1*d2) and E_B^(d1*d2) over Q(i):")
    for d1 in d1_set:
        for d2 in d2_set:
            delA = sqfree_gauss(gmul(d1, d2))
            delB = sqfree_gauss(gmul(d1, (d2[0], -d2[1])))  # wait: check audit_series_101_to_200.py def of delA, delB!
            mA, ubsA = three_center_ub(u, v, "A", delA)
            mB, ubsB = three_center_ub(u, v, "B", delA)
            print(f"    pair ({d1}, {d2}) -> del={delA}: E_A ub={mA} {ubsA} | E_B ub={mB} {ubsB}", flush=True)
            if mA <= 3:
                r1, r2, _, _ = make_cover_model_only(u, v, "A", delA)
                full_2selmer_quad(Qi, r1, r2, f"(13,4) E_A^({delA})")
            if mB <= 3:
                r1, r2, _, _ = make_cover_model_only(u, v, "B", delA)
                full_2selmer_quad(Qi, r1, r2, f"(13,4) E_B^({delA})")

    # 3. (11, 8) [S = 185]: Full Sel^2 on E_D (d1 in {1, 11, 185, 2035}) and E_B (del in {627, 115995})!
    print("\n" + "=" * 84)
    print("3. FIBER (11, 8) [S=185]: Full Sel^2 over Q(i) on E_D and E_B!")
    print("=" * 84, flush=True)
    for d1 in [(1, 0), (11, 0), (185, 0), (2035, 0)]:
        r1, r2, _, _ = make_cover_model_only(11, 8, "D", d1)
        full_2selmer_quad(Qi, r1, r2, f"(11,8) E_D^({d1})")
    for delv in [(627, 0), (115995, 0)]:
        r1, r2, _, _ = make_cover_model_only(11, 8, "B", delv)
        full_2selmer_quad(Qi, r1, r2, f"(11,8) E_B^({delv})")

    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
