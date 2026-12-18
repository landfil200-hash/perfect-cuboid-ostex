#!/usr/bin/env python3
"""
Targeted Assault on the Remaining Hard Fibers in Band 100 < S <= 200:
  1. Exact isomorphism E_C1 <-> E5_min (to pull missing 2nd generators of E_C1 on (10,9)[181] and (12,7)[193]!).
  2. Test 2-param F_a, F_b covers on (10,1)[101] (where BOTH E_C1 & E_C2 are already 100% complete!).
  3. Find missing generator of E1(13,5)[194] & check full Q(i) E_D closure + wider CT on E5(13,5).
  4. Check E1(13,4)[185] -> d1_set and E_A/E_B bounds over Q(i) (since E2(13,4) has rank 1!).
"""
import json
import math
import os
import sys
from fractions import Fraction
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from deep_audit_41_to_65 import find_full_2selmer_generators_Q, sqfree_int
from test_E5_7_3_and_X_E1_E2 import fast_quartic_search
from attack_real_quad_ufd_band200 import RealQuadUFD
from audit_58_and_61_exact import hilbert_symbol_qp, find_conic_point_Z, find_local_point_C_d
from check_full_2selmer_58_61_65 import full_2selmer_P3_Q
from genus5_decomposition import ec_add
from deep_descent_d5_10_13 import gmul, gconj, gsub
from audit_series_41_to_65 import sqfree_gauss, three_center_ub


def minimize_a_b(a, b):
    """Divide a by s^2, b by s^4 for max integer s."""
    g = math.gcd(abs(a), abs(b))
    s = 1
    for p, e in sp.factorint(g).items():
        # need s^2 | a and s^4 | b
        ea = 0
        ta = abs(a)
        while ta % p == 0: ta //= p; ea += 1
        eb = 0
        tb = abs(b)
        while tb % p == 0: tb //= p; eb += 1
        k_p = min(ea // 2, eb // 4)
        s *= p ** k_p
    return a // (s * s), b // (s ** 4), s


def deep_solve_EC1_EC2(u, v):
    S = u * u + v * v
    K = RealQuadUFD(S)
    k = (u * v) // 2
    c0 = k * S
    a_C1_raw, b_C1_raw = -(u*u - u*v + v*v) * c0, k * k * c0 * c0
    a_C2_raw, b_C2_raw =  (u*u + u*v + v*v) * c0, k * k * c0 * c0
    a1, b1, s1 = minimize_a_b(a_C1_raw, b_C1_raw)
    a2, b2, s2 = minimize_a_b(a_C2_raw, b_C2_raw)
    print(f"\n=== ({u},{v}) [S={S}] Minimized E_C1 (s1={s1}): a={a1}, b={b1} | E_C2 (s2={s2}): a={a2}, b={b2} ===", flush=True)

    def solve_min(name, a_m, b_m, sc):
        des, f1, f2, pts2 = find_full_2selmer_generators_Q(name, a_m, b_m, max_xz=400)
        for d in des["S1"]:
            if d not in f1:
                pt = fast_quartic_search(d, a_m, b_m // d, max_xz=3000)
                if pt:
                    x, z, y = pt
                    f1[d] = (Fraction(d * x * x, z * z), Fraction(d * x * y, z**3))
        ah, bh = -2 * a_m, a_m * a_m - 4 * b_m
        for d2 in des["S2"]:
            if d2 not in f2:
                pt = fast_quartic_search(d2, ah, bh // d2, max_xz=3000)
                if pt:
                    x, z, y = pt
                    Xp, Yp = Fraction(d2 * x * x, z * z), Fraction(d2 * x * y, z**3)
                    f2[d2] = (Xp, Yp)
                    if Xp != 0:
                        pts2[d2] = (Yp * Yp / (4 * Xp * Xp), Yp * (Xp * Xp - bh) / (8 * Xp * Xp))
        print(f"  {name}: rank_ub={des['rank_ub']} | S1={len(f1)}/{len(des['S1'])} {sorted(f1.keys())} | S2={len(f2)}/{len(des['S2'])}", flush=True)
        # Scale points back to raw (X = sc^2 * X_min)
        raw_pts = [(P[0] * sc * sc, P[1] * sc**3) for P in list(f1.values()) + list(pts2.values()) if P is not None]
        return des, f1, f2, raw_pts

    des1, f1_1, f2_1, pts1 = solve_min(f"E_C1_min({u},{v})", a1, b1, s1)
    r_C1 = K.mul((c0, 0), ((u*u - u*v + v*v - (u - v)) // 2, u - v))
    X_deg = Fraction(k * c0 * u * u, v * v)
    gens = [(sqfree_int(Fraction(b_C1_raw)), K.sqfree(K.neg(r_C1)))]
    for P in [(X_deg, Fraction(1))] + pts1:
        if P[0] != 0:
            px, qx = P[0].numerator, P[0].denominator
            diff = K.sub((px, 0), K.mul((qx, 0), r_C1))
            gens.append((sqfree_int(P[0]), K.sqfree(K.mul((qx, 0), diff))))
    grp1 = {(1, (1, 0))}
    for gq, gk in gens:
        grp1 = grp1 | {(sqfree_int(Fraction(s_ * gq)), K.sqfree(K.mul(z_, gk))) for (s_, z_) in grp1}
    c1_full = (len(grp1) == 2 ** (des1["rank_ub"] + 1)) or (len(f1_1) == len(des1["S1"]) and len(f2_1) == len(des1["S2"]))
    alpha1 = ((u - v - 1) // 2, 1)
    k_a1 = K.mul((k, 0), alpha1)
    xr1_slice = sorted({z for (sq_, z) in grp1 if sq_ == S})
    L3_set = sorted({K.sqfree(K.mul((u - v, 0), K.mul(k_a1, z))) for z in xr1_slice})
    print(f"  >>> E_C1 COMPLETE={c1_full} (|grp1|={len(grp1)}/{2**(des1['rank_ub']+1)}) | L3/L1 ({len(L3_set)}): {L3_set}", flush=True)

    sqS = K.sqrtD
    rt = {
        "p1": (u*u - v*v, 0), "m1": (-(u*u - v*v), 0),
        "ps": K.mul((u + v, 0), sqS), "ms": K.mul((-(u + v), 0), sqS),
        "p2": K.mul((u - v, 0), sqS), "m2": K.mul((-(u - v), 0), sqS),
    }
    def eval_fam(fname, c4_tuple, gamma):
        c1, c2, c3, c4 = c4_tuple
        R1 = K.mul(gamma, K.mul(K.sub(rt[c4], rt[c3]), K.sub(rt[c2], rt[c1])))
        R2 = K.mul(gamma, K.mul(K.sub(rt[c4], rt[c2]), K.sub(rt[c3], rt[c1])))
        mu, ubs = K.three_center_ub(R1, R2)
        print(f"    {fname:20s} gamma={str(gamma):16s} -> ub={mu} {ubs}", flush=True)
        return mu

    ub_r3 = {}
    for r3 in L3_set:
        g1 = K.sqfree(K.mul((-k, 0), r3))
        g2 = K.sqfree(r3)
        print(f"  [Branch L3/L1 = {r3}]", flush=True)
        ub_r3[r3] = min(
            eval_fam("F_e1", ("p1", "ps", "p2", "m2"), g1),
            eval_fam("F_e2", ("p1", "ms", "p2", "m2"), g2),
            eval_fam("F_f1", ("m1", "ps", "p2", "m2"), g1),
            eval_fam("F_f2", ("m1", "ms", "p2", "m2"), g2),
        )
    print(f"  >>> ({u},{v}) [S={S}] 1-PARAM CLOSURE? complete={c1_full}, all_ub<=1={all(v <= 1 for v in ub_r3.values())}, ubs={ub_r3}", flush=True)


def check_10_1_Fab():
    print("\n=== CHECKING 2-PARAM F_a, F_b ON (10, 1) [S = 101] ===", flush=True)
    u, v, S = 10, 1, 101
    k = 5
    K = RealQuadUFD(S)
    sqS = K.sqrtD
    rt = {
        "p1": (99, 0), "m1": (-99, 0),
        "ps": K.mul((11, 0), sqS), "ms": K.mul((-11, 0), sqS),
        "p2": K.mul((9, 0), sqS), "m2": K.mul((-9, 0), sqS),
    }
    L3_set = [(-56, 11), (-45, -11)]
    L6_set = [(46, 9), (55, -9)]
    # F_a = (p1, m1, ps, p2): prod ~ (e^2) * (-e*r3) * (k*e*r6) = -k * r3 * r6
    # F_b = (p1, m1, ps, m2): prod ~ (e^2) * (-e*r3) * (e*r6)   = -r3 * r6
    for r3 in L3_set:
        for r6 in L6_set:
            rp = K.sqfree(K.mul(r3, r6))
            for fname, tup, gam in [
                ("F_a (p1,m1,ps,p2)", ("p1", "m1", "ps", "p2"), K.sqfree(K.mul((-k, 0), rp))),
                ("F_b (p1,m1,ps,m2)", ("p1", "m1", "ps", "m2"), K.sqfree(K.neg(rp))),
            ]:
                c1, c2, c3, c4 = tup
                R1 = K.mul(gam, K.mul(K.sub(rt[c4], rt[c3]), K.sub(rt[c2], rt[c1])))
                R2 = K.mul(gam, K.mul(K.sub(rt[c4], rt[c2]), K.sub(rt[c3], rt[c1])))
                mu, ubs = K.three_center_ub(R1, R2)
                print(f"  r3={r3}, r6={r6} | {fname} gamma={gam} (N={K.norm(gam)}) -> ub={mu} {ubs}", flush=True)


def check_13_5_E1_and_CT():
    print("\n=== DEEP CHECK (13, 5) [S = 194]: E1 FULL GENERATORS + E_D OVER Q(i) ===", flush=True)
    u, v, S = 13, 5, 194
    B1 = 4 * S * u * v
    # Minimize E1: Y^2 = X*(X^2 + B1^2) -> B1 = 4*194*65 = 50440 = 8*5*13*97 -> s^2 divides B1 -> s = 2!
    a1, b1, s1 = minimize_a_b(0, B1 * B1)
    des, f1, f2, pts2 = find_full_2selmer_generators_Q("E1_min(13,5)", a1, b1, max_xz=500)
    for d in des["S1"]:
        if d not in f1:
            pt = fast_quartic_search(d, a1, b1 // d, max_xz=3500)
            if pt:
                x, z, y = pt
                f1[d] = (Fraction(d * x * x, z * z), Fraction(d * x * y, z**3))
    ah, bh = 0, -4 * b1
    for d2 in des["S2"]:
        if d2 not in f2:
            pt = fast_quartic_search(d2, ah, bh // d2, max_xz=3500)
            if pt:
                x, z, y = pt
                Xp, Yp = Fraction(d2 * x * x, z * z), Fraction(d2 * x * y, z**3)
                f2[d2] = (Xp, Yp)
                if Xp != 0:
                    pts2[d2] = (Yp * Yp / (4 * Xp * Xp), Yp * (Xp * Xp - bh) / (8 * Xp * Xp))
    print(f"  E1_min(13,5): rank_ub={des['rank_ub']} | S1={len(f1)}/{len(des['S1'])} {sorted(f1.keys())} | S2={len(f2)}/{len(des['S2'])}", flush=True)
    # Build FULL d1_set from ALL points found!
    ab = (u, -v)
    raw_pts = [(Fraction(4 * S * u * u), Fraction(8 * S * S * u * u)),
               (Fraction(4 * S * v * v), Fraction(8 * S * S * v * v))] + [
               (P[0] * s1 * s1, P[1] * s1**3) for P in list(f1.values()) + list(pts2.values()) if P is not None]
    gen_imgs = [(1, sqfree_gauss((0, 4 * u * v * S)))]
    for P in raw_pts:
        if P[0] != 0:
            px, qx = P[0].numerator, P[0].denominator
            psi1 = sqfree_gauss(gmul((qx, 0), (px, 4 * u * v * S * qx)))
            gen_imgs.append((sqfree_int(P[0]), psi1))
    grp1 = {(1, (1, 0))}
    for img in gen_imgs:
        grp1 = grp1 | {(sqfree_int(Fraction(s * img[0])), sqfree_gauss(gmul(z, img[1]))) for (s, z) in grp1}
    d1_set = sorted({sqfree_gauss(gmul(ab, z)) for (s, z) in grp1 if s == S})
    print(f"  |grp1|={len(grp1)} (need 8 for exact rank 2 with |E[2]|=2!) | d1_set={d1_set}", flush=True)
    for d1 in d1_set:
        m, ubs = three_center_ub(u, v, "D", d1)
        print(f"    E_D^({d1}): min_ub={m} {ubs}", flush=True)


if __name__ == "__main__":
    deep_solve_EC1_EC2(10, 9)   # S = 181 (rank 10 = 2g!)
    deep_solve_EC1_EC2(12, 7)   # S = 193
    check_10_1_Fab()
    check_13_5_E1_and_CT()
