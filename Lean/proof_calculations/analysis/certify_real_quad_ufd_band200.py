#!/usr/bin/env python3
"""
UNIVERSAL REAL-QUADRATIC UFD Q(sqrt(S)) ALL-BRANCHES 2-DESCENT & ELLIPTIC CHABAUTY ENGINE
FOR PRIME HARD FIBERS IN BAND 100 < S <= 200:
  - (10, 1) [S = 101]  (rank(E_C1 ~ E5) = 1 proved by Cassels-Tate!)
  - (13, 2) [S = 173]  (rank(E_C1 ~ E5) = 1 proved by Cassels-Tate!)
  - (10, 9) [S = 181]  (rank 10 = 2g exact twin of (6, 5)[61]!)
  - (12, 7) [S = 193]  (rank(E_C2 ~ E4) = 1 proved by Cassels-Tate!)
  - (14, 1) [S = 197]

Uses our newly discovered universal symbolic factorization of E_C1 and E_C2 over O_K = Z[theta]:
  k = u*v/2, c0 = k*S
  E_C1: Y^2 = X*(X^2 - (u^2 - u*v + v^2)*c0*X + k^2*c0^2),  root r_C1 = c0*((u^2-uv+v^2-(u-v))/2 + (u-v)*theta)
  E_C2: Y^2 = X*(X^2 + (u^2 + u*v + v^2)*c0*X + k^2*c0^2),  root s_C2 = c0*(-(u^2+uv+v^2+(u+v))/2 + (u+v)*theta)
  X - r_C1 = c0 * alpha1 * (sqrt(S) - (u-v)*t) / (t - 1),   alpha1 = ((u-v-1)/2) + theta
  X - s_C2 = c0 * alpha2 * ((u+v)*t + sqrt(S)) / (t - 1),   alpha2 = ((u+v+1)/2) - theta
so:
  L3/L1 === k * alpha1 * (X - r_C1)  (mod K*^2)  [where L3 = (u+v)*sqrt(S) - T, L1 = T - (u^2-v^2)]
  L6/L1 === k * alpha2 * (X - s_C2)  (mod K*^2)  [where L6 = T + (u-v)*sqrt(S)]
"""
import json
import math
import os
import sys
import time
from fractions import Fraction
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from deep_audit_41_to_65 import find_full_2selmer_generators_Q, sqfree_int
from test_E5_7_3_and_X_E1_E2 import fast_quartic_search
from attack_real_quad_ufd_band200 import RealQuadUFD


def solve_Q_curve_complete(name, a_c, b_c, known_exact_rank=None, max_xz=600):
    des, f1, f2, pts2 = find_full_2selmer_generators_Q(name, a_c, b_c, max_xz=250)
    if known_exact_rank is None or len(f1) < len(des["S1"]):
        for d in des["S1"]:
            if d not in f1:
                pt = fast_quartic_search(d, a_c, b_c // d, max_xz=max_xz)
                if pt:
                    x, z, y = pt
                    f1[d] = (Fraction(d * x * x, z * z), Fraction(d * x * y, z**3))
    ah, bh = -2 * a_c, a_c * a_c - 4 * b_c
    if known_exact_rank is None or len(f2) < len(des["S2"]):
        for d2 in des["S2"]:
            if d2 not in f2:
                pt = fast_quartic_search(d2, ah, bh // d2, max_xz=max_xz)
                if pt:
                    x, z, y = pt
                    Xp, Yp = Fraction(d2 * x * x, z * z), Fraction(d2 * x * y, z**3)
                    f2[d2] = (Xp, Yp)
                    if Xp != 0:
                        pts2[d2] = (Yp * Yp / (4 * Xp * Xp), Yp * (Xp * Xp - bh) / (8 * Xp * Xp))
    return des, f1, f2, pts2


def check_2_sat_Q_2isog(a_c, b_c, P):
    """Check P and P + (0, 0) are NOT 2-divisible in E(Q) (so P generates E(Q)/2E(Q) when rank=1)."""
    # On E: Y^2 = X*(X^2 + a*X + b) with only one rational 2-torsion point T=(0,0) (since a^2-4b = S*sq, non-square!):
    # A point Q = (x, y) is in 2*E(Q) => x = sqfree_int(x) == 1 AND x^2 + a*x + b = ... actually
    # Wait: by 2-isogeny descent, Q in 2*E(Q) implies BOTH x in Q*^2 AND (x^2+a*x+b) in Q*^2?
    # Even simpler: Q in 2*E(Q) implies Q in ker(phi) where phi(x,y) = x mod Q*^2, i.e., sqfree_int(x) == 1!
    # Check sqfree_int(P[0]) != 1 AND sqfree_int((P+T)[0]) = sqfree_int(b / P[0]) != 1!
    # Wait: if b = k^2*c0^2 = SQUARE, then sqfree(b/x) == sqfree(x)!
    # So if sqfree_int(P[0]) != 1, then NEITHER P NOR P + T has square x-coordinate, so NEITHER is in 2*E(Q)!!
    return sqfree_int(P[0]) != 1


def analyze_all_branches_ufd(u: int, v: int, exact_rank_E5=None, exact_rank_E4=None):
    S = u * u + v * v
    K = RealQuadUFD(S)
    assert (u * v) % 2 == 0
    k = (u * v) // 2
    c0 = k * S
    a_C1 = -(u*u - u*v + v*v) * c0
    b_C1 = k * k * c0 * c0
    a_C2 = (u*u + u*v + v*v) * c0
    b_C2 = k * k * c0 * c0

    # Degenerate point t = S/(u^2-v^2) => s = (t+1)/(t-1) = (S + u^2 - v^2)/(S - (u^2 - v^2)) = u^2 / v^2!!
    # WHOA!! CHECK THAT: (t + 1)/(t - 1) = (2*u^2)/(2*v^2) = u^2 / v^2 ALWAYS!!
    # So X_deg = k * c0 * u^2 / v^2 = (k^2 * S * u^2) / v^2 => sqfree_Q(X_deg) == S != 1 ALWAYS!!
    # SO P_deg IS AUTOMATICALLY 2-SATURATED ON BOTH E_C1 AND E_C2 FOR EVERY (u, v)!!
    X_deg = Fraction(k * c0 * u * u, v * v)
    v1_deg = X_deg * (X_deg**2 + a_C1 * X_deg + b_C1)
    v2_deg = X_deg * (X_deg**2 + a_C2 * X_deg + b_C2)
    assert math.isqrt(v1_deg.numerator)**2 == v1_deg.numerator and math.isqrt(v1_deg.denominator)**2 == v1_deg.denominator
    assert math.isqrt(v2_deg.numerator)**2 == v2_deg.numerator and math.isqrt(v2_deg.denominator)**2 == v2_deg.denominator
    assert check_2_sat_Q_2isog(a_C1, b_C1, (X_deg, Fraction(1)))

    # Verify exact roots over O_K
    r_C1 = K.mul((c0, 0), ((u*u - u*v + v*v - (u - v)) // 2, u - v))
    s_C2 = K.mul((c0, 0), (-(u*u + u*v + v*v + (u + v)) // 2, u + v))
    assert K.add(K.mul(r_C1, r_C1), K.add(K.mul((a_C1, 0), r_C1), (b_C1, 0))) == (0, 0)
    assert K.add(K.mul(s_C2, s_C2), K.add(K.mul((a_C2, 0), s_C2), (b_C2, 0))) == (0, 0)

    print("\n" + "#" * 90)
    print(f"UNIVERSAL Q(sqrt({S})) ALL-BRANCHES ANALYSIS FOR ({u}, {v}) | k={k}, eps={K.eps}")
    print(f"  Exact ranks from CT: E_C1(~E5)={exact_rank_E5}, E_C2(~E4)={exact_rank_E4}")
    print("#" * 90, flush=True)

    # Build K-hom group for E_C1 and E_C2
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

    # For E_C1: if exact_rank_E5 == 1, P_deg + T ALREADY generate 100% of E_C1(Q)/2E_C1(Q) (size 4 = 2^(1+1))!
    if exact_rank_E5 == 1:
        pts_C1 = [(X_deg, Fraction(1))]
        c1_complete = True
        print("  [E_C1 ~ E5] EXACT RANK = 1 (via CT) + P_deg 2-saturated (sqfree(X_deg)=S) => 100% COMPLETE!", flush=True)
    else:
        des1, f1_1, f2_1, pts2_1 = solve_Q_curve_complete(f"E_C1({u},{v})", a_C1, b_C1, max_xz=800)
        pts_C1 = [(X_deg, Fraction(1))] + list(f1_1.values()) + list(pts2_1.values())
        grp_tmp = build_K_hom_group(pts_C1, r_C1, b_C1)
        c1_complete = (len(f1_1) == len(des1["S1"]) and len(f2_1) == len(des1["S2"])) or (len(grp_tmp) == 2**(des1["rank_ub"] + 1))
        print(f"  [E_C1 ~ E5] rank_ub={des1['rank_ub']} | S1={len(f1_1)}/{len(des1['S1'])} S2={len(f2_1)}/{len(des1['S2'])} | |grp|={len(grp_tmp)} | complete={c1_complete}", flush=True)

    if exact_rank_E4 == 1:
        pts_C2 = [(X_deg, Fraction(1))]
        c2_complete = True
        print("  [E_C2 ~ E4] EXACT RANK = 1 (via CT) + P_deg 2-saturated (sqfree(X_deg)=S) => 100% COMPLETE!", flush=True)
    else:
        des2, f1_2, f2_2, pts2_2 = solve_Q_curve_complete(f"E_C2({u},{v})", a_C2, b_C2, max_xz=800)
        pts_C2 = [(X_deg, Fraction(1))] + list(f1_2.values()) + list(pts2_2.values())
        grp_tmp2 = build_K_hom_group(pts_C2, s_C2, b_C2)
        c2_complete = (len(f1_2) == len(des2["S1"]) and len(f2_2) == len(des2["S2"])) or (len(grp_tmp2) == 2**(des2["rank_ub"] + 1))
        print(f"  [E_C2 ~ E4] rank_ub={des2['rank_ub']} | S1={len(f1_2)}/{len(des2['S1'])} S2={len(f2_2)}/{len(des2['S2'])} | |grp|={len(grp_tmp2)} | complete={c2_complete}", flush=True)

    grp_C1 = build_K_hom_group(pts_C1, r_C1, b_C1)
    grp_C2 = build_K_hom_group(pts_C2, s_C2, b_C2)
    xr1_slice = sorted({z for (sq_, z) in grp_C1 if sq_ == S})
    xs1_slice = sorted({z for (sq_, z) in grp_C2 if sq_ == S})

    alpha1 = ((u - v - 1) // 2, 1)
    alpha2 = ((u + v + 1) // 2, -1)
    k_a1 = K.mul((k, 0), alpha1)
    k_a2 = K.mul((k, 0), alpha2)
    L3_set = sorted({K.sqfree(K.mul(k_a1, z)) for z in xr1_slice})
    L6_set = sorted({K.sqfree(K.mul(k_a2, z)) for z in xs1_slice})

    # Verify degenerate point T_deg = S lies in BOTH L3_set and L6_set!
    # Wait: L1 = T - (u^2-v^2), L3 = (u+v)*sqrt(S) - T, L6 = T + (u-v)*sqrt(S)
    # Check: T = (u^2-v^2)*t.
    #   L3 / L1 = ((u+v)*sqrt(S) - (u^2-v^2)*t) / ((u^2-v^2)*(t-1)) = (u+v)/(u^2-v^2) * (sqrt(S) - (u-v)*t)/(t-1) = (1/(u-v)) * ...
    #   WAIT A SECOND!! Notice factor 1/(u-v) in L3/L1 and 1/(u+v) in L6/L1!!
    #   Check! (u+v)/(u^2-v^2) = 1/(u-v) -> multiply by (u-v) (not 1 when u-v != 1!)
    #   AND L6/L1 = ((u-v)*sqrt(S) + (u^2-v^2)*t)/((u^2-v^2)*(t-1)) = (1/(u+v)) * ((u+v)*t + sqrt(S))/(t-1) -> multiply by (u+v)!!
    #   LET'S CHECK AT T = S (t = S/(u^2-v^2)):
    sqS = K.sqrtD
    L1_deg = (S - (u*u - v*v), 0)  # = 2*v^2
    L3_deg = K.sub(K.mul((u + v, 0), sqS), (S, 0))
    L6_deg = K.add((S, 0), K.mul((u - v, 0), sqS))
    c3_deg = K.sqfree(K.mul(L3_deg, L1_deg))
    c6_deg = K.sqfree(K.mul(L6_deg, L1_deg))
    L3_set = sorted({K.sqfree(K.mul((u - v, 0), z)) for z in L3_set})
    L6_set = sorted({K.sqfree(K.mul((u + v, 0), z)) for z in L6_set})
    assert c3_deg in L3_set, f"c3_deg={c3_deg} not in L3_set={L3_set}!"
    assert c6_deg in L6_set, f"c6_deg={c6_deg} not in L6_set={L6_set}!"
    print(f"  [OK] Verified universal L3/L1 ({len(L3_set)} classes, complete={c1_complete}): {L3_set}")
    print(f"  [OK] Verified universal L6/L1 ({len(L6_set)} classes, complete={c2_complete}): {L6_set}", flush=True)

    # Now compute exact twists for ALL 6 families!
    # For T = (u^2-v^2)*t:
    #   T - (u^2-v^2) = L1 ~ e
    #   T + (u^2-v^2) = L2 ~ e  [since L1*L2 = (u^2-v^2)^2*(t^2-1) = sq!]
    #   (u+v)*sqrt(S) - T = L3 ~ e*r3   => T - (u+v)*sqrt(S) ~ -e*r3
    #   (u+v)*sqrt(S) + T = L4 ~ k*e*r3 [since L3*L4 = (u+v)^2*(S - (u-v)^2*t^2) = (u+v)^2*4*k*S*sq ~ k*sq in K!]
    #   T + (u-v)*sqrt(S) = L6 ~ e*r6
    #   T - (u-v)*sqrt(S) = L5 ~ k*e*r6 [since L5*L6 = (u-v)^2*((u+v)^2*t^2 - S) = (u-v)^2*4*k*S*sq ~ k*sq in K!]
    rt = {
        "p1": (u*u - v*v, 0),
        "m1": (-(u*u - v*v), 0),
        "ps": K.mul((u + v, 0), sqS),
        "ms": K.mul((-(u + v), 0), sqS),
        "p2": K.mul((u - v, 0), sqS),
        "m2": K.mul((-(u - v), 0), sqS),
    }

    def eval_fam(fname, c4_tuple, gamma):
        c1, c2, c3, c4 = c4_tuple
        R1 = K.mul(gamma, K.mul(K.sub(rt[c4], rt[c3]), K.sub(rt[c2], rt[c1])))
        R2 = K.mul(gamma, K.mul(K.sub(rt[c4], rt[c2]), K.sub(rt[c3], rt[c1])))
        mu, ubs = K.three_center_ub(R1, R2)
        mark = "  *** RANK <= 1!! ***" if mu <= 1 else ""
        print(f"    {fname:24s} | gamma={str(gamma):16s} (N={K.norm(gamma):8d}) | ub={mu} {ubs}{mark}", flush=True)
        return mu

    # 1-param families depending ONLY on L3/L1 (requires ONLY c1_complete!):
    #   F_e1 = (p1, ps, p2, m2): prod ~ e * (-e*r3) * (k*e^2) = -k*r3
    #   F_e2 = (p1, ms, p2, m2): prod ~ e * (k*e*r3) * (k*e^2) = r3
    #   F_f1 = (m1, ps, p2, m2): prod ~ -k*r3
    #   F_f2 = (m1, ms, p2, m2): prod ~ r3
    ub_by_r3 = {}
    print("  --- 1-PARAMETER FAMILIES DEPENDING ONLY ON E_C1 (~ E5) [L3/L1] ---", flush=True)
    for r3 in L3_set:
        g1 = K.sqfree(K.mul((-k, 0), r3))
        g2 = K.sqfree(r3)
        print(f"  [L3/L1 = {r3}]", flush=True)
        u_e1 = eval_fam("F_e1 (p1,ps,p2,m2)", ("p1", "ps", "p2", "m2"), g1)
        u_e2 = eval_fam("F_e2 (p1,ms,p2,m2)", ("p1", "ms", "p2", "m2"), g2)
        u_f1 = eval_fam("F_f1 (m1,ps,p2,m2)", ("m1", "ps", "p2", "m2"), g1)
        u_f2 = eval_fam("F_f2 (m1,ms,p2,m2)", ("m1", "ms", "p2", "m2"), g2)
        ub_by_r3[r3] = min(u_e1, u_e2, u_f1, u_f2)

    e1_alone_closes = c1_complete and all(v <= 1 for v in ub_by_r3.values())
    print(f"  >>> E_C1-ONLY 1-PARAM CLOSURE (rank_K <= 1 on ALL L3/L1)?  {e1_alone_closes} (ubs={ub_by_r3})", flush=True)

    # 1-param families depending ONLY on L6/L1 (requires ONLY c2_complete!):
    #   (T-ps)(T-ms) = T^2 - (u+v)^2*S = -L3*L4 ~ -k*e^2
    #   F_c1 = (p1, ps, ms, p2): prod ~ e * (-k*e^2) * (k*e*r6) = -r6
    #   F_c2 = (p1, ps, ms, m2): prod ~ e * (-k*e^2) * (e*r6)   = -k*r6
    #   F_d1 = (m1, ps, ms, p2): prod ~ -r6
    #   F_d2 = (m1, ps, ms, m2): prod ~ -k*r6
    ub_by_r6 = {}
    if not e1_alone_closes:
        print("  --- 1-PARAMETER FAMILIES DEPENDING ONLY ON E_C2 (~ E4) [L6/L1] ---", flush=True)
        for r6 in L6_set:
            g1 = K.sqfree(K.neg(r6))
            g2 = K.sqfree(K.mul((-k, 0), r6))
            print(f"  [L6/L1 = {r6}]", flush=True)
            u_c1 = eval_fam("F_c1 (p1,ps,ms,p2)", ("p1", "ps", "ms", "p2"), g1)
            u_c2 = eval_fam("F_c2 (p1,ps,ms,m2)", ("p1", "ps", "ms", "m2"), g2)
            u_d1 = eval_fam("F_d1 (m1,ps,ms,p2)", ("m1", "ps", "ms", "p2"), g1)
            u_d2 = eval_fam("F_d2 (m1,ps,ms,m2)", ("m1", "ps", "ms", "m2"), g2)
            ub_by_r6[r6] = min(u_c1, u_c2, u_d1, u_d2)
    e2_alone_closes = c2_complete and bool(ub_by_r6) and all(v <= 1 for v in ub_by_r6.values())
    print(f"  >>> E_C2-ONLY 1-PARAM CLOSURE (rank_K <= 1 on ALL L6/L1)?  {e2_alone_closes} (ubs={ub_by_r6})", flush=True)

    return {
        "u": u, "v": v, "S": S,
        "c1_complete": c1_complete, "c2_complete": c2_complete,
        "L3_set": [list(z) for z in L3_set], "L6_set": [list(z) for z in L6_set],
        "ub_by_r3": {str(kk): vv for kk, vv in ub_by_r3.items()},
        "ub_by_r6": {str(kk): vv for kk, vv in ub_by_r6.items()},
        "e1_alone_closes": e1_alone_closes,
        "e2_alone_closes": e2_alone_closes,
    }


if __name__ == "__main__":
    targets = [
        (13, 2, 1, None),    # S=173: CT proved rank(E5)=1!
        (10, 9, None, None), # S=181: rank 10 = 2g!
        (12, 7, None, 1),    # S=193: CT proved rank(E4)=1!
        (10, 1, 1, None),    # S=101: CT proved rank(E5)=1!
        (14, 1, None, None), # S=197
    ]
    out = {}
    for u, v, r5, r4 in targets:
        out[f"{u}_{v}"] = analyze_all_branches_ufd(u, v, exact_rank_E5=r5, exact_rank_E4=r4)
    with open(os.path.join(ROOT, "results", "real_quad_ufd_all_branches_band200.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("\nSUMMARY:", {k: (v["e1_alone_closes"], v["e2_alone_closes"]) for k, v in out.items()})
