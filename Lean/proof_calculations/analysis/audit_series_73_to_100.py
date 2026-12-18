#!/usr/bin/env python3
"""
Complete Q and Q(i) 2-Descent & P^3-Selmer Audit for ALL 7 Primitive Fundamental
Fibers in Series 65 < S <= 100 (S = u^2 + v^2, gcd(u,v) = 1, u > v > 0, d_sf > 1):
  1. (8, 3): S = 73, d = 73  (prime, S mod 8 = 1)
  2. (7, 5): S = 74, d = 74  (2 * 37, S mod 8 = 2)
  3. (9, 1): S = 82, d = 82  (2 * 41, S mod 8 = 2)
  4. (9, 2): S = 85, d = 85  (5 * 17, S mod 8 = 5)
  5. (7, 6): S = 85, d = 85  (5 * 17, S mod 8 = 5)
  6. (8, 5): S = 89, d = 89  (prime, S mod 8 = 1)
  7. (9, 4): S = 97, d = 97  (prime, S mod 8 = 1)
  Note: S = 100 = 10^2 has d_sf = 1 (Saunderson branch, Module 21) and NO coprime (u, v).
"""
import json
import math
from fractions import Fraction
import sympy as sp
import sys
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from genus5_decomposition import two_isogeny_descent
from deep_descent_d5_10_13 import gmul, gconj, gnorm, gadd, gsub, gdivmod, gaussian_prime_factors
from deep_audit_41_to_65 import find_full_2selmer_generators_Q, sqfree_int
from audit_series_41_to_65 import sqfree_gauss, three_center_ub
from check_full_2selmer_58_61_65 import full_2selmer_P3_Q


FIBERS_73_100 = [
    (8, 3),  # S = 73
    (7, 5),  # S = 74
    (9, 1),  # S = 82
    (9, 2),  # S = 85a
    (7, 6),  # S = 85b
    (8, 5),  # S = 89
    (9, 4),  # S = 97
]


def verify_completeness_65_to_100():
    found = []
    for u in range(1, 11):
        for v in range(1, u):
            if math.gcd(u, v) != 1:
                continue
            S = u * u + v * v
            if 65 < S <= 100:
                d_sf = 1
                for p, e in sp.factorint(S).items():
                    if e % 2 == 1:
                        d_sf *= p
                found.append((S, u, v, d_sf))
    found.sort()
    print("All coprime fibers with 65 < S <= 100:", found)
    assert set((u, v) for (_, u, v, d) in found if d > 1) == set(FIBERS_73_100)


def audit_fiber(u: int, v: int):
    S = u * u + v * v
    d_sf = 1
    for p, e in sp.factorint(S).items():
        if e % 2 == 1:
            d_sf *= p
    B1 = 4 * S * u * v
    print("\n" + "#" * 86)
    print(f"AUDIT FIBER ({u}, {v}) | S = {S}, d = {d_sf}, S mod 8 = {S % 8}")
    print("#" * 86)

    # 1. Exact Q-2-descent on all 5 elliptic factors + P^3 full 2-Selmer for full-2-torsion curves!
    e_specs = [
        ("E1", 0, B1 * B1),
        ("E2", -16 * u * u * v * v, B1 * B1),
        ("E0", S * (u + v) ** 2 + S * (u - v) ** 2, (S * (u + v) * (u - v)) ** 2),
        ("E4", -2 * S**2 * u * v - 2 * S * u * v * (u + v)**2, 4 * S**3 * u**2 * v**2 * (u + v)**2),
        ("E5",  2 * S**2 * u * v + 2 * S * u * v * (u - v)**2, 4 * S**3 * u**2 * v**2 * (u - v)**2),
    ]
    e_p3_roots = {
        "E1_hat": (-8 * S * u * v, 8 * S * u * v),
        "E0": (S * (u + v)**2, S * (u - v)**2),
        "E4": (-2 * S**2 * u * v, -2 * S * u * v * (u + v)**2),
        "E5": (2 * S**2 * u * v, 2 * S * u * v * (u - v)**2),
    }

    e_data = {}
    rank_ubs = {}
    rank_lbs = {}
    for ename, a, b in e_specs:
        des, f1, f2, pts2 = find_full_2selmer_generators_Q(f"{ename}({u},{v})", a, b, max_xz=180)
        ub = des["rank_ub"]
        # Refine full 2-Selmer in P^3(Q_p) for E1_hat, E0, E4, E5!
        p3_key = "E1_hat" if ename == "E1" else ename
        p3_ub = None
        if p3_key in e_p3_roots:
            r1p, r2p = e_p3_roots[p3_key]
            p3_ub, _ = full_2selmer_P3_Q(f"{p3_key}({u},{v})", r1p, r2p)
            ub = min(ub, p3_ub)
        # Count distinct S1/S2 hit sizes for quick lower bound hint
        e_data[ename] = (a, b, des, f1, f2, pts2)
        rank_ubs[ename] = ub
        rank_lbs[ename] = (len(f1), len(des["S1"]), len(f2), len(des["S2"]))
        print(f"  {ename}: 2-isog_ub={des['rank_ub']}, p3_ub={p3_ub} -> min_ub={ub} | "
              f"S1 hit {len(f1)}/{len(des['S1'])} {sorted(f1.keys())} | S2 hit {len(f2)}/{len(des['S2'])}")

    # Check Pigeonhole / Balakrishnan-Dogra QC applicability!
    rank1_factors = [k for k in ["E1", "E2", "E0", "E4", "E5"] if rank_ubs[k] <= 1]
    print(f"  >>> Q-rank upper bounds: {[rank_ubs[k] for k in ['E1','E2','E0','E4','E5']]} "
          f"(sum_ub = {sum(rank_ubs.values())}) | rank<=1 factors: {rank1_factors}")

    # 2. Exact admissible Gaussian twists delta_1, delta_2 from E1(Q) and E2(Q)
    al, ab = (u, v), (u, -v)
    ab2 = gmul(ab, ab)
    d_sf_S = sqfree_int(Fraction(S))

    _, _, des1, f1_1, _, pts2_1 = e_data["E1"]
    gen_imgs_1 = [(1, sqfree_gauss((0, 4 * u * v * S)))]
    for P in [(Fraction(4 * S * u * u), Fraction(8 * S * S * u * u)),
              (Fraction(4 * S * v * v), Fraction(8 * S * S * v * v))] + list(f1_1.values()) + list(pts2_1.values()):
        if P is not None and P[0] != 0:
            px, qx = P[0].numerator, P[0].denominator
            psi1 = sqfree_gauss(gmul((qx, 0), (px, 4 * u * v * S * qx)))
            gen_imgs_1.append((sqfree_int(P[0]), psi1))
    grp1 = {(1, (1, 0))}
    for img in gen_imgs_1:
        grp1 = grp1 | {(sqfree_int(Fraction(s * img[0])), sqfree_gauss(gmul(z, img[1]))) for (s, z) in grp1}
    d1_set = sorted({sqfree_gauss(gmul(ab, z)) for (s, z) in grp1 if s == d_sf_S})

    _, _, des2, f1_2, _, pts2_2 = e_data["E2"]
    r2_root = gmul((0, 4 * u * v), ab2)
    gen_imgs_2 = [(1, sqfree_gauss((-r2_root[0], -r2_root[1])))]
    for P in [(Fraction(4 * S * u * u), Fraction(8 * S * u * u * (u * u - v * v))),
              (Fraction(4 * S * v * v), Fraction(8 * S * v * v * (u * u - v * v)))] + list(f1_2.values()) + list(pts2_2.values()):
        if P is not None and P[0] != 0:
            px, qx = P[0].numerator, P[0].denominator
            val = gsub((px, 0), gmul((qx, 0), r2_root))
            psi2 = sqfree_gauss(gmul((qx, 0), val))
            gen_imgs_2.append((sqfree_int(P[0]), psi2))
    grp2 = {(1, (1, 0))}
    for img in gen_imgs_2:
        grp2 = grp2 | {(sqfree_int(Fraction(s * img[0])), sqfree_gauss(gmul(z, img[1]))) for (s, z) in grp2}
    d2_set = sorted({sqfree_gauss(gmul(ab, z)) for (s, z) in grp2 if s == d_sf_S})

    e1_full = (len(f1_1) == len(des1["S1"]) and len(pts2_1) == len(des1["S2"]))
    e2_full = (len(f1_2) == len(des2["S1"]) and len(pts2_2) == len(des2["S2"]))
    print(f"  [E1 Hom] |grp1|={len(grp1)} (S1 full={len(f1_1)==len(des1['S1'])}, S2 full={len(pts2_1)==len(des1['S2'])}) | d1={d1_set}")
    print(f"  [E2 Hom] |grp2|={len(grp2)} (S1 full={len(f1_2)==len(des2['S1'])}, S2 full={len(pts2_2)==len(des2['S2'])}) | d2={d2_set}")

    # 3. Evaluate 3-center 2-isogeny Q(i) rank upper bounds on E_D, E_C, E_A, E_B
    qi_D = {}
    for d1 in d1_set:
        m, ubs = three_center_ub(u, v, "D", d1)
        qi_D[str(d1)] = m
        print(f"    E_D^({d1}): min_ub = {m} {ubs}")
    qi_C = {}
    for d2 in d2_set:
        m, ubs = three_center_ub(u, v, "C", d2)
        qi_C[str(d2)] = m
        print(f"    E_C^({d2}): min_ub = {m} {ubs}")
    qi_AB = {}
    for d1 in d1_set:
        for d2 in d2_set:
            delA = sqfree_gauss(gmul(d1, d2))
            delB = sqfree_gauss(gmul(d1, gconj(d2)))
            mA, _ = three_center_ub(u, v, "A", delA)
            mB, _ = three_center_ub(u, v, "B", delB)
            qi_AB[f"{d1}_{d2}"] = {"delA": delA, "mA": mA, "delB": delB, "mB": mB}
            print(f"    pair ({d1}, {d2}) -> E_A^({delA}): ub={mA} | E_B^({delB}): ub={mB}")

    # Check if EVERY (d1, d2) pair has at least one cover in {E_D, E_C, E_A, E_B} with ub <= 1!
    all_pairs_covered_qi = bool(d1_set and d2_set)
    for d1 in d1_set:
        for d2 in d2_set:
            ab_rec = qi_AB[f"{d1}_{d2}"]
            best = min(qi_D[str(d1)], qi_C[str(d2)], ab_rec["mA"], ab_rec["mB"])
            if best > 1:
                all_pairs_covered_qi = False
    print(f"  >>> SUMMARY ({u},{v}) [S={S}]: QC_ready={len(rank1_factors)>=2} ({rank1_factors}) | "
          f"Qi_all_pairs_ub<=1={all_pairs_covered_qi} (E1_S1_full={len(f1_1)==len(des1['S1'])}, E2_S1_full={len(f1_2)==len(des2['S1'])})")

    return {
        "u": u, "v": v, "S": S, "d": d_sf, "S_mod_8": S % 8,
        "rank_ubs": rank_ubs,
        "rank1_factors": rank1_factors,
        "qc_ready": len(rank1_factors) >= 2,
        "d1_set": d1_set, "d2_set": d2_set,
        "e1_S1_full": len(f1_1) == len(des1["S1"]),
        "e2_S1_full": len(f1_2) == len(des2["S1"]),
        "qi_D": qi_D, "qi_C": qi_C, "qi_AB": qi_AB,
        "qi_all_pairs_ub_le_1": all_pairs_covered_qi,
    }


if __name__ == "__main__":
    verify_completeness_65_to_100()
    results = {}
    for u, v in FIBERS_73_100:
        results[f"{u}_{v}"] = audit_fiber(u, v)
    out_path = os.path.join(ROOT, "results", "audit_series_73_to_100.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved {out_path}")
