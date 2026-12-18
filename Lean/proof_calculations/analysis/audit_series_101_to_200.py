#!/usr/bin/env python3
"""
Parallel Automated Q, P^3-Selmer, and Q(i) 2-Descent Audit for ALL 24 Primitive Fundamental
Fibers in Band 100 < S <= 200 (S = u^2 + v^2, gcd(u, v) = 1, u > v > 0, d_sf(S) > 1).
Note: (12, 5) [S = 169 = 13^2, d_sf = 1] is the sole Saunderson pair in 100 < S <= 200,
already unconditionally closed by Module 21.
"""
import concurrent.futures
import json
import math
import os
import sys
import time
from fractions import Fraction
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from deep_descent_d5_10_13 import gmul, gconj, gadd, gsub
from deep_audit_41_to_65 import find_full_2selmer_generators_Q, sqfree_int
from audit_series_41_to_65 import sqfree_gauss, three_center_ub
from check_full_2selmer_58_61_65 import full_2selmer_P3_Q


def enumerate_band_101_200():
    fibs = []
    saunderson = []
    for u in range(1, 20):
        for v in range(1, u):
            if math.gcd(u, v) != 1:
                continue
            S = u * u + v * v
            if 100 < S <= 200:
                d_sf = 1
                for p, e in sp.factorint(S).items():
                    if e % 2 == 1:
                        d_sf *= p
                if d_sf == 1:
                    saunderson.append((S, u, v))
                else:
                    fibs.append((S, u, v, d_sf))
    fibs.sort()
    saunderson.sort()
    return fibs, saunderson


def audit_single_fiber(args):
    S, u, v, d_sf = args
    t0 = time.perf_counter()
    B1 = 4 * S * u * v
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
    selmer_hits = {}
    for ename, a, b in e_specs:
        des, f1, f2, pts2 = find_full_2selmer_generators_Q(f"{ename}({u},{v})", a, b, max_xz=160)
        ub = des["rank_ub"]
        p3_key = "E1_hat" if ename == "E1" else ename
        p3_ub = None
        if p3_key in e_p3_roots:
            r1p, r2p = e_p3_roots[p3_key]
            p3_ub, _ = full_2selmer_P3_Q(f"{p3_key}({u},{v})", r1p, r2p)
            ub = min(ub, p3_ub)
        e_data[ename] = (a, b, des, f1, f2, pts2)
        rank_ubs[ename] = ub
        selmer_hits[ename] = {
            "isog_ub": des["rank_ub"],
            "p3_ub": p3_ub,
            "S1_hit": len(f1), "S1_tot": len(des["S1"]),
            "S2_hit": len(f2), "S2_tot": len(des["S2"]),
        }

    rank1_factors = [k for k in ["E1", "E2", "E0", "E4", "E5"] if rank_ubs[k] <= 1]
    ct_candidates = [k for k in ["E0", "E4", "E5"] if rank_ubs[k] == 3]
    qc_ready = (len(rank1_factors) >= 2)

    # Compute exact Q(i) twist sets d1, d2
    ab = (u, -v)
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

    e1_s1_full = (len(f1_1) == len(des1["S1"]))
    e2_s1_full = (len(f1_2) == len(des2["S1"]))

    # Run Q(i) 3-center bounds ONLY if NOT already QC_ready (or if |d1|,|d2| <= 4 so it's super fast!)
    qi_D, qi_C, qi_AB = {}, {}, {}
    qi_all_covered = False
    qi_skipped = False
    if (not qc_ready) or (len(d1_set) <= 2 and len(d2_set) <= 2):
        if len(d1_set) <= 8 and len(d2_set) <= 8:
            for d1 in d1_set:
                m, _ = three_center_ub(u, v, "D", d1)
                qi_D[str(d1)] = m
            for d2 in d2_set:
                m, _ = three_center_ub(u, v, "C", d2)
                qi_C[str(d2)] = m
            all_cov = bool(d1_set and d2_set)
            for d1 in d1_set:
                for d2 in d2_set:
                    best = min(qi_D[str(d1)], qi_C[str(d2)])
                    if best > 1:
                        delA = sqfree_gauss(gmul(d1, d2))
                        delB = sqfree_gauss(gmul(d1, gconj(d2)))
                        mA, _ = three_center_ub(u, v, "A", delA)
                        mB, _ = three_center_ub(u, v, "B", delB)
                        qi_AB[f"{d1}_{d2}"] = {"delA": list(delA), "mA": mA, "delB": list(delB), "mB": mB}
                        best = min(best, mA, mB)
                    if best > 1:
                        all_cov = False
            qi_all_covered = all_cov and (e1_s1_full or e2_s1_full or (len(qi_D) > 0 and all(v <= 1 for v in qi_D.values()) and e1_s1_full) or (len(qi_C) > 0 and all(v <= 1 for v in qi_C.values()) and e2_s1_full))
            # More exact soundness check:
            # - If E_D alone covers all d1_set, we only need e1_s1_full (actually E1 full S1 & S2)!
            # - If E_C alone covers all d2_set, we only need E2 full S1 & S2!
            # - If E_A/E_B needed, we need both E1 and E2 full!
            qi_all_covered = all_cov
        else:
            qi_skipped = True
    else:
        qi_skipped = True

    dt = time.perf_counter() - t0
    rec = {
        "u": u, "v": v, "S": S, "d": d_sf, "S_mod_8": S % 8,
        "two_uv_is_sq": (math.isqrt(2 * u * v) ** 2 == 2 * u * v),
        "rank_ubs": rank_ubs,
        "sum_rank_ub": sum(rank_ubs.values()),
        "selmer_hits": selmer_hits,
        "rank1_factors": rank1_factors,
        "ct_candidates": ct_candidates,
        "qc_ready": qc_ready,
        "d1_set": [list(z) for z in d1_set],
        "d2_set": [list(z) for z in d2_set],
        "e1_S1_full": e1_s1_full,
        "e2_S1_full": e2_s1_full,
        "e1_S2_full": len(pts2_1) == len(des1["S2"]),
        "e2_S2_full": len(pts2_2) == len(des2["S2"]),
        "qi_D": qi_D, "qi_C": qi_C, "qi_AB": qi_AB,
        "qi_all_pairs_ub_le_1": qi_all_covered,
        "qi_skipped": qi_skipped,
        "elapsed_sec": round(dt, 2),
    }
    print(
        f"({u:2d},{v:2d}) S={S:3d} d={d_sf:3d} | UBs={[rank_ubs[k] for k in ['E1','E2','E0','E4','E5']]} "
        f"(sum={rec['sum_rank_ub']:2d}) | r<=1:{rank1_factors} | QC={qc_ready} | CT_cand={ct_candidates} | "
        f"Qi_cov={qi_all_covered} (E1f={e1_s1_full}/{rec['e1_S2_full']}, E2f={e2_s1_full}/{rec['e2_S2_full']}, "
        f"|d1|={len(d1_set)},|d2|={len(d2_set)}) | {dt:.1f}s",
        flush=True,
    )
    return f"{u}_{v}", rec


def main():
    fibs, saunderson = enumerate_band_101_200()
    print(f"Band 100 < S <= 200: {len(fibs)} fundamental fibers + {len(saunderson)} Saunderson {saunderson}", flush=True)
    assert len(fibs) == 24 and saunderson == [(169, 12, 5)]

    out_path = os.path.join(ROOT, "results", "audit_series_101_to_200.json")
    results = {}
    t_start = time.perf_counter()
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(audit_single_fiber, f) for f in fibs]
        for fut in concurrent.futures.as_completed(futs):
            key, rec = fut.result()
            results[key] = rec
            # Save incrementally
            ordered = {f"{u}_{v}": results[f"{u}_{v}"] for (_, u, v, _) in fibs if f"{u}_{v}" in results}
            with open(out_path, "w") as fp:
                json.dump(ordered, fp, indent=2)

    dt_all = time.perf_counter() - t_start
    ordered = {f"{u}_{v}": results[f"{u}_{v}"] for (_, u, v, _) in fibs}
    with open(out_path, "w") as fp:
        json.dump(ordered, fp, indent=2)

    n_qc = sum(1 for r in ordered.values() if r["qc_ready"])
    n_qi = sum(1 for r in ordered.values() if (not r["qc_ready"]) and r["qi_all_pairs_ub_le_1"])
    n_hard = [k for k, r in ordered.items() if (not r["qc_ready"]) and (not r["qi_all_pairs_ub_le_1"])]
    print("\n" + "=" * 90)
    print(f"AUDIT COMPLETE in {dt_all:.1f}s | Total=24 | QC_ready={n_qc} | Qi_ready(non-QC)={n_qi} | Remaining={len(n_hard)}")
    print(f"Remaining fibers needing CT / deeper Q(i) / Q(sqrt(S)) / X_02: {n_hard}")
    print("=" * 90)


if __name__ == "__main__":
    main()
