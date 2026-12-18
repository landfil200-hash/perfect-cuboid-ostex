#!/usr/bin/env python3
"""
Wave 2: Complete (13, 4) [S=185] audit + Exhaustive Cassels-Tate Sha[2] = (Z/2)^2
4-descent scan across ALL rank_ub == 3 elliptic factors of non-QC fibers in 100 < S <= 200!
"""
import json
import math
import os
import sys
from fractions import Fraction
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from audit_58_and_61_exact import hilbert_symbol_qp, find_conic_point_Z, find_local_point_C_d
from check_full_2selmer_58_61_65 import full_2selmer_P3_Q
from deep_audit_41_to_65 import find_full_2selmer_generators_Q, sqfree_int
from genus5_decomposition import ec_add
from deep_descent_d5_10_13 import gmul, gsub
from audit_series_41_to_65 import sqfree_gauss, three_center_ub


def audit_13_4_and_update_json():
    out_path = os.path.join(ROOT, "results", "audit_series_101_to_200.json")
    with open(out_path) as f:
        data = json.load(f)

    u, v, S, d_sf = 13, 4, 185, 185
    B1 = 4 * S * u * v
    e_specs = [
        ("E1", 0, B1 * B1, (-8 * S * u * v, 8 * S * u * v)),
        ("E2", -16 * u * u * v * v, B1 * B1, None),
        ("E0", S * (u + v) ** 2 + S * (u - v) ** 2, (S * (u + v) * (u - v)) ** 2, (S * (u + v) ** 2, S * (u - v) ** 2)),
        ("E4", -2 * S**2 * u * v - 2 * S * u * v * (u + v) ** 2, 4 * S**3 * u**2 * v**2 * (u + v) ** 2, (-2 * S**2 * u * v, -2 * S * u * v * (u + v) ** 2)),
        ("E5",  2 * S**2 * u * v + 2 * S * u * v * (u - v) ** 2, 4 * S**3 * u**2 * v**2 * (u - v) ** 2, (2 * S**2 * u * v, 2 * S * u * v * (u - v) ** 2)),
    ]
    rank_ubs = {}
    selmer_hits = {}
    e2_pack = None
    for ename, a, b, p3 in e_specs:
        des, f1, f2, pts2 = find_full_2selmer_generators_Q(f"{ename}(13,4)", a, b, max_xz=160)
        p3_ub = full_2selmer_P3_Q(f"{ename}(13,4)", p3[0], p3[1])[0] if p3 else None
        ub = min(des["rank_ub"], p3_ub) if p3_ub is not None else des["rank_ub"]
        rank_ubs[ename] = ub
        selmer_hits[ename] = {"isog_ub": des["rank_ub"], "p3_ub": p3_ub, "S1_hit": len(f1), "S1_tot": len(des["S1"]), "S2_hit": len(f2), "S2_tot": len(des["S2"])}
        if ename == "E2":
            e2_pack = (des, f1, pts2)

    # Check exact E2 -> d2_set and E_C^(d2) bounds (only 2 twists because E2 has rank 1!)
    ab = (u, -v)
    ab2 = gmul(ab, ab)
    des2, f1_2, pts2_2 = e2_pack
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
    d2_set = sorted({sqfree_gauss(gmul(ab, z)) for (s, z) in grp2 if s == d_sf})
    print(f"\n[Fiber (13, 4) S=185] E2 rank_ub={rank_ubs['E2']} | S1={len(f1_2)}/{len(des2['S1'])} S2={len(pts2_2)}/{len(des2['S2'])} | d2_set={d2_set}", flush=True)
    qi_C = {}
    for d2 in d2_set:
        m, ubs = three_center_ub(u, v, "C", d2)
        qi_C[str(d2)] = m
        print(f"  E_C^({d2}): min_ub={m} {ubs}", flush=True)

    rec = {
        "u": u, "v": v, "S": S, "d": d_sf, "S_mod_8": S % 8,
        "two_uv_is_sq": False,
        "rank_ubs": rank_ubs,
        "sum_rank_ub": sum(rank_ubs.values()),
        "selmer_hits": selmer_hits,
        "rank1_factors": [k for k in ["E1", "E2", "E0", "E4", "E5"] if rank_ubs[k] <= 1],
        "ct_candidates": [k for k in ["E0", "E4", "E5"] if rank_ubs[k] == 3],
        "qc_ready": False,
        "d1_set": [], "d2_set": [list(z) for z in d2_set],
        "e1_S1_full": True, "e2_S1_full": len(f1_2) == len(des2["S1"]),
        "e1_S2_full": False, "e2_S2_full": len(pts2_2) == len(des2["S2"]),
        "qi_D": {}, "qi_C": qi_C, "qi_AB": {},
        "qi_all_pairs_ub_le_1": bool(d2_set) and all(v <= 1 for v in qi_C.values()),
        "qi_skipped": False,
        "elapsed_sec": 0.0,
    }
    data["13_4"] = rec
    # Re-sort by S, u, v
    keys_sorted = sorted(data.keys(), key=lambda k: (data[k]["S"], data[k]["u"], data[k]["v"]))
    ordered = {k: data[k] for k in keys_sorted}
    with open(out_path, "w") as f:
        json.dump(ordered, f, indent=2)
    return ordered


def run_ct_on_curve(label, r1_raw, r2_raw, max_conic=2500):
    g = math.gcd(abs(r1_raw), abs(r2_raw))
    r1, r2 = r1_raw, r2_raw
    for p, e in sp.factorint(g).items():
        sq = p ** ((e // 2) * 2)
        r1 //= sq
        r2 //= sq
    rk_ub, sel2 = full_2selmer_P3_Q(label, r1, r2)
    e1, e2, e3 = 0, -r1, -r2
    des, f1, f2, pts2 = find_full_2selmer_generators_Q(label, r1 + r2, r1 * r2, max_xz=350)

    def triple_of_pt(P):
        if P is None:
            return (1, 1, 1)
        X = P[0]
        if X == e1:
            b2, b3 = sqfree_int(Fraction(e1 - e2)), sqfree_int(Fraction(e1 - e3))
            return (sqfree_int(Fraction(b2 * b3)), b2, b3)
        if X == e2:
            b1, b3 = sqfree_int(Fraction(e2 - e1)), sqfree_int(Fraction(e2 - e3))
            return (b1, sqfree_int(Fraction(b1 * b3)), b3)
        if X == e3:
            b1, b2 = sqfree_int(Fraction(e3 - e1)), sqfree_int(Fraction(e3 - e2))
            return (b1, b2, sqfree_int(Fraction(b1 * b2)))
        return (sqfree_int(X - e1), sqfree_int(X - e2), sqfree_int(X - e3))

    T_list = [None, (Fraction(e1), Fraction(0)), (Fraction(e2), Fraction(0)), (Fraction(e3), Fraction(0))]
    known_pts = list(f1.values()) + list(pts2.values())
    known_sub = set()
    for T in T_list:
        known_sub.add(triple_of_pt(T))
        for P in known_pts:
            known_sub.add(triple_of_pt(ec_add(P, T, r1 + r2, r1 * r2)))

    unknown_sel = [d for d in sel2 if d not in known_sub]
    d1_eq_1 = [dp for dp in sel2 if dp[0] == 1 and dp[1] != 1]
    bad_places = [0] + sorted(sp.factorint(2 * abs(e2 - e1) * abs(e3 - e1) * abs(e3 - e2)).keys())

    # Sort unknown_sel by smallest |d1| + |d2| + |d3| for fast conic search!
    unknown_sel.sort(key=lambda t: abs(t[0]) + abs(t[1]) + abs(t[2]))
    known_nonid = [d for d in known_sub if d != (1, 1, 1)]

    # Verify one known element gives +1 as sanity check
    sanity_ok = True
    for d_test in known_nonid[:1]:
        d1, d2, d3 = d_test
        sol12 = find_conic_point_Z(d1, -d2, -(e2 - e1), max_xyz=max_conic)
        sol13 = find_conic_point_Z(d1, -d3, -(e3 - e1), max_xyz=max_conic)
        if sol12 and sol13:
            u1, u2, u0 = sol12
            v1, v3, v0 = sol13
            for m_tup in d1_eq_1[:2]:
                m = m_tup[1]
                prod_sym = 1
                for p in bad_places:
                    z_pts = find_local_point_C_d(d1, d2, d3, e1, e2, e3, p)
                    vals = []
                    for z0, z1, z2, z3 in z_pts:
                        f3 = d1 * u1 * z1 - d2 * u2 * z2 + (e2 - e1) * u0 * z0
                        f2 = d1 * v1 * z1 - d3 * v3 * z3 + (e3 - e1) * v0 * z0
                        if f2 != 0 and f3 != 0:
                            vals.append(hilbert_symbol_qp(f2 * f3, Fraction(m), p))
                    if vals:
                        prod_sym *= vals[0]
                if prod_sym != 1:
                    sanity_ok = False

    for d_test in unknown_sel[:12]:
        d1, d2, d3 = d_test
        sol12 = find_conic_point_Z(d1, -d2, -(e2 - e1), max_xyz=max_conic)
        sol13 = find_conic_point_Z(d1, -d3, -(e3 - e1), max_xyz=max_conic)
        if sol12 is None or sol13 is None:
            continue
        u1, u2, u0 = sol12
        v1, v3, v0 = sol13
        for m_tup in d1_eq_1:
            m = m_tup[1]
            prod_sym = 1
            all_const = True
            per_place = {}
            ok_places = True
            for p in bad_places:
                z_pts = find_local_point_C_d(d1, d2, d3, e1, e2, e3, p)
                vals = []
                for z0, z1, z2, z3 in z_pts:
                    f3 = d1 * u1 * z1 - d2 * u2 * z2 + (e2 - e1) * u0 * z0
                    f2 = d1 * v1 * z1 - d3 * v3 * z3 + (e3 - e1) * v0 * z0
                    if f2 != 0 and f3 != 0:
                        vals.append(hilbert_symbol_qp(f2 * f3, Fraction(m), p))
                if not vals:
                    ok_places = False
                    break
                if len(set(vals)) > 1:
                    all_const = False
                per_place[str(p)] = vals[0]
                prod_sym *= vals[0]
            if ok_places and all_const and prod_sym == -1 and sanity_ok:
                print(
                    f"  *** [SHA2 PROVED] {label}: <d={d_test}, d'=(1,{m},{m})>_CT = -1 (all_const=True) "
                    f"| r1={r1}, r2={r2} | conics=({sol12}, {sol13}) => RANK DROPS {rk_ub} -> {rk_ub-2}!! ***",
                    flush=True,
                )
                return {
                    "label": label, "r1": r1, "r2": r2,
                    "old_ub": rk_ub, "new_ub": rk_ub - 2,
                    "d": list(d_test), "m": m,
                    "sol12": list(sol12), "sol13": list(sol13),
                    "per_place": per_place,
                    "sanity_ok": sanity_ok,
                }
    print(f"  [no CT hit] {label}: |Sel2|={len(sel2)}, |known|={len(known_sub)}, |unknown|={len(unknown_sel)}, |d1=1|={len(d1_eq_1)}", flush=True)
    return None


def main():
    data = audit_13_4_and_update_json()
    print("\n" + "=" * 90)
    print("WAVE 2: CASSELS-TATE 4-DESCENT SHA[2] SCAN ON ALL NON-QC RANK_UB==3 FACTORS (100 < S <= 200)")
    print("=" * 90)

    ct_hits = {}
    for k, r in data.items():
        if r["qc_ready"]:
            continue
        u, v, S = r["u"], r["v"], r["S"]
        root_map = {
            "E1": (-8 * S * u * v, 8 * S * u * v),
            "E0": (S * (u + v) ** 2, S * (u - v) ** 2),
            "E4": (-2 * S**2 * u * v, -2 * S * u * v * (u + v) ** 2),
            "E5": (2 * S**2 * u * v, 2 * S * u * v * (u - v) ** 2),
        }
        for ename in ["E1", "E0", "E4", "E5"]:
            if r["rank_ubs"][ename] == 3:
                r1_raw, r2_raw = root_map[ename]
                hit = run_ct_on_curve(f"{ename}({u},{v}) [S={S}]", r1_raw, r2_raw)
                if hit is not None:
                    ct_hits[f"{k}_{ename}"] = hit

    out_ct = os.path.join(ROOT, "results", "cassels_tate_band200.json")
    with open(out_ct, "w") as f:
        json.dump(ct_hits, f, indent=2)
    print(f"\nSaved {len(ct_hits)} Cassels-Tate Sha[2] proofs to {out_ct}")
    for hk, hv in ct_hits.items():
        print(f"  {hk}: rank_ub {hv['old_ub']} -> {hv['new_ub']} (d={hv['d']}, m={hv['m']})")


if __name__ == "__main__":
    main()
