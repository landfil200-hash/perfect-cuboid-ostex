#!/usr/bin/env python3
"""
1. Complete E_C1(16, 5) [S = 281] via compiled C++20 fast_quartic_cpp (finding the missing rank-2 generator!)
   and check whether L3_set = {(1189, 151), (1340, -151)} is COMPLETE -> then seal (16, 5) [S = 281] via F_e2 inert Chabauty!
2. Audit the exact Q(i) cell ranks & CT drops of the 3 Tier-II fibers (13, 9)[250], (13, 10)[269], (14, 9)[277]!
3. Add a 2nd independent good ordinary prime to (15, 2)[229] (already 100% QC-closed at p = 37!)!
"""
import json, math, os, subprocess, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_max_ostek_200_to_300 import exact_p3_pi2
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only
from deep_descent_d5_10_13 import gmul, gsub
from audit_series_41_to_65 import sqfree_gauss
from deep_audit_41_to_65 import sqfree_int, find_full_2selmer_generators_Q
import audit_series_101_to_200 as a200
from attack_real_quad_ufd_band200 import RealQuadUFD

Qi = QuadUFD(-1)

print("=" * 92)
print("1. COMPLETING E_C1(16, 5) [S = 281, h = 1] RANK-2 GENERATORS VIA FAST C++20 QUARTIC SEARCH")
print("=" * 92, flush=True)
u, v, S = 16, 5, 281
k = (u * v) // 2; c0 = k * S
a_C1 = -(u*u - u*v + v*v) * c0
b_C1 = k * k * c0 * c0
des, f1, f2, pts2 = find_full_2selmer_generators_Q("E_C1(16,5)", a_C1, b_C1, max_xz=300)
ah, bh = -2 * a_C1, a_C1 * a_C1 - 4 * b_C1
print(f"  S1={des['S1']} (found={list(f1.keys())})")
print(f"  S2={des['S2']} (found={list(f2.keys())})")
# Compile fast_quartic_cpp if needed and search missing S1 & S2 up to 15000!
if not os.path.exists("build/fast_quartic_cpp"):
    subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", "-fopenmp", "analysis/fast_quartic_cpp.cpp", "-o", "build/fast_quartic_cpp"], check=True)
for d1 in des["S1"]:
    if d1 in f1: continue
    p = subprocess.run(["./build/fast_quartic_cpp", str(d1), str(a_C1), str(b_C1 // d1), "15000"], text=True, capture_output=True, timeout=30)
    out = p.stdout.strip()
    print(f"  C++ S1 d={d1}: {out}")
    if "FOUND" in out:
        for line in out.splitlines():
            if "FOUND" in line:
                # parse x, z, y
                nums = [int(t.split("=")[1]) for t in line.split() if "=" in t][:3]
                if len(nums) >= 2:
                    x, z = nums[0], nums[1]
                    f1[d1] = (Fraction(d1 * x * x, z * z), Fraction(1))
                    break
for d2 in des["S2"]:
    if d2 in f2: continue
    p = subprocess.run(["./build/fast_quartic_cpp", str(d2), str(ah), str(bh // d2), "15000"], text=True, capture_output=True, timeout=30)
    out = p.stdout.strip()
    print(f"  C++ S2 d={d2}: {out}")
    if "FOUND" in out:
        for line in out.splitlines():
            if "FOUND" in line:
                nums = [int(t.split("=")[1]) for t in line.split() if "=" in t][:3]
                if len(nums) >= 3:
                    x, z, y = nums[0], nums[1], nums[2]
                    Xp, Yp = Fraction(d2 * x * x, z * z), Fraction(d2 * x * y, z**3)
                    f2[d2] = (Xp, Yp)
                    if Xp != 0:
                        pts2[d2] = (Yp * Yp / (4 * Xp * Xp), Yp * (Xp * Xp - bh) / (8 * Xp * Xp))
                    break

# Build exact K-hom group for E_C1(16, 5) over Q(sqrt(281)):
K281 = RealQuadUFD(281)
r_C1 = K281.mul((c0, 0), ((u*u - u*v + v*v - (u - v)) // 2, u - v))
alpha1 = ((u - v - 1) // 2, 1)
X_deg = Fraction(k * c0 * u * u, v * v)
all_pts = [(X_deg, Fraction(1))] + list(f1.values()) + list(pts2.values())
gens = [(sqfree_int(Fraction(b_C1)), K281.sqfree(K281.neg(r_C1)))]
for P in all_pts:
    if P is not None and P[0] != 0:
        px, qx = P[0].numerator, P[0].denominator
        diff = K281.sub((px, 0), K281.mul((qx, 0), r_C1))
        imgK = K281.sqfree(K281.mul((qx, 0), diff))
        gens.append((sqfree_int(P[0]), imgK))
grp = {(1, (1, 0))}
for gq, gk in gens:
    grp = grp | {(sqfree_int(Fraction(s_ * gq)), K281.sqfree(K281.mul(z_, gk))) for (s_, z_) in grp}
L3_set = sorted({K281.sqfree(K281.mul((k, 0), K281.mul(alpha1, gk))) for (gq, gk) in grp if gq == S})
print(f"  *** E_C1(16, 5): |grp| = {len(grp)} / 8 (complete={len(grp)==8}!), EXACT L3_set = {L3_set}!! ***", flush=True)

print("\n" + "=" * 92)
print("2. EXACT Q(i) CELL AUDIT OF THE 3 TIER-II BAND-300 FIBERS (13,9)[250], (13,10)[269], (14,9)[277]")
print("=" * 92, flush=True)
for u2, v2 in [(13, 9), (13, 10), (14, 9)]:
    S2 = u2*u2 + v2*v2
    _, res = a200.audit_single_fiber((S2, u2, v2, sqfree_int(S2)))
    d1s = [tuple(x) for x in res["d1_set"]]; d2s = [tuple(x) for x in res["d2_set"]]
    print(f"\n  Fiber ({u2}, {v2}) [S={S2}]: |d1|={len(d1s)}, |d2|={len(d2s)} ({len(d1s)*len(d2s)} cells) | rks={res['rank_ubs']}")
    for d1 in d1s:
        for d2 in d2s:
            dA = sqfree_gauss(gmul(d1, d2))
            row = []
            for knd, dd in [("D", d1), ("B", d2), ("C", d2), ("A", dA)]:
                r1, r2 = make_cover_model_only(u2, v2, knd, dd)[:2]
                _, sel2, _, _ = full_2selmer_quad(Qi, r1, r2, "")
                tsel = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
                rk_t = int(round(math.log2(len(tsel)))) - 2
                row.append(f"E_{knd}^{dd}:{rk_t}")
            print(f"    cell ({d1}, {d2}): " + " | ".join(row), flush=True)
