#!/usr/bin/env python3
"""
CRACKING (13, 10) [S = 269, h = 1] OVER Q(i)!!
  1. E_1(13, 10) ALREADY proved exact Q-rank = 1 (6-way Q-CT: 3 -> 1, dA=[1,65,65], dB=[65,5,13])
     => COMPLETE d1_set = {(13, 0), (1345, 0)} (ONLY 2 ROWS!).
  2. Pull exact rank-2 basis of E_2(13, 10) via PARI/GP ellrank => COMPLETE d2_set!
  3. Run fixed symplectic Q(i)-CT on ALL E_B, E_C, E_A covers across every cell of (13, 10)!
"""
import math, subprocess, sys, time
from fractions import Fraction

sys.path.insert(0, "analysis")
from audit_max_ostek_200_to_300 import exact_p3_pi2
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only
from deep_descent_d5_10_13 import gmul, gsub
from audit_series_41_to_65 import sqfree_gauss
from attack_band300_deep_ct import GP_SYMP_QI, extract_F2_basis_Qi
from crack_16_1_and_15_7_fixed_ct import GP_FIXED_FUNCS
from seal_13_9_and_14_9_Qi_100pct import exact_Qi_dset_from_gens

Qi = QuadUFD(-1)

# 1. Exact rank-2 basis of E_2(13, 10) via PARI/GP:
gp_e2 = """
{
  E2 = ellinit([0, -16*13^2*10^2, 0, (4*269*13*10)^2, 0]);
  print("E2(13,10) = ", ellrank(E2, 2));
}
quit;
"""
p_e2 = subprocess.run(["gp", "-q", "-s", "256M"], input=gp_e2, text=True, capture_output=True, timeout=60)
print(p_e2.stdout.strip(), flush=True)

# 2. Run symplectic Q(i)-CT on ALL E_B, E_C, E_A covers for d1 in {(13,0),(1345,0)}, d2 in {(345,0),(897,0)} (+ any extra d2)!
# Also check exact d2_set from E_2(13,10) gens!
import re
m = re.search(r"\[\[(.*?)\]\]", p_e2.stdout)
pts = []
if m:
    # parse [[x1,y1],[x2,y2]]
    s = p_e2.stdout.split(", [[", 1)[1].rsplit("]]", 1)[0]
    for pair in s.split("], ["):
        xs, ys = pair.strip("[] ").split(", ")
        pts.append((Fraction(xs.strip("[] ")), Fraction(ys.strip("[] "))))
    gsz, raw_d2 = exact_Qi_dset_from_gens(13, 10, "E2", pts)
    print(f"  E2(13,10) |grp|={gsz}/8 | raw_d2 ({len(raw_d2)}) = {raw_d2}", flush=True)

# Match a200 d2_set for (13, 10): we know (345, 0) and (897, 0) are in d2_set; check if |raw_d2| == 2 or 4!
d1s = [(13, 0), (1345, 0)]
d2s = [(345, 0), (897, 0)]
# If raw_d2 has 4 elements, find the ratio between raw_d2[0] and (345, 0) to recover all 4!
if len(raw_d2) == 4:
    # Match via ratio with X_Pu = 4*S*u^2:
    # Check which element of raw_d2 gives (345, 0) -> ratio = sqfree_gauss(raw * (345, 0))
    # Even simpler: multiply (345, 0) by sqfree_gauss(raw_d2[i] * raw_d2[0])!
    d2s = sorted({sqfree_gauss(gmul((345, 0), gmul(r, raw_d2[0]))) for r in raw_d2})
    print(f"  COMPLETE 4-element d2_set for (13,10): {d2s}", flush=True)

seen = set(); calls = []
for d2 in d2s:
    for kind, d in [("B", d2), ("C", d2)]:
        if (kind, d) in seen: continue
        seen.add((kind, d))
        r1, r2 = make_cover_model_only(13, 10, kind, d)[:2]
        _, sel2, _, _ = full_2selmer_quad(Qi, r1, r2, "")
        tsel = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
        basis = extract_F2_basis_Qi(tsel, r1, r2)
        print(f"  (13,10) E_{kind}^{d}: TrueSel2 rk = {len(basis)}", flush=True)
        if 2 <= len(basis) <= 6:
            b_gp = "[" + ",".join(f"[[{b[0][0]},{b[0][1]}],[{b[1][0]},{b[1][1]}],[{b[2][0]},{b[2][1]}]]" for b in basis) + "]"
            calls.append(f'  symp_rank_Qi("(13,10) E_{kind}^{d} (rk={len(basis)})", {r1[0]}, {r1[1]}, {r2[0]}, {r2[1]}, {b_gp});')
    for d1 in d1s:
        dA = sqfree_gauss(gmul(d1, d2))
        if ("A", dA) in seen: continue
        seen.add(("A", dA))
        r1, r2 = make_cover_model_only(13, 10, "A", dA)[:2]
        _, sel2, _, _ = full_2selmer_quad(Qi, r1, r2, "")
        tsel = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
        basis = extract_F2_basis_Qi(tsel, r1, r2)
        print(f"  (13,10) E_A^{dA} [({d1},{d2})]: TrueSel2 rk = {len(basis)}", flush=True)
        if 2 <= len(basis) <= 6:
            b_gp = "[" + ",".join(f"[[{b[0][0]},{b[0][1]}],[{b[1][0]},{b[1][1]}],[{b[2][0]},{b[2][1]}]]" for b in basis) + "]"
            calls.append(f'  symp_rank_Qi("(13,10) E_A^{dA} (rk={len(basis)})", {r1[0]}, {r1[1]}, {r2[0]}, {r2[1]}, {b_gp});')

gp = GP_SYMP_QI + "\n" + GP_FIXED_FUNCS + "\n{\n" + "\n".join(calls) + "\n}\nquit;\n"
p = subprocess.run(["gp", "-q", "-s", "256M"], input=gp, text=True, capture_output=True, timeout=240)
print(p.stdout.strip(), flush=True)
if p.stderr.strip(): print("STDERR:", p.stderr[:300])
