#!/usr/bin/env python3
"""
FINAL 4-FIBER CLEANUP PROBE FOR 100% (23 / 23) OF BAND 200 < S <= 300:
  1. (13, 10) [S = 269, h = 1]: check RealQuadUFD(269) 3-center_ub on TRUE_rootno_K = -1 covers F_e1, F_e2, F_f1, F_f2
     + check Q-CT (3 -> 1) on E_5(13, 10)!! (NOTE: E_1(13,10) ALREADY = 1 => if E_5 drops 3->1, INSTANT TIER I QC!!)
  2. (15, 7) [S = 274, h = 4]: check Q-CT (3 -> 1) on E_5(15, 7) + exact E_4/E_5 rank & generators!
  3. (14, 9) [S = 277]: check the 2 extra Q(i) cells on col d2=(0, 115) from P2 of E_1(14, 9) (d1 = (0, 1) & (0, 1939))!
  4. (13, 9) [S = 250, RANK 10]: check exact d2_set convention in audit_series_101_to_200 and TrueSel^2 of E_B^(0,11) & E_B^(143,0)!
"""
import math, subprocess, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from attack_real_quad_ufd_band200 import RealQuadUFD
from certify_real_quad_ufd_chabauty import RealQuadChabauty
from audit_max_ostek_200_to_300 import exact_p3_pi2
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only
from deep_descent_d5_10_13 import gmul, gsub
from audit_series_41_to_65 import sqfree_gauss
from attack_band300_deep_ct import GP_SYMP_QI, extract_F2_basis_Qi
from crack_16_1_and_15_7_fixed_ct import GP_FIXED_FUNCS

Qi = QuadUFD(-1)

print("=== 1. (13, 10) [S=269, h=1] TRUE_rootno_K = -1 COVERS F_e1, F_e2, F_f1, F_f2 OVER Q(sqrt(269)) ===")
K269 = RealQuadUFD(269)
# Exact (R1, R2) from audit_true_real_quad_band300.py:
for nm, R1, R2 in [
    ("F_e1", (835245, 185610), (-681915, 0)),
    ("F_e2", (-1020855, 185610), (-1702770, 185610)),
    ("F_f1", (1447758, 241293), (1972308, 241293)),
    ("F_f2", (-1689051, 241293), (524550, 0)),
]:
    ub, ubs = K269.three_center_ub(R1, R2)
    print(f"  (13,10) {nm}: 3-center UBs = {ubs} => min_ub = {ub}!!", flush=True)

print("\n=== 2. EXACT PARI/GP Q-CT (3 -> 1?) ON E_5(13, 10) AND E_5(15, 7) (TRUE MODELS!) ===")
gp_e5 = r"""
{
  /* True E5 from audit_series_101_to_200: Y^2 = X*(X + 2*S^2*u*v)*(X + 2*S*u*v*(u-v)^2) */
  for(i=1, 2,
    my(uv = [[13,10],[15,7]][i], u=uv[1], v=uv[2], S=u^2+v^2);
    my(a = 2*S^2*u*v + 2*S*u*v*(u-v)^2, b = 4*S^3*u^2*v^2*(u-v)^2);
    my(E = ellinit([0, a, 0, b, 0]));
    print("  E5(", u, ",", v, ") ellrank(3) = ", ellrank(E, 3));
  );
}
quit;
"""
p_e5 = subprocess.run(["gp", "-q", "-s", "256M"], input=gp_e5, text=True, capture_output=True, timeout=90)
print(p_e5.stdout.strip(), flush=True)

print("\n=== 3. (14, 9) [S=277] EXTRA 2 CELLS FROM E1 P2 (d1 = (0, 1) & (0, 1939) ON COL d2 = (0, 115)) ===")
calls = []
for u, v, kind, d in [
    (14, 9, "A", (115, 0)),     # d1=(0,1), d2=(0,115) -> dA=115
    (14, 9, "A", (222985, 0)),  # d1=(0,1939), d2=(0,115) -> dA=222985
    (14, 9, "D", (0, 1)),
    (14, 9, "D", (0, 1939)),
    (13, 9, "B", (0, 11)),      # check TrueSel^2 of (13, 9) E_B^(0, 11) and E_B^(143, 0)!
    (13, 9, "B", (143, 0)),
]:
    r1, r2 = make_cover_model_only(u, v, kind, d)[:2]
    _, sel2, _, _ = full_2selmer_quad(Qi, r1, r2, "")
    tsel = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
    basis = extract_F2_basis_Qi(tsel, r1, r2)
    print(f"  ({u},{v}) E_{kind}^{d}: TrueSel2 rk = {len(basis)}", flush=True)
    if len(basis) >= 2 and len(basis) <= 4:
        b_gp = "[" + ",".join(f"[[{b[0][0]},{b[0][1]}],[{b[1][0]},{b[1][1]}],[{b[2][0]},{b[2][1]}]]" for b in basis) + "]"
        calls.append(f'  symp_rank_Qi("({u},{v}) E_{kind}^{d} (rk={len(basis)})", {r1[0]}, {r1[1]}, {r2[0]}, {r2[1]}, {b_gp});')
if calls:
    gp_qi = GP_SYMP_QI + "\n" + GP_FIXED_FUNCS + "\n{\n" + "\n".join(calls) + "\n}\nquit;\n"
    p_qi = subprocess.run(["gp", "-q", "-s", "256M"], input=gp_qi, text=True, capture_output=True, timeout=180)
    print(p_qi.stdout.strip(), flush=True)
