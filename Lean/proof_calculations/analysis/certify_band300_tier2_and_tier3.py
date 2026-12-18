#!/usr/bin/env python3
"""
1. Check (16, 1) [S=257] Cell 8: verify why b[5] on E_D^(1,0) & b[4] on E_C^(255,0) hit [0,2,[]],
   using Python exact_p3_pi2 witness directly -> check if symplectic rank is 4 (5 -> 1!!)!
2. Check (16, 5) [S=281, h=1] over Q(sqrt(281)) (all-primes P^3 Sel^2 + 6-way CT on F_f2 & F_e2)!
3. Audit exact Q(i) cells of the 3 Tier-II fibers (13, 9)[250], (13, 10)[269], (14, 9)[277] to see
   how many cells are rank 0 vs rank 1!
"""
import math, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_max_ostek_200_to_300 import exact_p3_pi2, _is_sq2, pows2
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only
from deep_descent_d5_10_13 import gmul, gsub, gadd, gnorm
from audit_series_41_to_65 import sqfree_gauss
from deep_audit_41_to_65 import sqfree_int
from attack_band300_deep_ct import extract_F2_basis_Qi
import audit_series_101_to_200 as a200

Qi = QuadUFD(-1)

# 1. Check (16, 1) Cell 8 basis[3]/[4] with ALL 4 torsion translates in Python exact_p3_pi2!
print("=" * 90)
print("1. CHECKING (16, 1) CELL 8 E_D^(1, 0) AND E_C^(255, 0) TORSION TRANSLATES AT p = 2")
print("=" * 90, flush=True)
for kind, d in [("D", (1, 0)), ("C", (255, 0))]:
    r1, r2 = make_cover_model_only(16, 1, kind, d)[:2]
    _, sel2, _, _ = full_2selmer_quad(Qi, r1, r2, f"(16,1) E_{kind}^{d}")
    tsel = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
    basis = extract_F2_basis_Qi(tsel, r1, r2)
    print(f"  (16,1) E_{kind}^{d}: r1={r1}, r2={r2}, |tsel|={len(tsel)}")
    for idx, b in enumerate(basis, 1):
        v0 = Qi.val(b[0], (1,1)); v1 = Qi.val(b[1], (1,1)); v2 = Qi.val(b[2], (1,1))
        print(f"    b[{idx}] = {b}  (v_{{1+i}} = {(v0, v1, v2)})")

# 2. Check (16, 5) [S = 281, h = 1] over Q(sqrt(281)): exact ALL-PRIMES TRUE Sel^2 + 6-way CT on F_f2 & F_e2!
print("\n" + "=" * 90)
print("2. EXACT ALL-PRIMES TRUE Sel^2 & 6-WAY CT ON (16, 5) [S = 281, h = 1] OVER Q(sqrt(281))")
print("=" * 90, flush=True)
# Reuse ct_6way_11_8_K185.py GP engine generalized to y^2 - y - 70 (D = 281)!!
from ct_6way_11_8_K185 import GP_CT_TRUE_185
gp281_code = (GP_CT_TRUE_185
              .replace("y^2 - y - 46", "y^2 - y - 70")
              .replace("y2^2 - y2 - 46", "y2^2 - y2 - 70")
              .replace("yp^2 - yp - 46", "yp^2 - yp - 70")
              .replace("k^2 - k - 46", "k^2 - k - 70")
              .replace("sqrt(185)", "sqrt(281)"))
gp281_run = gp281_code + """
{
  /* F_f2: R1 = 415430400*y - 3531158400, R2 = 247280000 (div by 40^2 = 1600 -> 259644*y - 2206974, 154550)! */
  attack_11_8_curve("(16,5) F_f2", -2206974, 259644, 154550, 0);
  /* F_e2: R1 = 129822000*y - 389466000, R2 = 129822000*y - 1180762000 (div by 40^2 = 1600 -> 81138.75? div by 20^2=400)! */
  attack_11_8_curve("(16,5) F_e2", -973665, 324555, -2951905, 324555);
}
quit;
"""
p281 = subprocess.run(["gp", "-q", "-s", "256M"], input=gp281_run, text=True, capture_output=True, timeout=180)
print(p281.stdout.strip())
if p281.stderr.strip(): print("STDERR:", p281.stderr[:300])

# 3. Audit exact Q(i) cells of the 3 Tier-II fibers (13, 9)[250], (13, 10)[269], (14, 9)[277]:
print("\n" + "=" * 90)
print("3. AUDITING Q(i) CELLS OF THE 3 TIER-II BAND-300 FIBERS (13,9)[250], (13,10)[269], (14,9)[277]")
print("=" * 90, flush=True)
for u, v in [(13, 9), (13, 10), (14, 9)]:
    S = u*u + v*v
    _, res = a200.audit_single_fiber((S, u, v, sqfree_int(S)))
    d1s = [tuple(x) for x in res["d1_set"]]; d2s = [tuple(x) for x in res["d2_set"]]
    print(f"\n  Fiber ({u}, {v}) [S={S}]: E1f={res['E1_full']}, E2f={res['E2_full']}, |d1|={len(d1s)}, |d2|={len(d2s)}")
    for d1 in d1s:
        for d2 in d2s:
            dA = sqfree_gauss(gmul(d1, d2))
            row = []
            for knd, dd in [("D", d1), ("B", d2), ("C", d2), ("A", dA)]:
                r1, r2 = make_cover_model_only(u, v, knd, dd)[:2]
                _, sel2, _, _ = full_2selmer_quad(Qi, r1, r2, "")
                tsel = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
                rk_t = int(round(math.log2(len(tsel)))) - 2
                row.append(f"E_{knd}^{dd}:{rk_t}")
            print(f"    cell ({d1}, {d2}): " + " | ".join(row), flush=True)
