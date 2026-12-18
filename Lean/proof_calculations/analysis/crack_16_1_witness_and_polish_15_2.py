#!/usr/bin/env python3
"""
1. Polish (15, 2) [S=229] at p = 53 WITH M = [2, 2, 3, 5, 7, 53, 53] (adding p^2 = 2809 to kill the lone surviving root!)
   -> 14 / 14 Tier-I band-300 QC fibers 2-prime certified!
2. Deep probe of (16, 1) [S=257, h=3] Cell 8: print EXACT exact_p3_pi2 witness for b[5] on E_D^(1,0) & b[4] on E_C^(255,0)
   AND test pair (3, 5) on E_D^(1,0) to see if symplectic F_2-rank jumps 2 -> 4 (5 -> 1!!)!
"""
import json, math, os, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))
from audit_max_ostek_200_to_300 import exact_p3_pi2, _is_sq2, pows2
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only
from deep_descent_d5_10_13 import gmul, gadd, gnorm
from attack_band300_deep_ct import extract_F2_basis_Qi

Qi = QuadUFD(-1)

def find_pi2_witness_py(a0, a1, a2, r1, r2):
    """Find explicit (z0, w) witness in Z_2[i] for a0*z0^2 + r1*w^2 = a1*sq, a0*z0^2 + r2*w^2 = a2*sq."""
    a0a1 = gmul(a0, a1); a0a2 = gmul(a0, a2)
    a1r1 = gmul(a1, r1); a2r2 = gmul(a2, r2)
    if _is_sq2(a0a1) and _is_sq2(a0a2): return ("w=0", (1, 0), (0, 0))
    if _is_sq2(a1r1) and _is_sq2(a2r2): return ("z0=0", (0, 0), (1, 0))
    for sw in (0, 1):
        st = [((0, 0), 0)]
        while st:
            t, k = st.pop()
            t2 = gmul(t, t)
            if sw == 0:
                f1 = gadd(gmul(a0a1, t2), a1r1)
                f2 = gadd(gmul(a0a2, t2), a2r2)
                df1 = gmul((2, 0), gmul(a0a1, t)); df2 = gmul((2, 0), gmul(a0a2, t))
                vc1, vc2 = Qi.val(a0a1, (1, 1)), Qi.val(a0a2, (1, 1))
            else:
                f1 = gadd(a0a1, gmul((0, 2), gmul(a1r1, t2)))
                f2 = gadd(a0a2, gmul((0, 2), gmul(a2r2, t2)))
                df1 = gmul((0, 4), gmul(a1r1, t)); df2 = gmul((0, 4), gmul(a2r2, t))
                vc1, vc2 = 2 + Qi.val(a1r1, (1, 1)), 2 + Qi.val(a2r2, (1, 1))
            if _is_sq2(f1) and _is_sq2(f2):
                z0 = t if sw == 0 else (1, 0)
                w  = (1, 0) if sw == 0 else gmul((1, 1), t)
                return (f"sw={sw},dep={k}", z0, w)
            dead = False
            for fv, dfv, vc in ((f1, df1, vc1), (f2, df2, vc2)):
                if not _is_sq2(fv) and fv != (0, 0):
                    vf = Qi.val(fv, (1, 1))
                    vdf = 999 if dfv == (0, 0) else Qi.val(dfv, (1, 1))
                    if min(k + vdf, 2*k + vc) >= vf + 5:
                        dead = True; break
            if dead or k >= 28: continue
            pk = pows2[k]
            st.append((gadd(t, pk), k + 1)); st.append((t, k + 1))
    return None

print("=== 1. FINDING EXACT Z_2[i] WITNESS FOR (16, 1) CELL 8 E_D^(1, 0) b[5] AND E_C^(255, 0) b[4] ===", flush=True)
for kind, d in [("D", (1, 0)), ("C", (255, 0))]:
    r1, r2 = make_cover_model_only(16, 1, kind, d)[:2]
    _, sel2, _, _ = full_2selmer_quad(Qi, r1, r2, "")
    tsel = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
    basis = extract_F2_basis_Qi(tsel, r1, r2)
    print(f"  (16,1) E_{kind}^{d}: |tsel|={len(tsel)}")
    for idx, b in enumerate(basis, 1):
        w = find_pi2_witness_py(b[0], b[1], b[2], r1, r2)
        print(f"    b[{idx}] = {b} -> witness = {w}", flush=True)

print("\n=== 2. POLISHING (15, 2) [S=229] AT p = 53 WITH M = [2, 2, 3, 5, 7, 53, 53] ===", flush=True)
import solve_qc_universal_band200 as u200
import solve_qc_series_50_65 as sqc
from solve_qc_universal_band200 import BiellipticQC
sqc.build_mw_sieve_via_Cuv = u200.build_mw_sieve_universal
u, v, qkind = 15, 2, "X_E0_E2"
S = 229
coeffs, scale_div, z_deg, y_deg, known_z = u200.build_scaled_sextic(u, v, qkind)
a6, a4, a2, a0 = coeffs
qc = BiellipticQC(f"{qkind}(15,2) [S=229]", coeffs, (a6*z_deg**2, a6*y_deg), (a0/z_deg**2, a0*y_deg/z_deg**3))
res53 = sqc.close_via_cuv_qc("Fiber (15,2) [S=229] via X_E0_E2 (p=53)", qc, 15, 2, f"{qkind}|scale={scale_div}",
                             known_z, 53, [2, 2, 3, 5, 7, 53, 53], prec_qc=11)
if res53.get("surviving_extra_roots", -1) == 0:
    with open(os.path.join(ROOT, "results", "quadratic_chabauty_band300.json")) as f: data = json.load(f)
    data["15_2"]["runs"]["p53"] = res53
    if 53 not in data["15_2"]["closed_primes"]: data["15_2"]["closed_primes"].append(53)
    data["15_2"]["CLOSED"] = True
    with open(os.path.join(ROOT, "results", "quadratic_chabauty_band300.json"), "w") as f: json.dump(data, f, indent=2)
    print("*** BOOM!! (15, 2) [S=229] NOW 2-PRIME QC CLOSED AT primes=[37, 53] => 14 / 14 = 100% 2-PRIME!! ***", flush=True)
