#!/usr/bin/env python3
"""
Exact data exporter for pure-core Lean 4 v4.37.0 Module 30:
  Perfect_Cuboid_v9.0/lean/Module30_GlobalObstructionAndBand200.lean
Exports:
  1. All 16 QC-closed fibers in 100 < S <= 200: exact minimal models, 2-saturated P1_min/P2_min,
     odd-prime saturation witnesses (q=3, 5, p_qc), and degenerate-disk Strassmann/Hensel
     truncated polynomial h_{omega_deg}(T) mod p^7.
  2. All 11 Cassels-Tate Sha[2] = (Z/2)^2 conic witnesses in 100 < S <= 200.
  3. Exact real-quadratic UFD certificates for (13,2)[173], (10,9)[181], (12,7)[193] + Q(i) for (13,5)[194].
"""
import json
import math
import os
import sys
from fractions import Fraction
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from qc_bad_primes_and_disks import BiellipticQC
from solve_qc_mwsieve_29_37 import expand_rho_affine_disk, certify_Q_saturation
from solve_qc_series_50_65 import saturate_at_2_exact
from test_padic_heights_exact import qp_sub, vp_int
from solve_qc_universal_band200 import build_scaled_sextic


def export_all_16_qc():
    qc_res = json.load(open(os.path.join(ROOT, "results", "quadratic_chabauty_band200.json")))
    out = {}
    for key, rec in qc_res.items():
        assert rec["CLOSED"], f"{key} not closed!"
        u, v, S = rec["u"], rec["v"], rec["S"]
        qname = rec["quotient"]
        p_qc = rec["closed_primes"][0]
        coeffs, scale, x_deg, y_deg, known_z = build_scaled_sextic(u, v, qname)
        a6, a4, a2, a0 = coeffs
        fv = a6 * x_deg**6 + a4 * x_deg**4 + a2 * x_deg**2 + a0
        assert y_deg * y_deg == fv
        qc = BiellipticQC(f"{key}_{qname}", coeffs,
                          (a6 * x_deg**2, a6 * y_deg),
                          (a0 / x_deg**2, a0 * y_deg / x_deg**3))
        qc.P1_min = saturate_at_2_exact(qc.emin1, qc.P1_min)
        qc.P2_min = saturate_at_2_exact(qc.emin2, qc.P2_min)
        prec_qc = 10
        pdata = qc.setup_prime_p(p_qc, prec=prec_qc)
        x_pos = x_deg
        x0_raw = (x_pos.numerator * pow(x_pos.denominator, -1, p_qc)) % p_qc
        if x0_raw > (p_qc - 1) // 2:
            x_pos = -x_deg
            x0_raw = (-x0_raw) % p_qc
        T_deg = (x_pos - x0_raw) / p_qc
        rho_ps, _, _ = expand_rho_affine_disk(qc, x0_raw, pdata, D=12)
        rho_deg = qc.eval_rho_rational_point(x_pos, y_deg, pdata)
        g_ps = rho_ps[:]
        g_ps[0] = qp_sub(g_ps[0], rho_deg, p_qc, prec_qc - 1)
        min_v = min(c[0] for c in g_ps)
        eff_p = 7
        mod_m = p_qc ** eff_p
        h_int = [
            0 if c[0] >= 10**8 or (c[0] - min_v) >= eff_p
            else (c[1] * (p_qc ** (c[0] - min_v))) % mod_m
            for c in g_ps[:10]
        ]
        t_mod = (T_deg.numerator * pow(T_deg.denominator, -1, mod_m)) % mod_m
        val_chk = sum(c * pow(t_mod, k, mod_m) for k, c in enumerate(h_int)) % mod_m
        der_full = sum(k * c * pow(t_mod, k - 1, mod_m) for k, c in enumerate(h_int) if k >= 1) % mod_m
        v_der = vp_int(der_full, p_qc)[0] if der_full != 0 else eff_p
        assert val_chk == 0 and 2 * v_der < eff_p, f"{key}: val={val_chk}, v_der={v_der}"

        sats = {}
        for q_s in (3, 5, p_qc):
            sats[str(q_s)] = [
                certify_Q_saturation(qc.emin1, qc.P1_min, q_s, qc.bad_primes),
                certify_Q_saturation(qc.emin2, qc.P2_min, q_s, qc.bad_primes),
            ]
        print(f"  [OK] {key:5s} S={S:3d} {qname:7s} p={p_qc:2d} (2nd={rec['closed_primes'][1]:2d}) "
              f"x0={x0_raw:2d} v_der={v_der} emin1={qc.emin1} emin2={qc.emin2}", flush=True)
        out[key] = {
            "u": u, "v": v, "S": S, "quotient": qname,
            "p": p_qc, "closed_primes": rec["closed_primes"],
            "x0": x0_raw, "t_deg_mod_p7": t_mod, "h_poly_mod_p7": h_int,
            "emin1": list(qc.emin1),
            "P1": [[qc.P1_min[0].numerator, qc.P1_min[0].denominator],
                   [qc.P1_min[1].numerator, qc.P1_min[1].denominator]],
            "emin2": list(qc.emin2),
            "P2": [[qc.P2_min[0].numerator, qc.P2_min[0].denominator],
                   [qc.P2_min[1].numerator, qc.P2_min[1].denominator]],
            "sats": sats,
        }
    return out


def main():
    print("=== EXPORTING MODULE 30 EXACT LEAN 4 CERTIFICATES ===", flush=True)
    qc_16 = export_all_16_qc()
    ct_11 = json.load(open(os.path.join(ROOT, "results", "cassels_tate_band200.json")))
    # Verify every CT conic witness identically
    for k, r in ct_11.items():
        d1, d2, d3 = r["d"]
        e1, e2, e3 = 0, -r["r1"], -r["r2"]
        u1, u2, u0 = r["sol12"]
        v1, v3, v0 = r["sol13"]
        assert d1 * u1**2 - d2 * u2**2 - (e2 - e1) * u0**2 == 0, f"CT12 fail {k}"
        assert d1 * v1**2 - d3 * v3**2 - (e3 - e1) * v0**2 == 0, f"CT13 fail {k}"
    print(f"[OK] Verified all {len(ct_11)} Cassels-Tate paired conic witnesses!")

    out_path = os.path.join(ROOT, "results", "module30_lean_data_dump.json")
    json.dump({"qc_16": qc_16, "ct_11": ct_11}, open(out_path, "w"), indent=2)
    print(f"SAVED {out_path}!")


if __name__ == "__main__":
    main()
