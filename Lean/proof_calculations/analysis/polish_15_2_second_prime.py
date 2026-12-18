#!/usr/bin/env python3
"""
Add a 2nd independent good ordinary prime (e.g. p = 29 or p = 41 with M = [2,2,3,5,7,p] or [2,2,3,5,p,p])
to (15, 2) [S = 229] (already 100% QC-closed at p = 37!) and update results/quadratic_chabauty_band300.json
so ALL 14 / 14 Tier-I band-300 fibers are 2-prime certified!
"""
import json, os, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))
import solve_qc_universal_band200 as u200
import solve_qc_series_50_65 as sqc
from solve_qc_universal_band200 import BiellipticQC

def main():
    sqc.build_mw_sieve_via_Cuv = u200.build_mw_sieve_universal
    u, v, qkind = 15, 2, "X_E0_E2"
    S = u*u + v*v
    coeffs, scale_div, z_deg, y_deg, known_z = u200.build_scaled_sextic(u, v, qkind)
    a6, a4, a2, a0 = coeffs
    qc = BiellipticQC(
        f"{qkind}({u},{v}) [S={S}]", coeffs,
        (a6 * z_deg**2, a6 * y_deg),
        (a0 / z_deg**2, a0 * y_deg / z_deg**3),
    )
    ps_all = sqc.find_ordinary_primes_for_qc(qc, 14)
    ps = [p for p in ps_all if (2 * S * u * v * scale_div) % p != 0 and p != 37]
    print(f"Candidate 2nd ordinary primes for (15, 2) [S=229]: {ps}", flush=True)
    with open(os.path.join(ROOT, "results", "quadratic_chabauty_band300.json")) as f:
        data = json.load(f)
    entry = data["15_2"]
    for p_use in ps:
        # Use [2, 2, 3, 5, 7, p_use] (and p_use^2 if p_use <= 43) for stronger MW sieve!
        m_fac = [2, 2, 3, 5, 7, p_use, p_use] if p_use <= 43 else [2, 2, 3, 5, 7, p_use]
        try:
            res = sqc.close_via_cuv_qc(
                f"Fiber (15,2) [S=229] via X_E0_E2 (p={p_use})",
                qc, u, v, f"{qkind}|scale={scale_div}", known_z, p_use,
                m_fac, prec_qc=11
            )
            if res.get("surviving_extra_roots", -1) == 0:
                entry["runs"][f"p{p_use}"] = res
                if p_use not in entry["closed_primes"]:
                    entry["closed_primes"].append(p_use)
                entry["CLOSED"] = (len(entry["closed_primes"]) >= 2)
                with open(os.path.join(ROOT, "results", "quadratic_chabauty_band300.json"), "w") as f:
                    json.dump(data, f, indent=2)
                print(f"*** BOOM!! (15, 2) [S=229] 2-PRIME QC CLOSED AT primes={entry['closed_primes']}!! ***", flush=True)
                return
        except Exception as e:
            print(f"  [p={p_use}] {str(e)[:200]}", flush=True)

if __name__ == "__main__":
    main()
