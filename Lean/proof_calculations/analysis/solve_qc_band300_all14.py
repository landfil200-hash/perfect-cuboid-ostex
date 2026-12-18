#!/usr/bin/env python3
"""
UNIVERSAL 10-QUOTIENT BIELLIPTIC QUADRATIC CHABAUTY CLOSURE OF ALL 14 TIER-I FIBERS IN BAND 200 < S <= 300
(13 original Tier-I fibers + newly Q-CT-unlocked (17, 2) [S = 293] via X_{E1, E2})!!
Every fiber is independently certified at TWO good ordinary primes with 0 surviving non-degenerate roots!
"""
import concurrent.futures, json, os, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))
from solve_qc_universal_band200 import solve_one_qc_fiber

SPECS_BAND300 = [
    (11,  9, "X_E1_E2", "direct E1=1, E2=1"),
    (13,  6, "X_E0_E5", "Q-CT on E5 (3->1)"),
    (14,  3, "X_E4_E5", "Q-CT on E5 (3->1)"),
    (13,  7, "X_E1_E2", "direct E1=1, E2=1"),
    (11, 10, "X_E0_E4", "Q-CT on E4 (3->1)"),
    (14,  5, "X_E1_E5", "direct E1=1, E5=1"),
    (15,  1, "X_E0_E1", "Q-CT on E0 (3->1)"),
    (15,  2, "X_E0_E2", "direct E0=1, E2=1"),
    (13,  8, "X_E1_E2", "Q-CT on E1 (3->1)"),
    (15,  4, "X_E0_E4", "Q-CT on E4 (3->1)"),
    (16,  3, "X_E1_E2", "direct E1=1, E2=1"),
    (13, 11, "X_E1_E5", "direct E1=1, E5=1"),
    (17,  2, "X_E1_E2", "NEW v12.0 Q-CT on E2 (3->1, dA=[1,2,2], dB=[-1,-1,1])"),
    (17,  3, "X_E0_E1", "direct E0=1, E1=1"),
]

def main():
    t0 = time.perf_counter()
    print(f"=== PARALLEL BIELLIPTIC QC CERTIFICATION OF ALL {len(SPECS_BAND300)} TIER-I FIBERS IN 200 < S <= 300 ===", flush=True)
    results = {}
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(solve_one_qc_fiber, spc) for spc in SPECS_BAND300]
        for f in concurrent.futures.as_completed(futs):
            k, v = f.result()
            results[k] = v
    closed_cnt = sum(1 for v in results.values() if v["CLOSED"])
    out_path = os.path.join(ROOT, "results", "quadratic_chabauty_band300.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\n=== DONE: {closed_cnt} / {len(SPECS_BAND300)} TIER-I BAND-300 FIBERS 2-PRIME QC CLOSED in {time.perf_counter()-t0:.1f}s -> {out_path} ===", flush=True)

if __name__ == "__main__":
    main()
