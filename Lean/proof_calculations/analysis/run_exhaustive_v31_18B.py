#!/usr/bin/env python3
"""
Sharded Zero-Gap Exhaustive Odd-Edge Certification extending v8.0 (g <= 1.50e10)
to g <= 1.80e10 (+3.0 billion new odd-edge range) using sniper_cluster_v31.
Writes 8 shards + aggregated manifest + SHA-256 hashes to results/exhaustive_v31_15B_18B/.
"""
import hashlib
import json
import os
import subprocess
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
V31 = os.path.join(ROOT, "build", "sniper_cluster_v31")
OUT_DIR = os.path.join(ROOT, "results", "exhaustive_v31_15B_18B")
os.makedirs(OUT_DIR, exist_ok=True)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    bmin = 15_000_000_000
    bmax = 18_000_000_000
    n_shards = 8
    shards = []
    t0 = time.perf_counter()
    print(f"=== ZERO-GAP EXHAUSTIVE v3.1 CERTIFICATION: g in ({bmin:,}, {bmax:,}] ({n_shards} shards, 4 threads) ===", flush=True)
    for sid in range(n_shards):
        out_p = os.path.join(OUT_DIR, f"ex_v31_15B_18B_shard_{sid}_of_{n_shards}.json")
        cmd = [
            V31, "--mode", "exhaustive",
            "--bmin", str(bmin), "--bmax", str(bmax),
            "--shard-id", str(sid), "--total-shards", str(n_shards),
            "--threads", "4", "--batches", "4", "--out", out_p,
        ]
        subprocess.check_call(cmd)
        rec = json.load(open(out_p))
        assert rec["status"] == "completed", f"Shard {sid} incomplete: {rec['status']}"
        assert rec["segments_completed"] == rec["segments_assigned"]
        rec["sha256"] = sha256_file(out_p)
        shards.append(rec)
        print(f"[SHARD {sid}/{n_shards} DONE] {rec['elapsed_seconds']:.1f}s | odd_x={rec['odd_edges_scanned']:,} "
              f"| pairs_pass={rec['leg_pairs_passing']:,} | PERFECT={rec['perfect_cuboids_found']} | sha256={rec['sha256'][:16]}...", flush=True)

    dt = time.perf_counter() - t0
    tot_segs = sum(s["segments_completed"] for s in shards)
    assert tot_segs == shards[0]["total_segments"], f"Segment gap! {tot_segs} != {shards[0]['total_segments']}"
    summary = {
        "engine": "sniper_cluster_v31",
        "mode": "exhaustive",
        "zero_gap_verified": True,
        "bmin": bmin,
        "bmax": bmax,
        "n_shards": n_shards,
        "total_segments_verified": tot_segs,
        "elapsed_seconds": round(dt, 3),
        "odd_edges_scanned": sum(s["odd_edges_scanned"] for s in shards),
        "composite_odd_edges": sum(s["composite_odd_edges"] for s in shards),
        "x_with_div16_leg": sum(s["x_with_div16_leg"] for s in shards),
        "x_passing_221760": sum(s["x_passing_221760"] for s in shards),
        "leg_pairs_in_window": sum(s["leg_pairs_in_window"] for s in shards),
        "leg_pairs_passing": sum(s["leg_pairs_passing"] for s in shards),
        "perfect_cuboids_found": sum(s["perfect_cuboids_found"] for s in shards),
        "shard_sha256": {f"shard_{s['shard_id']}": s["sha256"] for s in shards},
    }
    out_sum = os.path.join(ROOT, "results", "exhaustive_v31_15B_18B_summary.json")
    json.dump(summary, open(out_sum, "w"), indent=2)
    print(f"\n*** ZERO-GAP CERTIFICATION g <= {bmax:,} COMPLETE in {dt:.1f}s! "
          f"segments={tot_segs}/{tot_segs} | odd_x={summary['odd_edges_scanned']:,} "
          f"| pairs_pass={summary['leg_pairs_passing']:,} | PERFECT={summary['perfect_cuboids_found']} ***", flush=True)


if __name__ == "__main__":
    main()
