#!/usr/bin/env python3
"""
Turnkey Launcher for High-RAM Workstations (16 threads / 30 GB RAM):
  1. Compiles cpp/sniper_cluster_v31.cpp with -O3 -march=native -fopenmp (if needed).
  2. Extends zero-gap exhaustive odd-edge certification beyond v9.0 workspace bound (1.80e10)
     up to 2.60e10 (+8.0 billion new range, ~6-8 minutes on 16 threads) with 16 shards + SHA-256 manifest.
  3. Runs a 20 GB RAM Sniper v31_perfect hunt past g > 10^26 using the 8.0B odd-only SPF
     (O(1) factoring for u <= 63,245) and extended F_q local-curve tables up to q = 127.
Usage:
  python3 analysis/run_pc16_extend_26B_and_g26.py --threads 16 --ram-gb 20 --bmin 18000000000 --bmax 26000000000
"""
import argparse
import hashlib
import json
import os
import subprocess
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def ensure_binary():
    ext = ".exe" if os.name == "nt" else ""
    bin_path = os.path.join(ROOT, "build", "sniper_cluster_v31" + ext)
    src_path = os.path.join(ROOT, "cpp", "sniper_cluster_v31.cpp")
    os.makedirs(os.path.dirname(bin_path), exist_ok=True)
    if not os.path.exists(bin_path) or os.path.getmtime(src_path) > os.path.getmtime(bin_path):
        cmd = ["g++", "-std=c++20", "-O3", "-march=native", "-fopenmp", "-Wall", "-Wextra", src_path, "-o", bin_path]
        if os.name == "nt":
            cmd.insert(5, "-static")
        print("Compiling:", " ".join(cmd), flush=True)
        subprocess.check_call(cmd)
    return bin_path


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--ram-gb", type=int, default=20)
    ap.add_argument("--bmin", type=int, default=18_000_000_000)
    ap.add_argument("--bmax", type=int, default=26_000_000_000)
    ap.add_argument("--shards", type=int, default=16)
    ap.add_argument("--skip-exhaustive", action="store_true")
    ap.add_argument("--skip-sniper", action="store_true")
    args = ap.parse_args()

    bin_path = ensure_binary()
    out_ex = os.path.join(ROOT, "results", f"exhaustive_v31_{args.bmin}_{args.bmax}")
    out_sn = os.path.join(ROOT, "results", "sniper_v31_pc16_g26")
    os.makedirs(out_ex, exist_ok=True)
    os.makedirs(out_sn, exist_ok=True)

    if not args.skip_exhaustive:
        t0 = time.perf_counter()
        shards = []
        for sid in range(args.shards):
            p = os.path.join(out_ex, f"shard_{sid}_of_{args.shards}.json")
            subprocess.check_call([
                bin_path, "--mode", "exhaustive",
                "--bmin", str(args.bmin), "--bmax", str(args.bmax),
                "--shard-id", str(sid), "--total-shards", str(args.shards),
                "--threads", str(args.threads), "--batches", "4", "--out", p,
            ])
            rec = json.load(open(p))
            assert rec["status"] == "completed" and rec["segments_completed"] == rec["segments_assigned"]
            rec["sha256"] = sha256_file(p)
            shards.append(rec)
        tot_segs = sum(s["segments_completed"] for s in shards)
        assert tot_segs == shards[0]["total_segments"]
        summary = {
            "engine": "sniper_cluster_v31", "bmin": args.bmin, "bmax": args.bmax,
            "threads": args.threads, "shards": args.shards, "total_segments": tot_segs,
            "elapsed_seconds": round(time.perf_counter() - t0, 3),
            "odd_edges_scanned": sum(s["odd_edges_scanned"] for s in shards),
            "leg_pairs_passing": sum(s["leg_pairs_passing"] for s in shards),
            "perfect_cuboids_found": sum(s["perfect_cuboids_found"] for s in shards),
            "shard_sha256": {f"shard_{s['shard_id']}": s["sha256"] for s in shards},
        }
        json.dump(summary, open(os.path.join(out_ex, "summary.json"), "w"), indent=2)
        print(f"[EXHAUSTIVE DONE] g <= {args.bmax:,} certified in {summary['elapsed_seconds']}s | PERFECT={summary['perfect_cuboids_found']}", flush=True)

    if not args.skip_sniper:
        t0 = time.perf_counter()
        p = os.path.join(out_sn, "sniper_v31_g26_u20000_20100_w1e11.json")
        subprocess.check_call([
            bin_path, "--mode", "sniper", "--sniper-filter", "v31_perfect",
            "--ram-gb", str(args.ram_gb),
            "--bmin", "20000", "--bmax", "20100", "--wmax", "100000000000", "--flat-wmax",
            "--shard-id", "0", "--total-shards", "1",
            "--threads", str(args.threads), "--batches", "4", "--out", p,
        ])
        rec = json.load(open(p))
        print(f"[SNIPER g>10^26 DONE] {rec['elapsed_seconds']}s | max_log10_g={rec['max_raw_g_log10']} | blind_eq={rec['blind_equiv_evals']} | PERFECT={rec['perfect_cuboids_found']}", flush=True)


if __name__ == "__main__":
    main()
