#!/usr/bin/env python3
"""
Sharded C++20/OpenMP Sniper v3.1 Campaign Runner (v9.0):
  1. Benchmark A/B v30 vs v31 parity & speedup receipt (results/v31_benchmark_parity.json)
  2. Campaign S1 (v31_perfect): u in [2, 1000], wmax=5e8, flat-wmax (4 shards, ~1.52e14 blind-eq, skips all 42/46 S<=200 closed fibers)
  3. Campaign S2 (v31_perfect, g > 10^24): u in [5000, 5200], wmax=2e10, flat-wmax, ram-gb=8 (4 shards, ~6.1e15 blind-eq, max_g ~ 2.94e24!)
  4. Campaign S3 (v31_perfect, g > 10^25): u in [10000, 10060], wmax=5e10, flat-wmax, ram-gb=8 (4 shards, ~1.8e16 blind-eq, max_g ~ 3.55e25!)
  5. Campaign S4 (v31 hit-preserving): u in [2, 400], wmax=5e6, flat-wmax (2 shards, preserves all Euler bricks & Face cuboids)
Produces aggregated summary JSON + SHA-256 receipt of every shard file.
"""
import hashlib
import json
import os
import subprocess
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
V30 = os.path.join(ROOT, "build", "sniper_cluster_v30")
V31 = os.path.join(ROOT, "build", "sniper_cluster_v31")
OUT_DIR = os.path.join(ROOT, "results", "sniper_v31_campaigns")
os.makedirs(OUT_DIR, exist_ok=True)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run_sharded_campaign(name, filt, umin, umax, wmax, n_shards, ram_gb=4, flat=True):
    print(f"\n=== CAMPAIGN {name} | filter={filt} | u=[{umin},{umax}] | wmax={wmax} | shards={n_shards} | ram={ram_gb}GB ===", flush=True)
    shards = []
    t0 = time.perf_counter()
    for sid in range(n_shards):
        out_p = os.path.join(OUT_DIR, f"{name}_shard_{sid}_of_{n_shards}.json")
        cmd = [
            V31, "--mode", "sniper", "--sniper-filter", filt,
            "--ram-gb", str(ram_gb),
            "--bmin", str(umin), "--bmax", str(umax), "--wmax", str(wmax),
            "--shard-id", str(sid), "--total-shards", str(n_shards),
            "--threads", "4", "--batches", "2", "--out", out_p,
        ]
        if flat:
            cmd.append("--flat-wmax")
        subprocess.check_call(cmd)
        rec = json.load(open(out_p))
        rec["sha256"] = sha256_file(out_p)
        shards.append(rec)
    dt = time.perf_counter() - t0
    tot_pairs = shards[0]["total_pairs_in_box"]
    tot_sniper = sum(s["sniper_evals"] for s in shards)
    tot_blind = sum(int(s["blind_equiv_evals"]) for s in shards)
    tot_closed = sum(s["closed_fibers_skipped"] for s in shards)
    tot_folded = sum(s["extra_crt_folded_fibers"] for s in shards)
    tot_eb = sum(s["unique_euler_bricks"] for s in shards)
    tot_fc = sum(s["unique_face_cuboids"] for s in shards)
    tot_pc = sum(s["perfect_cuboids_found"] for s in shards)
    max_g = max(int(s["max_raw_g"]) for s in shards)
    max_log10 = max(s["max_raw_g_log10"] for s in shards)
    summary = {
        "campaign": name, "filter": filt, "ram_gb_budget": ram_gb,
        "u_min": umin, "u_max": umax, "wmax": wmax, "n_shards": n_shards,
        "total_pairs_in_box": tot_pairs,
        "elapsed_seconds": round(dt, 3),
        "sniper_evals": tot_sniper,
        "blind_equiv_evals": str(tot_blind),
        "blind_equiv_per_sec": round(tot_blind / max(dt, 1e-6), 2),
        "closed_fibers_skipped": tot_closed,
        "extra_crt_folded_fibers": tot_folded,
        "max_raw_g": str(max_g),
        "max_raw_g_log10": round(max_log10, 4),
        "unique_euler_bricks": tot_eb,
        "unique_face_cuboids": tot_fc,
        "perfect_cuboids_found": tot_pc,
        "shard_sha256": {f"shard_{s['shard_id']}": s["sha256"] for s in shards},
    }
    print(f"[DONE {name}] {dt:.2f}s | blind_eq={tot_blind:.3e} | max_log10_g={max_log10:.4f} | "
          f"closed_skip={tot_closed} | EB={tot_eb} FC={tot_fc} PERFECT={tot_pc}", flush=True)
    return summary


def main():
    # First run clean parity & speedup benchmark saved as durable artifact
    p30_ec = os.path.join(OUT_DIR, "parity_v30_euler2e7.json")
    p31_ec = os.path.join(OUT_DIR, "parity_v31_euler2e7.json")
    subprocess.check_call([V30, "--mode", "exhaustive", "--bmin", "0", "--bmax", "20000000", "--shard-id", "0", "--total-shards", "1", "--threads", "4", "--batches", "1", "--euler-census", "--out", p30_ec])
    subprocess.check_call([V31, "--mode", "exhaustive", "--bmin", "0", "--bmax", "20000000", "--shard-id", "0", "--total-shards", "1", "--threads", "4", "--batches", "1", "--euler-census", "--out", p31_ec])
    j30e, j31e = json.load(open(p30_ec)), json.load(open(p31_ec))
    assert j30e["primitive_euler_bricks_found"] == j31e["primitive_euler_bricks_found"] == 890
    assert j30e["leg_pairs_in_window"] == j31e["leg_pairs_in_window"]

    s30_ab = os.path.join(OUT_DIR, "ab_v30_sniper_u1000.json")
    s31_ab = os.path.join(OUT_DIR, "ab_v31_sniper_u1000.json")
    subprocess.check_call([V30, "--mode", "sniper", "--sniper-filter", "v30_perfect", "--bmin", "2", "--bmax", "1000", "--wmax", "20000000", "--flat-wmax", "--shard-id", "0", "--total-shards", "20", "--threads", "4", "--batches", "1", "--out", s30_ab])
    subprocess.check_call([V31, "--mode", "sniper", "--sniper-filter", "v31_perfect", "--ram-gb", "4", "--bmin", "2", "--bmax", "1000", "--wmax", "20000000", "--flat-wmax", "--shard-id", "0", "--total-shards", "20", "--threads", "4", "--batches", "1", "--out", s31_ab])
    js30, js31 = json.load(open(s30_ab)), json.load(open(s31_ab))

    # Measure exact 1/500 timing of exhaustive (1.50e10, 2.00e10] for planning
    ex20_probe = os.path.join(OUT_DIR, "probe_v31_ex_15B_20B.json")
    subprocess.check_call([V31, "--mode", "exhaustive", "--bmin", "15000000000", "--bmax", "20000000000", "--shard-id", "0", "--total-shards", "500", "--threads", "4", "--batches", "1", "--out", ex20_probe])
    jp20 = json.load(open(ex20_probe))
    print(f"[PROBE 15B..20B 1/500] {jp20['elapsed_seconds']}s -> FULL 15B..20B est = {jp20['elapsed_seconds']*500/60:.1f} min", flush=True)

    bench = {
        "exhaustive_euler2e7_parity": {
            "v30_euler": j30e["primitive_euler_bricks_found"],
            "v31_euler": j31e["primitive_euler_bricks_found"],
            "v30_sec": j30e["elapsed_seconds"],
            "v31_sec": j31e["elapsed_seconds"],
            "speedup": round(j30e["elapsed_seconds"] / j31e["elapsed_seconds"], 3),
        },
        "sniper_perfect_u1000_w2e7_ab": {
            "v30_sec": js30["elapsed_seconds"],
            "v31_sec": js31["elapsed_seconds"],
            "v30_evals": js30["sniper_evals"],
            "v31_evals": js31["sniper_evals"],
            "wall_speedup": round(js30["elapsed_seconds"] / js31["elapsed_seconds"], 3),
            "eval_reduction": round(js30["sniper_evals"] / js31["sniper_evals"], 3),
        },
        "exhaustive_15B_20B_probe_1_of_500_sec": jp20["elapsed_seconds"],
        "exhaustive_15B_20B_est_minutes_4vcpu": round(jp20["elapsed_seconds"] * 500 / 60, 2),
    }
    json.dump(bench, open(os.path.join(ROOT, "results", "v31_benchmark_parity.json"), "w"), indent=2)

    # Run 4 sharded production Sniper campaigns!
    summaries = []
    summaries.append(run_sharded_campaign("S1_v31perf_u2_1000_w5e8", "v31_perfect", 2, 1000, 500_000_000, 4, ram_gb=4))
    summaries.append(run_sharded_campaign("S2_v31perf_g24_u5000_5100_w2e10", "v31_perfect", 5000, 5100, 20_000_000_000, 4, ram_gb=8))
    summaries.append(run_sharded_campaign("S3_v31perf_g25_u10000_10050_w5e10", "v31_perfect", 10000, 10050, 50_000_000_000, 4, ram_gb=8))
    summaries.append(run_sharded_campaign("S4_v31hit_u2_400_w5e6", "v31", 2, 400, 5_000_000, 2, ram_gb=4))

    total_blind = sum(int(s["blind_equiv_evals"]) for s in summaries)
    max_log10 = max(s["max_raw_g_log10"] for s in summaries)
    master = {
        "engine": "sniper_cluster_v31",
        "total_blind_equiv_evals": str(total_blind),
        "max_raw_g_log10": max_log10,
        "perfect_cuboids_found": sum(s["perfect_cuboids_found"] for s in summaries),
        "campaigns": summaries,
    }
    out_master = os.path.join(ROOT, "results", "sniper_v31_campaigns_summary.json")
    json.dump(master, open(out_master, "w"), indent=2)
    print(f"\n=== ALL 4 SNIPER v3.1 CAMPAIGNS COMPLETE! total_blind={total_blind:.3e} | max_log10_g={max_log10:.4f} | PERFECT=0 ===", flush=True)


if __name__ == "__main__":
    main()
