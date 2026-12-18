#!/usr/bin/env python3
"""Standalone + Lake verification script for pure-core Lean 4 Modules 21, 23–30
(no Mathlib, 0 sorry, 0 custom axiom, 0 native_decide)."""

import json
import os
import re
import shutil
import subprocess
import sys
import time

_TC_BIN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.37.0/bin")
_EXT = ".exe" if os.name == "nt" else ""
LEAN_BIN = shutil.which("lean") or (os.path.join(_TC_BIN, "lean" + _EXT) if os.path.exists(os.path.join(_TC_BIN, "lean" + _EXT)) else os.path.expanduser("~/.elan/bin/lean" + _EXT))
LAKE_BIN = shutil.which("lake") or (os.path.join(_TC_BIN, "lake" + _EXT) if os.path.exists(os.path.join(_TC_BIN, "lake" + _EXT)) else os.path.expanduser("~/.elan/bin/lake" + _EXT))
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

MODULES = [
    ("module21", "Module21_SaundersonDescent.lean"),
    ("module23", "Module23_GeneralEulerBrick.lean"),
    ("module24", "Module24_VanLuijkFibration.lean"),
    ("module25", "Module25_CompletenessAndFiber5.lean"),
    ("module26", "Module26_Genus5ChabautyAndBarriers.lean"),
    ("module27", "Module27_Fibers17to37Chabauty.lean"),
    ("module28", "Module28_QuadraticChabautyAndSeries41to65.lean"),
    ("module29", "Module29_UniformDescentAndFiber61.lean"),
    ("module30", "Module30_GlobalObstructionAndBand200.lean"),
    ("module31", "Module31.lean"),
    ("module32", "Module32.lean"),
    ("module33", "Module33.lean"),
]


def parse_axioms(output: str):
    thms = []
    bad = []
    for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output, re.S):
        name = m.group(1)
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        thms.append((name, axs))
        for a in axs:
            if a not in ALLOWED_AXIOMS:
                bad.append((name, a))
    for m2 in re.finditer(r"'([^']+)' does not depend on any axioms", output):
        thms.append((m2.group(1), []))
    return thms, bad


def main():
    if not os.path.exists(LEAN_BIN):
        print(f"ERROR: lean binary not found at {LEAN_BIN}", file=sys.stderr)
        sys.exit(1)

    records = []
    total_loc = 0
    total_thms = 0
    total_time = 0.0
    ok_all = True

    for mid, fname in MODULES:
        path = os.path.join(BASE_DIR, fname)
        t0 = time.perf_counter()
        proc = subprocess.run([LEAN_BIN, path], capture_output=True, text=True)
        dt = time.perf_counter() - t0
        out = (proc.stdout + proc.stderr).strip()
        thms, bad_axioms = parse_axioms(out)
        has_sorry = "sorryAx" in out
        has_native = "Lean.ofReduceBool" in out or "Lean.trustCompiler" in out
        has_warn = "warning:" in out.lower()
        has_err = proc.returncode != 0 or "error:" in out.lower() or len(bad_axioms) > 0
        with open(path) as f:
            loc = sum(1 for _ in f)
        total_loc += loc
        total_thms += len(thms)
        total_time += dt
        rec = {
            "module_id": mid,
            "file": fname,
            "loc": loc,
            "axiom_checked_theorems": len(thms),
            "verify_seconds": round(dt, 3),
            "exit_code": proc.returncode,
            "sorry_count": int(has_sorry),
            "native_decide": bool(has_native),
            "warning_count": int(has_warn),
            "disallowed_axioms": len(bad_axioms),
            "status": "PASS" if not (has_err or has_sorry or has_native or has_warn) else "FAIL",
        }
        records.append(rec)
        print(
            f"[{mid}] exit={proc.returncode} time={dt:.2f}s loc={loc} "
            f"theorems={len(thms)} sorry={has_sorry} native={has_native} warn={has_warn} bad_ax={bad_axioms}",
            flush=True,
        )
        if rec["status"] != "PASS":
            ok_all = False
            print(out)

    lake_ok = False
    lake_dt = 0.0
    if os.path.exists(LAKE_BIN) and os.path.exists(os.path.join(BASE_DIR, "lakefile.toml")):
        t0 = time.perf_counter()
        env = os.environ.copy()
        env["PATH"] = os.path.dirname(LEAN_BIN) + os.pathsep + env.get("PATH", "")
        proc = subprocess.run([LAKE_BIN, "build"], cwd=BASE_DIR, env=env, capture_output=True, text=True)
        lake_dt = time.perf_counter() - t0
        lake_out = (proc.stdout + proc.stderr).strip()
        lake_ok = (proc.returncode == 0) and ("sorryAx" not in lake_out) and ("error:" not in lake_out.lower())
        print(f"[lake build] exit={proc.returncode} time={lake_dt:.2f}s status={'PASS' if lake_ok else 'FAIL'}", flush=True)
        if not lake_ok:
            ok_all = False
            print(lake_out)

    summary = {
        "total_modules": len(records),
        "total_loc": total_loc,
        "total_axiom_checked_theorems": total_thms,
        "standalone_verify_seconds": round(total_time, 3),
        "lake_build_ok": lake_ok,
        "lake_build_seconds": round(lake_dt, 3),
        "overall_status": "PASS" if ok_all else "FAIL",
        "modules": records,
    }
    out_dir = os.path.join(BASE_DIR, "proof_calculations", "results")
    if not os.path.isdir(out_dir):
        out_dir = os.path.join(os.path.dirname(BASE_DIR), "proof_calculations", "results")
    os.makedirs(out_dir, exist_ok=True)
    out_json = os.path.join(out_dir, "lean_verification_v120.json")
    with open(out_json, "w") as f:
        json.dump(summary, f, indent=2)

    print(
        f"TOTAL: {len(records)} modules, {total_loc} lines, {total_thms} axiom-checked theorems, "
        f"standalone={total_time:.2f}s, lake={lake_dt:.2f}s, status={'PASS' if ok_all else 'FAIL'}",
        flush=True,
    )
    sys.exit(0 if ok_all else 1)


if __name__ == "__main__":
    main()
