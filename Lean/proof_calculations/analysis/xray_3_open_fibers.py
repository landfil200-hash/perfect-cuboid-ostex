#!/usr/bin/env python3
"""
X-ray diagnostic for the 3 open fundamental fibers S <= 200:
  (11, 8) [S=185], (13, 4) [S=185], (10, 1) [S=101].

For each open Q(i) cell (d1, d2), checks ALL FOUR curves (E_D^(d1), E_C^(d2), E_B^(d1*conj(d2)), E_A^(d1*d2)):
  1. Full P^3 Sel^2(Q(i)) + exact simultaneous (1+i)-adic P^3 obstruction;
  2. Exact PARI/GP conductor norm, global root number ellrootno over Q(i),
     and analytic L(E, 1) / L'(E, 1) (to determine exact analytic rank & canonical height h_hat!).
Also checks (10, 1) mu = (10, 2) over Q(sqrt(101)) via PARI/GP!
"""
import json, math, os, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only, minimize_r1_r2
from deep_descent_d5_10_13 import gmul, gsub, gadd
from audit_series_41_to_65 import sqfree_gauss
from certify_v10_frontier_progress import exact_p3_pi2

Qi = QuadUFD(-1)


def gp_qi_curve_info(R1, R2, label=""):
    """Query PARI/GP for E / Q(i): Y^2 = X*(X + R1)*(X + R2) -> minimal model, N(cond), rootno, L(E,1), L'(E,1)."""
    a = gadd(R1, R2)
    b = gmul(R1, R2)
    gp_code = f"""{{
nf = nfinit(y^2 + 1);
ii = Mod(y, y^2 + 1);
a2 = ({a[0]}) + ({a[1]})*ii;
a4 = ({b[0]}) + ({b[1]})*ii;
E = ellinit([0, a2, 0, a4, 0], nf);
gred = ellglobalred(E);
N_id = gred[1];
N_norm = idealnorm(nf, N_id);
rn = ellrootno(E);
print("NORM ", N_norm);
print("ROOTNO ", rn);
if (N_norm <= 2*10^9,
  L = lfuncreate(E);
  v0 = lfun(L, 1);
  v1 = lfun(L, 1, 1);
  v2 = lfun(L, 1, 2);
  print("L0 ", real(v0));
  print("L1 ", real(v1));
  print("L2 ", real(v2));
,
  print("L_SKIPPED ", N_norm);
);
}}
quit;
"""
    try:
        p = subprocess.run(["gp", "-q"], input=gp_code, text=True, capture_output=True, timeout=25)
        out = {}
        for line in p.stdout.splitlines():
            parts = line.strip().split()
            if len(parts) >= 2:
                out[parts[0]] = parts[1]
        if p.stderr.strip():
            out["stderr"] = p.stderr.strip()[:200]
        return out
    except subprocess.TimeoutExpired:
        return {"timeout": True}


def inspect_cell(u, v, d1, d2, note=""):
    print(f"\n--- Fiber ({u},{v}) cell d1={d1}, d2={d2} [{note}] ---", flush=True)
    dB = sqfree_gauss(gmul(d1, (d2[0], -d2[1])))
    dA = sqfree_gauss(gmul(d1, d2))
    for kind, delta in [("D", d1), ("C", d2), ("B", dB), ("A", dA)]:
        r1, r2, _, _ = make_cover_model_only(u, v, kind, delta)
        r1m, r2m, _ = minimize_r1_r2(r1, r2)
        rk_old, sel2, R1, R2 = full_2selmer_quad(Qi, r1m, r2m, f"({u},{v}) E_{kind}^({delta})")
        tr = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], R1, R2)]
        rk_true = int(round(math.log2(len(tr)))) - 2
        gp_info = gp_qi_curve_info(R1, R2, f"E_{kind}")
        print(f"  E_{kind}^({str(delta):14s}): R1={str(R1):18s} R2={str(R2):18s} | Sel2={rk_old} -> TrueSel2={rk_true} | GP={gp_info}", flush=True)


def inspect_10_1_sqrt101():
    print("\n--- Fiber (10,1) over K = Q(sqrt(101)) mu=(10,2) Dual E': Y^2 = X*(X + (-90,-20))*(X + (0,-2)) ---", flush=True)
    # In QuadUFD(101): omega = (1 + sqrt(101))/2, omega^2 - omega - 25 = 0!
    gp_code = """{
nf = nfinit(y^2 - y - 25);
w = Mod(y, y^2 - y - 25);
R1 = -90 - 20*w;
R2 = -2*w;
E = ellinit([0, R1 + R2, 0, R1*R2, 0], nf);
gred = ellglobalred(E);
N_norm = idealnorm(nf, gred[1]);
rn = ellrootno(E);
print("NORM ", N_norm);
print("ROOTNO ", rn);
if (N_norm <= 10^9,
  L = lfuncreate(E);
  print("L0 ", real(lfun(L, 1)));
  print("L1 ", real(lfun(L, 1, 1)));
  print("L2 ", real(lfun(L, 1, 2)));
);
}
quit;
"""
    p = subprocess.run(["gp", "-q"], input=gp_code, text=True, capture_output=True, timeout=30)
    print("  PARI/GP:", p.stdout.strip().replace("\n", " | "), p.stderr.strip()[:200], flush=True)


def main():
    # First discover exact (d1, d2) pairs for (11, 8), (13, 4), (10, 1) from audit_series_101_to_200.json!
    with open("results/audit_series_101_to_200.json") as f:
        aud = json.load(f)
    by_uv = {(r["u"], r["v"]): r for r in aud.values()}
    for uv in [(11, 8), (13, 4), (10, 1)]:
        r = by_uv[uv]
        print(f"FIBER {uv} [S={r['S']}]: d1_set={r.get('d1_set')}, d2_set={r.get('d2_set')}", flush=True)

    # 1. Inspect ALL cells of (11, 8) where delta_B in {(627,0), (115995,0)}!
    r11 = by_uv[(11, 8)]
    for d1 in [tuple(z) for z in r11["d1_set"]]:
        for d2 in [tuple(z) for z in r11["d2_set"]]:
            dB = sqfree_gauss(gmul(d1, (d2[0], -d2[1])))
            if dB in ((627, 0), (115995, 0)):
                inspect_cell(11, 8, d1, d2, f"OPEN dB={dB}")

    # 2. Inspect ALL cells of (13, 4) — especially open cell ((2405,0), (221,0))!
    r13 = by_uv[(13, 4)]
    for d1 in [tuple(z) for z in r13["d1_set"]]:
        for d2 in [tuple(z) for z in r13["d2_set"]]:
            inspect_cell(13, 4, d1, d2, "13,4 cell")

    # 3. Inspect open cells of (10, 1): ((0,1),(0,11)) and ((0,1),(0,55))!
    r10 = by_uv[(10, 1)]
    for d1 in [tuple(z) for z in r10["d1_set"]]:
        for d2 in [tuple(z) for z in r10["d2_set"]]:
            if d1 != (0, 505):
                inspect_cell(10, 1, d1, d2, "10,1 non-505i cell")

    inspect_10_1_sqrt101()


if __name__ == "__main__":
    main()
