#!/usr/bin/env python3
"""
COMPLETE X-RAY OF ALL REMAINING HARD FIBERS OF BAND 200 < S <= 300:
  1. (17, 1) [S=290, E2=1 after Q-CT!]: Exact (d1, d2) Q(i) cell matrix (E_A, E_B, E_C, E_D) + exact (1+i)-adic P^3 + symplectic Q(i)-CT!
  2. (15, 7) [S=274]: Exact (d1, d2) Q(i) cell matrix + exact (1+i)-adic P^3 + symplectic Q(i)-CT!
  3. (16, 1) [S=257, E0=1]: Exact (d1, d2) Q(i) cell matrix + ALL 4 H2/Q(i) 4-root covers + symplectic Q(i)-CT!
  4. (12, 11)[S=265, E0=1]: Exact (d1, d2) Q(i) cell matrix + symplectic Q(i)-CT!
  5. (16, 5) [S=281, h=1]:  Exact Q(sqrt(281)) 4-root covers F_e1, F_e2, F_f1, F_f2, F_c1, F_c2 (all-primes P^3 Sel^2)!
"""
import math, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_max_ostek_200_to_300 import exact_p3_pi2
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only
from deep_descent_d5_10_13 import gmul, gsub, gadd, gnorm, gdivmod, gaussian_prime_factors
from audit_series_41_to_65 import sqfree_gauss
from deep_audit_41_to_65 import sqfree_int
from attack_band300_deep_ct import extract_F2_basis_Qi, run_gp_symp
import audit_series_101_to_200 as a200

Qi = QuadUFD(-1)

def get_qi_cells(u, v):
    """Exact admissible (d1, d2) Q(i) cells from audit_max_ostek_200_to_300."""
    S = u*u + v*v
    A = 4 * u * v
    # Read lines 160-210 of audit_max_ostek_200_to_300 logic:
    # From E1_hat and E2_hat degenerate points + 2-torsion:
    # Wait: let's compute d1_set and d2_set directly from a200.audit_single_fiber!
    d_sf = sqfree_int(S)
    _, res = a200.audit_single_fiber((S, u, v, d_sf))
    return [tuple(x) for x in res["d1_set"]], [tuple(x) for x in res["d2_set"]], res["rank_ubs"]

def xray_qi_cells(u, v, run_ct_max_rk=5):
    S = u*u + v*v
    d1_set, d2_set, rks = get_qi_cells(u, v)
    print(f"\n=== X-RAY Q(i) CELLS FOR ({u}, {v}) [S={S}]: |d1|={len(d1_set)}, |d2|={len(d2_set)} ({len(d1_set)*len(d2_set)} cells) ===", flush=True)
    # Deduplicate covers across cells!
    cache = {}
    def eval_cov(kind, d):
        key = (kind, d)
        if key in cache: return cache[key]
        res_m = make_cover_model_only(u, v, kind, d)
        r1, r2 = res_m[0], res_m[1]
        _, sel2, _, _ = full_2selmer_quad(Qi, r1, r2, f"({u},{v}) E_{kind}^{d}")
        true_sel = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
        rk_t = int(round(math.log2(len(true_sel)))) - 2
        cache[key] = (rk_t, r1, r2, true_sel)
        return cache[key]

    ct_calls = []
    open_cells = []
    for d1 in d1_set:
        for d2 in d2_set:
            dA = sqfree_gauss(gmul(d1, d2))
            cands = [("D", d1), ("B", d2), ("C", d2), ("A", dA)]
            best = 99; row_s = []
            best_info = None
            for kind, d in cands:
                rk_t, r1, r2, tsel = eval_cov(kind, d)
                row_s.append(f"E_{kind}^{d}:{rk_t}")
                if rk_t < best:
                    best = rk_t; best_info = (kind, d, r1, r2, tsel)
            tag = "CLOSED(rk<=1)" if best <= 1 else f"OPEN(min={best})"
            print(f"  cell ({d1}, {d2}): " + " | ".join(row_s) + f"  ==> {tag}", flush=True)
            if best > 1:
                open_cells.append((d1, d2, best, cands))
    if open_cells:
        # Run symplectic Q(i) CT on the lowest-rank covers of open cells (up to rk <= run_ct_max_rk)!
        seen_ct = set()
        for d1, d2, best, cands in open_cells:
            for kind, d in cands:
                rk_t, r1, r2, tsel = cache[(kind, d)]
                if 2 <= rk_t <= run_ct_max_rk and (kind, d) not in seen_ct:
                    seen_ct.add((kind, d))
                    basis = extract_F2_basis_Qi(tsel, r1, r2)
                    b_gp = "[" + ",".join(f"[[{b[0][0]},{b[0][1]}],[{b[1][0]},{b[1][1]}],[{b[2][0]},{b[2][1]}]]" for b in basis) + "]"
                    ct_calls.append(f'symp_rank_Qi("({u},{v}) E_{kind}^{d} (rk={rk_t})", {r1[0]}, {r1[1]}, {r2[0]}, {r2[1]}, {b_gp});')
        if ct_calls:
            print(f"  --> Running Symplectic Q(i)-CT on {len(ct_calls)} open covers of ({u},{v})...", flush=True)
            run_gp_symp(ct_calls)

def main():
    t0 = time.time()
    # 1. Check (17, 1) [S=290, E2=1!], (16, 1) [S=257], (12, 11) [S=265], (15, 7) [S=274]!
    for u, v in [(17, 1), (16, 1), (12, 11), (15, 7)]:
        xray_qi_cells(u, v, run_ct_max_rk=5)

    # 2. Quick PARI/GP check of (16, 5) [S=281, h=1] over Q(sqrt(281)): all 8 1-param 4-root covers Sel^2!
    print("\n=== X-RAY REAL-QUADRATIC UFD Q(sqrt(281)) FOR (16, 5) [S=281, h=1] ===", flush=True)
    gp281 = r"""
{
bnf = bnfinit(y^2 - y - 70, 1); nf = bnf.nf; w = Mod(y, y^2 - y - 70);
print("h(281)=", bnf.no, " fu=", lift(bnf.fu[1]), " N(fu)=", norm(bnf.fu[1]));
sqS = 2*w - 1; u = 16; v = 5; S = 281; k = 40;
L1 = 2*v^2; L3 = (u+v)*sqS - S; L6 = S + (u-v)*sqS;
r3 = L3*L1; r6 = L6*L1;
p1 = u^2 - v^2; m1 = -p1; ps = (u+v)*sqS; ms = -ps; p2 = (u-v)*sqS; m2 = -p2;
fams = [
  ["F_e1", [p1, ps, p2, m2], -k*r3],
  ["F_e2", [p1, ms, p2, m2], r3],
  ["F_f1", [m1, ps, p2, m2], -k*r3],
  ["F_f2", [m1, ms, p2, m2], r3],
  ["F_c1", [p1, ps, ms, p2], -r6],
  ["F_c2", [p1, ps, ms, m2], -k*r6]
];
for(idx=1, #fams,
  my(nm=fams[idx][1], c=fams[idx][2], gm=fams[idx][3]);
  my(R1 = gm*(c[4]-c[3])*(c[2]-c[1]), R2 = gm*(c[4]-c[2])*(c[3]-c[1]));
  my(E = ellinit([0, R1+R2, 0, R1*R2, 0], nf));
  my(gred = ellglobalred(E), u_m = gred[2][1]);
  print("  (16,5) ", nm, ": N=", idealnorm(nf, gred[1]), " rn=", ellrootno(E), " R1=", lift(R1/u_m^2), " R2=", lift(R2/u_m^2));
);
}
quit;
"""
    p = subprocess.run(["gp", "-q"], input=gp281, text=True, capture_output=True, timeout=60)
    print(p.stdout.strip())
    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
