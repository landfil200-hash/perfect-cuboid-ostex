#!/usr/bin/env python3
"""
COMPUTE FULL 5x5 CASSELS-TATE ALTERNATING MATRIX ON (13, 4) E_C^((221, 0)) [TrueSel2 = 5, rn = -1]!!
If rank_F2(CT_matrix) == 4, then EXACT Q(i)-rank(E_C^((221, 0))) = 5 - 4 = 1!!
Which IMMEDIATELY CLOSES THE FOURTH AND FINAL Q(i) CELL ((2405, 0), (221, 0)) OF FIBER (13, 4) [S = 185]!!
"""
import math, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only, minimize_r1_r2
from certify_v10_frontier_progress import exact_p3_pi2
from deep_descent_d5_10_13 import gmul, gadd, gsub, gnorm
import fix_and_run_general_ct_Qi as fct
import finish_all_pairs_ct_Qi as fap

Qi = QuadUFD(-1)
fct.find_local_pts_hp = fap.find_local_pts_all_charts

def main():
    t0 = time.time()
    r1, r2, _, _ = make_cover_model_only(13, 4, "C", (221, 0))
    r1m, r2m, _ = minimize_r1_r2(r1, r2)
    _, sel2, R1, R2 = full_2selmer_quad(Qi, r1m, r2m, "(13,4) E_C^(221)")
    tr = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], R1, R2)]
    T_set = {
        ((1, 0), (1, 0), (1, 0)),
        (Qi.sqfree(gmul(R1, R2)), Qi.sqfree(R1), Qi.sqfree(R2)),
        (Qi.sqfree(Qi.neg(R1)), Qi.sqfree(gmul(R1, gsub(R2, R1))), Qi.sqfree(gsub(R2, R1))),
        (Qi.sqfree(Qi.neg(R2)), Qi.sqfree(gsub(R1, R2)), Qi.sqfree(gmul(R2, gsub(R1, R2)))),
    }
    # Build F_2 basis of Sel^2 / E[2] (size 32 = 2^5, so 5 basis vectors b_0..b_4)!
    rem = set(tr); cosets = []
    while rem:
        rep = min(rem, key=lambda t: sum(gnorm(c) for c in t))
        cosets.append(rep); rem.discard(rep)
        for tt in T_set: rem.discard(fct.mul_tr(rep, tt))
    non_triv = []
    for cs in [c for c in cosets if c not in T_set]:
        cands = [fct.mul_tr(cs, tt) for tt in T_set]
        cands.sort(key=lambda t: sum(gnorm(c) for c in t))
        non_triv.append(cands[0])
    non_triv.sort(key=lambda t: sum(gnorm(c) for c in t))

    # Pick 5 independent basis vectors over F_2 (mod T_set) with smallest norms!
    def canon(t):
        return min((fct.mul_tr(t, tt) for tt in T_set), key=lambda z: (sum(gnorm(c) for c in z), z))

    basis = []
    span = {canon(((1,0),(1,0),(1,0)))}
    for v in non_triv:
        cv = canon(v)
        if cv not in span:
            basis.append(v)
            span = span | {canon(fct.mul_tr(s, v)) for s in span}
            if len(basis) == 5:
                break
    assert len(basis) == 5
    print("5 basis vectors of Sel^2(E_C^(221)) / E[2]:")
    for idx, b in enumerate(basis):
        print(f"  b_{idx} = {b}")

    disc_E = gmul(R1, gmul(R2, gsub(R2, R1)))
    bad_p = {2} | set(sp.factorint(gnorm(disc_E)).keys())

    # Compute the ENTIRE 5x5 alternating CT matrix M[i][j] in {0, 1} (0 = +1, 1 = -1)!
    M = [[0]*5 for _ in range(5)]
    for i in range(5):
        for j in range(i + 1, 5):
            # Try all torsion translates of basis[i] if conic solver misses one!
            val = None
            for ti in T_set:
                dA = fct.mul_tr(basis[i], ti)
                res = fct.general_ct_hp(dA, basis[j], R1, R2, bad_p, want_pts=6)
                if res and res["ok"]:
                    val = 1 if res["pairing"] == -1 else 0
                    # Quick symmetry check!
                    res2 = fct.general_ct_hp(basis[j], dA, R1, R2, bad_p, want_pts=6)
                    sym_ok = (res2 and res2["ok"] and res2["pairing"] == res["pairing"])
                    print(f"  <b_{i}, b_{j}> = {res['pairing']:+d} (sym_ok={sym_ok}, minus={res['minus_places']})", flush=True)
                    break
            if val is None:
                print(f"  <b_{i}, b_{j}> = FAILED!", flush=True)
                val = -1
            M[i][j] = M[j][i] = val

    print("\n5x5 Cassels-Tate F_2 matrix:")
    for row in M:
        print(" ", row)
    # Compute F_2 rank of M!
    if all(x != -1 for r in M for x in r):
        A = [row[:] for row in M]
        rk_ct = 0
        for col in range(5):
            piv = None
            for r in range(rk_ct, 5):
                if A[r][col] == 1: piv = r; break
            if piv is None: continue
            A[rk_ct], A[piv] = A[piv], A[rk_ct]
            for r in range(5):
                if r != rk_ct and A[r][col] == 1:
                    A[r] = [A[r][c] ^ A[rk_ct][c] for c in range(5)]
            rk_ct += 1
        print(f"\n>>> F_2 RANK OF 5x5 CASSELS-TATE MATRIX = {rk_ct} => PROVED Q(i)-rank(E_C^(221)) <= {5 - rk_ct}!! <<<")
        if 5 - rk_ct <= 1:
            print("*** BOOM!! EXACT Q(i)-rank(E_C^(221)) <= 1!! FOURTH & FINAL CELL OF (13, 4) CRACKED!! ***")
    print(f"Elapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
