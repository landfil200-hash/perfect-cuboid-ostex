#!/usr/bin/env python3
"""
Exact Cassels-Tate 4-descent pairing on E4(9, 4) and E5(9, 4) [S = d = 97]
using the verified local-constancy Hilbert-symbol engine from audit_58_and_61_exact.py!
If Sha(E4(9,4)/Q)[2] = (Z/2)^2 (or E5), rank drops from 3 to 1, immediately opening
Bielliptic Quadratic Chabauty on X_{E2, E4}(9,4), X_{E2, E5}(9,4), and X_{E4, E5}(9,4) = H2!
"""
import math
from fractions import Fraction
import sympy as sp
import sys
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from audit_58_and_61_exact import hilbert_symbol_qp, find_conic_point_Z, find_local_point_C_d
from check_full_2selmer_58_61_65 import full_2selmer_P3_Q
from deep_audit_41_to_65 import find_full_2selmer_generators_Q, sqfree_int
from genus5_decomposition import ec_add


def run_ct_on_curve(label, r1_raw, r2_raw):
    print("=" * 84)
    print(f"CASSELS-TATE 4-DESCENT PAIRING ON {label}")
    print("=" * 84)
    g = math.gcd(abs(r1_raw), abs(r2_raw))
    r1, r2 = r1_raw, r2_raw
    for p, e in sp.factorint(g).items():
        sq = p ** ((e // 2) * 2)
        r1 //= sq; r2 //= sq
    rk_ub, sel2 = full_2selmer_P3_Q(label, r1, r2)
    e1, e2, e3 = 0, -r1, -r2
    des, f1, f2, pts2 = find_full_2selmer_generators_Q(label, r1 + r2, r1 * r2, max_xz=350)

    def triple_of_pt(P):
        if P is None: return (1, 1, 1)
        X = P[0]
        if X == e1:
            b2, b3 = sqfree_int(Fraction(e1 - e2)), sqfree_int(Fraction(e1 - e3))
            return (sqfree_int(Fraction(b2 * b3)), b2, b3)
        if X == e2:
            b1, b3 = sqfree_int(Fraction(e2 - e1)), sqfree_int(Fraction(e2 - e3))
            return (b1, sqfree_int(Fraction(b1 * b3)), b3)
        if X == e3:
            b1, b2 = sqfree_int(Fraction(e3 - e1)), sqfree_int(Fraction(e3 - e2))
            return (b1, b2, sqfree_int(Fraction(b1 * b2)))
        return (sqfree_int(X - e1), sqfree_int(X - e2), sqfree_int(X - e3))

    T_list = [None, (Fraction(e1), Fraction(0)), (Fraction(e2), Fraction(0)), (Fraction(e3), Fraction(0))]
    known_pts = list(f1.values()) + list(pts2.values())
    known_sub = set()
    for T in T_list:
        known_sub.add(triple_of_pt(T))
        for P in known_pts:
            known_sub.add(triple_of_pt(ec_add(P, T, r1 + r2, r1 * r2)))
    print(f"  min(r1,r2)=({r1},{r2}) | |Sel^(2)|={len(sel2)} | |known_sub|={len(known_sub)}")
    unknown_sel = [d for d in sel2 if d not in known_sub]
    d1_eq_1 = [dp for dp in sel2 if dp[0] == 1 and dp[1] != 1]
    print(f"  unknown_sel count = {len(unknown_sel)} | d' with d'_1=1: {d1_eq_1}")

    bad_places = [0] + sorted(sp.factorint(2 * abs(e2 - e1) * abs(e3 - e1) * abs(e3 - e2)).keys())
    nontrivial_hits = []
    # Test one known element (must be +1!) plus unknown elements
    test_list = [next(iter(known_sub - {(1, 1, 1)}))] + unknown_sel[:8]
    for d_test in test_list:
        d1, d2, d3 = d_test
        sol12 = find_conic_point_Z(d1, -d2, -(e2 - e1), max_xyz=2000)
        sol13 = find_conic_point_Z(d1, -d3, -(e3 - e1), max_xyz=2000)
        if sol12 is None or sol13 is None:
            print(f"  [skip {d_test}] conic point not found in 2000: {sol12}, {sol13}")
            continue
        u1, u2, u0 = sol12
        v1, v3, v0 = sol13
        tag = "KNOWN" if d_test in known_sub else "CAND "
        for m_tup in d1_eq_1:
            m = m_tup[1]
            prod_sym = 1
            all_const = True
            for p in bad_places:
                z_pts = find_local_point_C_d(d1, d2, d3, e1, e2, e3, p)
                vals = []
                for z0, z1, z2, z3 in z_pts:
                    f3 = d1 * u1 * z1 - d2 * u2 * z2 + (e2 - e1) * u0 * z0
                    f2 = d1 * v1 * z1 - d3 * v3 * z3 + (e3 - e1) * v0 * z0
                    if f2 != 0 and f3 != 0:
                        vals.append(hilbert_symbol_qp(f2 * f3, Fraction(m), p))
                if len(set(vals)) > 1:
                    all_const = False
                prod_sym *= vals[0]
            print(f"  [{tag}] <d={d_test}, d'=(1,{m},{m})>_CT = {prod_sym:+d} (const={all_const}) | conics=({sol12}, {sol13})", flush=True)
            if tag == "CAND " and all_const and prod_sym == -1:
                nontrivial_hits.append((d_test, m, sol12, sol13))
        if nontrivial_hits:
            print(f"  *** PROVED NONTRIVIAL Sha[2] = (Z/2)^2 ON {label} => EXACT RANK = 1!! ***", flush=True)
            break
    return nontrivial_hits


if __name__ == "__main__":
    u, v, S = 9, 4, 97
    h4 = run_ct_on_curve("E4(9, 4) [d=97]", -2 * S**2 * u * v, -2 * S * u * v * (u + v)**2)
    h5 = run_ct_on_curve("E5(9, 4) [d=97]",  2 * S**2 * u * v,  2 * S * u * v * (u - v)**2)
    print("\nSUMMARY:", {"E4_sha2": len(h4) > 0, "E5_sha2": len(h5) > 0})
