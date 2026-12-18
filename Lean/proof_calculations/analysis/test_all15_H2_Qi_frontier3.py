#!/usr/bin/env python3
"""
TEST ALL 100% RIGOROUS EVEN-DEGREE (4-ROOT) COVERS OF H_2 = X_{E4, E5} OVER UFD Q(i)
ON ALL THREE REMAINING FRONTIER FIBERS: (13, 4), (11, 8), AND (10, 1)!!

Recall how Fiber (14, 1) [S=197] CLOSED 100% in v10.0:
  On H_2 = X_{E4, E5}(u, v), scaling X = (u+v)*x:
    Q1 = (u+v)^2 - X^2   = (u+v - X)(u+v + X)    [roots: +(u+v), -(u+v)]
    Q2 = X^2 + (u+v)^2   = (X - i(u+v))(X + i(u+v)) [roots: +i(u+v), -i(u+v)]
    Q3 = X^2 + (u-v)^2   = (X - i(u-v))(X + i(u-v)) [roots: +i(u-v), -i(u-v)]
  With EXACT algebraic identities on C_{u, v}:
    Q1 = sqfree(u*v) * sq,   Q2 = sqfree(2*S) * sq,   Q3 = 2 * sq!
  The 3 pair-quartics are:
    Q2*Q3 = E_0 (exact rank 1 on (14, 1)!),
    Q1*Q3 = E_2 (EXACT RANK 1 ON (13, 4)!!),
    Q1*Q2 = E_1!
  AND the 15 pairs of dropped roots {d1, d2} give 15 EVEN-DEGREE (4-root) elliptic curves over Q(i)!
  1. First test E_2-pinned H_2 (drop 1 root from Q1 and 1 root from Q3!) on (13, 4) [S=185]!!
     Compute EXACT Full P^3 Sel^2(Q(i)) + exact (1+i)-adic P^3 obstruction on ALL cosets of E_2(Q)/2E_2(Q)!
  2. Also test ALL 15 4-root covers of H_2 over Q(i) on (13, 4), (11, 8), and (10, 1) at X_deg = u - v!
"""
import itertools, math, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import minimize_r1_r2
from certify_v10_frontier_progress import exact_p3_pi2
from check_full_2selmer_58_61_65 import full_2selmer_P3_Q
from deep_audit_41_to_65 import sqfree_int
from deep_descent_d5_10_13 import gmul, gadd, gsub, gnorm

Qi = QuadUFD(-1)


def test_E2_pinned_H2_13_4():
    print("=" * 90)
    print("1. FIBER (13, 4) [S=185] — E_2-PINNED 4-ROOT DEGREE-4 COVER OF H_2 = X_{E4,E5} OVER Q(i)!!")
    print("=" * 90, flush=True)
    u, v = 13, 4
    S = 185
    # On H_2(13, 4) with X = 17*x = 17*(w^2 - 208)/(w^2 + 208):
    #   Q1 = 17^2 - X^2 = 52 * sq = 13 * sq  (since u*v = 52 = 4*13!)
    #   Q2 = X^2 + 17^2 = 2*185 * sq = 370 * sq
    #   Q3 = X^2 + 9^2  = 2 * sq
    # Pair-quartic Q1*Q3: 26 * Y^2 = (17^2 - X^2)*(X^2 + 9^2)  <-- THIS IS E_2(13, 4) [EXACT Q-RANK = 1!!]!
    # Check at X = 9 (deg pt w = 2u = 26 -> 17*(676-208)/(676+208) = 17*468/884 = 9!):
    #   Q1(9) = 289 - 81 = 208 = 13 * 4^2
    #   Q2(9) = 81 + 289 = 370 = 370 * 1^2
    #   Q3(9) = 81 + 81  = 162 = 2 * 9^2
    #   Q1(9)*Q3(9) = 208*162 = 26 * 1296 = 26 * 36^2!!
    # Let's compute the EXACT Jacobian E_J of Q1*Q3: Y^2 = 26*(17^2 - X^2)*(X^2 + 9^2) with O = (9, 26*36)!
    # Check ALL 15 4-root Q(i) covers of H_2(13, 4) at X_deg = +9 (TrueSel2 + exact (1+i)-adic P^3!):
    roots = [(17, 0), (-17, 0), (0, 17), (0, -17), (0, 9), (0, -9)]
    rnames = ["+17", "-17", "+17i", "-17i", "+9i", "-9i"]
    print("\n  Checking ALL 15 4-root Q(i) covers of H_2(13, 4) at X_deg = +9 (TrueSel2 + exact (1+i)-adic P^3!):")
    # H_2 equation: (-13*185) * prod_{r in roots} (X - r) = sq  (since -1 * (X^2-17^2)*(X^2+17^2)*(X^2+9^2) * 13*185*4 = sq!)
    # Check at X = 9: prod (9 - r) = (81 - 289)*(81 + 289)*(81 + 81) = (-208)*(370)*(162) = -13*185 * (4*18*...)^2!
    # So lead_sf = -13*185 = -2405!
    for i, j in itertools.combinations(range(6), 2):
        d1, d2 = roots[i], roots[j]
        kept = [roots[k] for k in range(6) if k not in (i, j)]
        gam_raw = gmul((-2405, 0), gmul(gsub((9, 0), d1), gsub((9, 0), d2)))
        gam = Qi.sqfree(gam_raw)
        c1, c2, c3, c4 = kept
        R1_raw = gmul(gam, gmul(gsub(c4, c3), gsub(c2, c1)))
        R2_raw = gmul(gam, gmul(gsub(c4, c2), gsub(c3, c1)))
        r1m, r2m, _ = minimize_r1_r2(R1_raw, R2_raw)
        rk_old, sel2, R1, R2 = full_2selmer_quad(Qi, r1m, r2m, f"H2_13_4_drop({rnames[i]},{rnames[j]})")
        tr = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], R1, R2)]
        rk_true = int(round(math.log2(len(tr)))) - 2
        tag = " *** JACKPOT <= 1!! ***" if rk_true <= 1 else ""
        print(f"    drop({rnames[i]:4s}, {rnames[j]:4s}) gam={str(gam):16s} | Sel2={rk_old} -> TrueSel2={rk_true}{tag}", flush=True)


def test_all15_H2_11_8_and_10_1():
    for u, v in [(11, 8), (10, 1)]:
        S = u*u + v*v
        upv, umv = u + v, u - v
        lead = -sqfree_int(Fraction(u * v * S))
        roots = [(upv, 0), (-upv, 0), (0, upv), (0, -upv), (0, umv), (0, -umv)]
        rnames = [f"+{upv}", f"-{upv}", f"+{upv}i", f"-{upv}i", f"+{umv}i", f"-{umv}i"]
        print(f"\n=== ALL 15 4-root Q(i) covers of H_2({u}, {v}) [S={S}] at X_deg = {umv} ===", flush=True)
        for i, j in itertools.combinations(range(6), 2):
            d1, d2 = roots[i], roots[j]
            kept = [roots[k] for k in range(6) if k not in (i, j)]
            gam = Qi.sqfree(gmul((lead, 0), gmul(gsub((umv, 0), d1), gsub((umv, 0), d2))))
            c1, c2, c3, c4 = kept
            R1_raw = gmul(gam, gmul(gsub(c4, c3), gsub(c2, c1)))
            R2_raw = gmul(gam, gmul(gsub(c4, c2), gsub(c3, c1)))
            r1m, r2m, _ = minimize_r1_r2(R1_raw, R2_raw)
            rk_old, sel2, R1, R2 = full_2selmer_quad(Qi, r1m, r2m, f"H2_{u}_{v}")
            tr = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], R1, R2)]
            rk_true = int(round(math.log2(len(tr)))) - 2
            tag = " *** JACKPOT <= 1!! ***" if rk_true <= 1 else ""
            print(f"    drop({rnames[i]:4s}, {rnames[j]:4s}) gam={str(gam):16s} | Sel2={rk_old} -> TrueSel2={rk_true}{tag}", flush=True)


if __name__ == "__main__":
    test_E2_pinned_H2_13_4()
    test_all15_H2_11_8_and_10_1()
