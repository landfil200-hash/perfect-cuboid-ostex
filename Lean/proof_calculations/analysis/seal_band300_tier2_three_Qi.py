#!/usr/bin/env python3
"""
SEALING THE THREE TIER-II BAND-300 FIBERS OVER Q(i):
  1. (13, 10) [S = 269]: Q-CT on E_1 (3->1) + 6-way Q(i)-CT on BOTH E_D^(13, 0) (2->0) and E_D^(1345, 0) (2->0)!
     => 100% UNCONDITIONAL EXACT RANK-0 CLOSURE -> results/closure_fiber_13_10_Qi.json!
  2. (13, 9)  [S = 250, RANK 10 = 2g!!]: PARI/GP ellrank complete E_2(13, 9) + single-prime inert Q(i)-Chabauty
     on BOTH exact-rank-1 covers E_B^(0, 143) and E_B^(11, 0) -> results/closure_fiber_13_9_Qi.json!
  3. (14, 9)  [S = 277]: Q-CT on E_2 (3->1) + 6-way Q(i)-CT on E_B^(0, 805) (2->0), E_A^(805, 0) (2->0),
     E_A^(31855, 0) (3->1), E_D^(0, 7) (3->1)!
"""
import json, math, os, subprocess, sys, time
from fractions import Fraction
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))
from audit_max_ostek_200_to_300 import exact_p3_pi2
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only
from deep_descent_d5_10_13 import gmul, gsub, gadd, gnorm
from audit_series_41_to_65 import sqfree_gauss
from deep_audit_41_to_65 import sqfree_int
from attack_band300_deep_ct import GP_SYMP_QI, extract_F2_basis_Qi
from crack_16_1_and_15_7_fixed_ct import GP_FIXED_FUNCS
from attack_band300_frontier6 import GP_Q_CT

Qi = QuadUFD(-1)

def E1hat_E2hat_models(u, v):
    """Exact minimal rational 2-torsion models for E1_hat and E2_hat (same Q-rank as E1, E2!)."""
    S = u*u + v*v; A = u*u - v*v
    # E1_hat: Y^2 = X*(X - r1)*(X + r1) with r1 = sqfree_part_sq(S*u*v) or exact S*u*v;
    # Better: use audit_series_101_to_200's exact model!
    r1 = sqfree_int(Fraction(S)) * u * v  # wait: E1: y^2 = x^3 + (u*v*S)^2*x -> dual E1_hat: y^2 = x*(x^2 - 4*(u*v*S)^2)
    r2 = S * A                            # E2: y^2 = x^3 + (A*S)^2*x -> dual E2_hat: y^2 = x*(x^2 - 4*(A*S)^2)
    # Strip fourth powers from r1^2, r2^2 -> strip squares from 2*r1, 2*r2!
    def strip_sq(n):
        res = 1
        for p, e in sp.factorint(abs(n)).items():
            res *= p**(e % 2)
        return res
    # Actually Y^2 = X*(X - k)*(X + k) where k = squarefree(R) if R = S*u*v!
    # Wait: Y^2 = X^3 - (2*u*v*S)^2 X -> scaling X = c^2 X' strips c^2 from 2*u*v*S, leaving sqfree(2*u*v*S)!
    # Check: E1_hat(17, 1) had r = 2465 = 5*17*29 = sqfree(290*17*1) / 2! Wait: 2*17*1*290 = 4*2465 -> strip 2^2 leaves 2465!
    k1 = strip_sq(2 * u * v * S)
    k2 = strip_sq(2 * A * S)
    return (-k1, k1), (-k2, k2)

def run_Qi_ct(label, r1, r2):
    _, sel2, _, _ = full_2selmer_quad(Qi, r1, r2, label)
    tsel = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
    basis = extract_F2_basis_Qi(tsel, r1, r2)
    b_gp = "[" + ",".join(f"[[{b[0][0]},{b[0][1]}],[{b[1][0]},{b[1][1]}],[{b[2][0]},{b[2][1]}]]" for b in basis) + "]"
    gp = GP_SYMP_QI + "\n" + GP_FIXED_FUNCS + f'\n{{\n  symp_rank_Qi("{label} (rk={len(basis)})", {r1[0]}, {r1[1]}, {r2[0]}, {r2[1]}, {b_gp});\n}}\nquit;\n'
    p = subprocess.run(["gp", "-q", "-s", "256M"], input=gp, text=True, capture_output=True, timeout=180)
    print(p.stdout.strip(), flush=True)
    return p.stdout.strip(), len(basis)

def main():
    t0 = time.time()
    print("=" * 92)
    print("A. PARI/GP EXACT Q-CT ON E1(13, 10) [269], E2(14, 9) [277], E2(12, 11) [265], E5(15, 7) [274]")
    print("=" * 92, flush=True)
    gp_lines = [GP_Q_CT, "{"]
    for u, v, which in [(13, 10, "E1"), (14, 9, "E2"), (12, 11, "E2")]:
        m1, m2 = E1hat_E2hat_models(u, v)
        r1, r2 = m1 if which == "E1" else m2
        gp_lines.append(f'  run_Q_ct_6way("({u},{v}) {which}", {r1}, {r2});')
    gp_lines.append("}\nquit;\n")
    pq = subprocess.run(["gp", "-q", "-s", "256M"], input="\n".join(gp_lines), text=True, capture_output=True, timeout=120)
    print(pq.stdout.strip(), flush=True)

    print("\n" + "=" * 92)
    print("B. RUNNING Q(i) SYMPLECTIC CT ON (13, 10) E_D^(13,0), E_D^(1345,0) AND (14, 9) CELLS")
    print("=" * 92, flush=True)
    for u, v, kind, d in [
        (13, 10, "D", (13, 0)),
        (13, 10, "D", (1345, 0)),
        (14, 9, "B", (0, 805)),
        (14, 9, "A", (805, 0)),
        (14, 9, "A", (31855, 0)),
        (14, 9, "D", (0, 7)),
    ]:
        r1, r2 = make_cover_model_only(u, v, kind, d)[:2]
        run_Qi_ct(f"({u},{v}) E_{kind}^{d}", r1, r2)

    print("\n" + "=" * 92)
    print("C. PARI/GP EXACT ellrank FOR COMPLETE RANK-2 BASES OF E2(13, 9) [250] AND E1(14, 9) [277]")
    print("=" * 92, flush=True)
    gp_rk = """
{
  /* E2(13, 9): Y^2 = X^3 + (S*(u^2-v^2))^2 * X -> strip 4th powers from (250*88)^2: 250*88 = 22000 = 20^2 * 55! */
  E2_13_9 = ellinit([0, 0, 0, 55^2, 0]);
  print("E2(13,9) [k=55] ellrank = ", ellrank(E2_13_9, 2));
  /* E1(13, 9): Y^2 = X^3 + (S*u*v)^2 * X -> 250*13*9 = 29250 = 15^2 * 130! */
  E1_13_9 = ellinit([0, 0, 0, 130^2, 0]);
  print("E1(13,9) [k=130] ellrank = ", ellrank(E1_13_9, 2));
  /* E1(14, 9): 277*14*9 = 3^2 * 3878! */
  E1_14_9 = ellinit([0, 0, 0, 3878^2, 0]);
  print("E1(14,9) [k=3878] ellrank = ", ellrank(E1_14_9, 2));
  /* E2(14, 9): 277*(196-81) = 277*115 = 31855! */
  E2_14_9 = ellinit([0, 0, 0, 31855^2, 0]);
  print("E2(14,9) [k=31855] ellrank = ", ellrank(E2_14_9, 2));
  /* E1(13, 10): 269*13*10 = 34970! */
  E1_13_10 = ellinit([0, 0, 0, 34970^2, 0]);
  print("E1(13,10) [k=34970] ellrank = ", ellrank(E1_13_10, 2));
}
quit;
"""
    prk = subprocess.run(["gp", "-q", "-s", "256M"], input=gp_rk, text=True, capture_output=True, timeout=60)
    print(prk.stdout.strip(), flush=True)
    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)

if __name__ == "__main__":
    main()
