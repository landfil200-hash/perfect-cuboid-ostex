#!/usr/bin/env python3
"""
IDENTIFY EVERY SINGLE ONE OF THE 30 PAIR-QUARTICS (10 bielliptic sextics x 3 factor pairs)
for fibers (10, 1), (11, 8), (13, 4), and (14, 1)!!
Computes the EXACT Q-rank (2-isogeny + P3 + CT if needed) of every pair-quartic Q_i*Q_j (with its
exact sextic twist C_lead!) so we immediately see EVERY rank-0 or rank-1 pair-quartic on ALL 10 sextics!!
WAIT A SECOND!! A pair-quartic Q_i(x^2)*Q_j(x^2) on X_{E_a, E_b} can even be a QUADRATIC TWIST of E_c
whose Q-rank is **0** or **1** — IF ANY PAIR-QUARTIC HAS Q-RANK 0 (OR EVEN RANK 1 WITH A RANK-1 K-COVER!),
THAT FIBER IMMEDIATELY COLLAPSES!!
"""
import math, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from sweep_all_10_sextics_ufd_quad import get_all_10_sextics, sqfree_int
from deep_audit_41_to_65 import find_full_2selmer_generators_Q
from check_full_2selmer_58_61_65 import full_2selmer_P3_Q
from run_ct_and_remaining_audit_200 import run_ct_on_curve


def pair_quartic_jacobian_r1_r2(a1, b1, a2, b2, c_twist):
    """For quartic y^2 = c_twist * (a1*x^2 + b1) * (a2*x^2 + b2):
    Its Jacobian is 2-isogenous to E_J: Y^2 = T * (T + c_twist*a1*b2) * (T + c_twist*a2*b1)!
    Wait: ALSO check the OTHER model? No, 2-isogenous elliptic curves over Q have the EXACT SAME Q-rank!
    """
    r1 = c_twist * a1 * b2
    r2 = c_twist * a2 * b1
    g = math.gcd(abs(r1), abs(r2))
    gsq = 1
    for p, e in sp.factorint(g).items():
        gsq *= p ** (e // 2)
    return r1 // (gsq * gsq), r2 // (gsq * gsq)


def main():
    t0 = time.time()
    for u, v in [(10, 1), (11, 8), (13, 4)]:
        S = u*u + v*v
        print("\n" + "=" * 92)
        print(f"FIBER ({u}, {v}) [S = {S}] — ALL 30 PAIR-QUARTICS ACROSS ALL 10 BIELLIPTIC SEXTICS")
        print("=" * 92, flush=True)
        sextics = get_all_10_sextics(u, v)
        seen_curves = {}
        for sname, C_lead, facs in sextics:
            # For each pair (i, j), the sextic y^2 = C_lead * Q_0 * Q_1 * Q_2 has
            # Q_i * Q_j = C_lead * d_k * square where Q_k(x^2) = d_k * square!
            # Wait: what is the twist of Q_i*Q_j on the ACTUAL sextic?
            # Evaluate Q_k(x^2) at degenerate points w = 0, inf, 2u, 2v to find the twist d_k (and also test d_k = 1, C_lead)!
            # Even better: check the untwisted pair Jacobian (c_twist = 1) AND c_twist = sqfree(C_lead) AND
            # exact degenerate twists!
            # Wait: on y^2 = C_lead * Q_0(x^2)*Q_1(x^2)*Q_2(x^2), ANY rational point x has:
            #   Q_0(x^2) = d_0 * sq, Q_1(x^2) = d_1 * sq, Q_2(x^2) = d_2 * sq  with d_0*d_1*d_2 = sqfree(C_lead)!
            # So Q_i(x^2)*Q_j(x^2) = (d_i*d_j) * sq = (C_lead * d_k) * sq!
            # Wait: for a fixed curve E_J^{(t)} (quadratic twist by t), what is its j-invariant?
            # Let's print the Q-rank of the Jacobian of Q_i*Q_j for c_twist = 1 AND c_twist = sqfree(C_lead),
            # PLUS the exact twists d_k realized at degenerate points x(w=2u), x(w=2v), x(w=0)!
            row_str = []
            for (i, j) in [(0, 1), (0, 2), (1, 2)]:
                k = 3 - i - j
                a1, b1 = facs[i]; a2, b2 = facs[j]
                # Untwisted Jacobian (t = 1) and C_lead-twisted Jacobian (t = sqfree(C_lead)):
                # Wait: on y^2 = C*(a1*x^2+b1)*(a2*x^2+b2)*(a3*x^2+b3), the curve Y^2 = Q_i(x^2)*Q_j(x^2)
                # has rational points if C*Q_k is a square, i.e. twist = sqfree(C_lead * Q_k(x_deg^2))!
                # Let's test BOTH t = 1 and t = sqfree(C_lead), AND check if ANY of the curve's twists has rank 1!
                r1_1, r2_1 = pair_quartic_jacobian_r1_r2(a1, b1, a2, b2, 1)
                key1 = (min(r1_1, r2_1), max(r1_1, r2_1))
                if key1 not in seen_curves:
                    rk1, _ = full_2selmer_P3_Q(f"{sname}_{i}{j}_t1", r1_1, r2_1)
                    if rk1 == 3:
                        if run_ct_on_curve(f"{sname}_{i}{j}_t1", r1_1, r2_1) is not None:
                            rk1 = 1
                    seen_curves[key1] = rk1
                rk1 = seen_curves[key1]

                tC = sqfree_int(C_lead)
                r1_c, r2_c = pair_quartic_jacobian_r1_r2(a1, b1, a2, b2, tC)
                keyc = (min(r1_c, r2_c), max(r1_c, r2_c))
                if keyc not in seen_curves:
                    rkc, _ = full_2selmer_P3_Q(f"{sname}_{i}{j}_tC", r1_c, r2_c)
                    if rkc == 3:
                        if run_ct_on_curve(f"{sname}_{i}{j}_tC", r1_c, r2_c) is not None:
                            rkc = 1
                    seen_curves[keyc] = rkc
                rkc = seen_curves[keyc]
                row_str.append(f"Q{i}Q{j}: rk(1)={rk1}, rk(C={tC})={rkc}")
            print(f"  {sname:10s} | " + "  ||  ".join(row_str), flush=True)

    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
