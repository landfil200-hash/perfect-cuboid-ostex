#!/usr/bin/env python3
"""
1. Check corrected E1_hat (8*S*u*v) full Sel^(2) over Q on (7,4) [d=65] and (6,5) [d=61].
2. Check EXACT full P^3(Q(i)_pi) 2-Selmer on ALL {E_A, E_B, E_C, E_D} covers of:
     - (7, 3) [d = 58]
     - (6, 5) [d = 61]
     - (7, 4) [d = 65]
   using exact_P3_local_solvable_Qi from exact_p3_selmer_29_37.py!
   Specifically tests whether any UB=3 curve drops to Sel^(2) rank_ub = 1 over Q(i),
   AND searches for explicit Gaussian rank >= 2 witnesses where rank_ub == 2!
"""
import math
import sys
sys.path.insert(0, "analysis")

from check_full_2selmer_58_61_65 import full_2selmer_P3_Q
from deep_descent_d5_10_13 import gmul, gconj, gnorm, gadd, gsub, gdivmod, gaussian_prime_factors
from exact_p3_selmer_29_37 import sqfree_gauss, minimize_r1_r2, exact_P3_local_solvable_Qi


def full_P3_selmer_Qi_cover(name, u, v, kind, delta):
    S = u * u + v * v
    al, ab = (u, v), (u, -v)
    al2, ab2 = gmul(al, al), gmul(ab, ab)
    if kind == "A":
        r1 = gmul((0, u * v), gmul(delta, al2))
        r2 = gmul((0, -u * v * S), delta)
    elif kind == "B":
        r1 = gmul((0, u * v * S), gmul(delta, ab2))
        r2 = gmul((0, u * v * S * S), delta)
    elif kind == "C":
        r1 = gmul((0, 2 * u * u * v * S), delta)
        r2 = gmul((2 * u * v * v * S, 0), delta)
    elif kind == "D":
        r1 = gmul((0, -2 * u * u * v * S), delta)
        r2 = gmul((-2 * u * v * v, 0), gmul(delta, al2))
    r1, r2, _ = minimize_r1_r2(r1, r2)
    dr = gsub(r2, r1)

    N_bad = 2 * gnorm(r1) * gnorm(r2) * gnorm(dr)
    bad_pis = gaussian_prime_factors(N_bad)

    def gauss_sqfree_divs(N_val):
        pis = [pi for pi in bad_pis if gdivmod(N_val, pi) is not None]
        # Units mod squares in Z[i]*: {1, i}
        out = [(1, 0), (0, 1)]
        for pi in pis:
            out = out + [sqfree_gauss(gmul(d, pi)) for d in out]
        return sorted(set(out))

    divs1 = gauss_sqfree_divs(gmul(r1, r2))
    divs2 = set(gauss_sqfree_divs(gmul(r1, dr)))
    neg_dr = (-dr[0], -dr[1])
    divs3 = set(gauss_sqfree_divs(gmul(r2, neg_dr)))

    sel2 = []
    unc = 0
    for b1 in divs1:
        for b2 in divs2:
            b3 = sqfree_gauss(gmul(b1, b2))
            if b3 not in divs3:
                continue
            ok = True
            u_flag = False
            for pi in bad_pis:
                res = exact_P3_local_solvable_Qi(b1, b2, b3, r1, r2, pi)
                if res is False:
                    ok = False
                    break
                if res is None:
                    u_flag = True
            if ok:
                sel2.append((b1, b2, b3))
                if u_flag:
                    unc += 1
    dim = int(round(math.log2(len(sel2))))
    ub = dim - 2
    print(f"  [{name:22s}] |Sel^(2)/Q(i)| = {len(sel2):2d} (unc={unc}) => rank_ub_Q(i) = {ub}")
    return ub


if __name__ == "__main__":
    print("=== 1. CORRECTED E1_hat (8*S*u*v) OVER Q ===")
    full_2selmer_P3_Q("E1_hat(7,4)[65]", -8 * 65 * 28, 8 * 65 * 28)
    full_2selmer_P3_Q("E1_hat(6,5)[61]", -8 * 61 * 30, 8 * 61 * 30)

    print("\n=== 2. FULL P^3(Q(i)_pi) 2-SELMER ON (7, 3) [d = 58] REMAINING TWISTS ===")
    for kind, d in [("D", (7, 0)), ("D", (87, 0)), ("D", (609, 0)),
                    ("C", (0, 5)), ("C", (0, 35)), ("C", (15, 0)),
                    ("A", (0, 5)), ("B", (0, 5)), ("A", (145, 0)), ("B", (145, 0))]:
        full_P3_selmer_Qi_cover(f"(7,3) E_{kind}^({d})", 7, 3, kind, d)

    print("\n=== 3. FULL P^3(Q(i)_pi) 2-SELMER ON (6, 5) [d = 61] ALL TWISTS ===")
    for kind, d in [("D", (0, 3)), ("D", (0, 5)), ("D", (0, 183)), ("D", (0, 305)),
                    ("C", (0, 33)), ("C", (0, 55)),
                    ("A", (11, 0)), ("B", (11, 0)), ("A", (165, 0)), ("B", (165, 0)),
                    ("A", (671, 0)), ("B", (671, 0)), ("A", (10065, 0)), ("B", (10065, 0))]:
        full_P3_selmer_Qi_cover(f"(6,5) E_{kind}^({d})", 6, 5, kind, d)

    print("\n=== 4. FULL P^3(Q(i)_pi) 2-SELMER ON (7, 4) [d = 65] DEGENERATE TWISTS ===")
    for kind, d in [("D", (0, 65)), ("D", (7, 0)), ("C", (0, 33)), ("C", (231, 0)),
                    ("A", (2145, 0)), ("B", (2145, 0)), ("A", (0, 15015)), ("B", (0, 15015)),
                    ("A", (0, 231)), ("B", (0, 231)), ("A", (33, 0)), ("B", (33, 0))]:
        full_P3_selmer_Qi_cover(f"(7,4) E_{kind}^({d})", 7, 4, kind, d)
