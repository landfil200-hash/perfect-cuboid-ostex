#!/usr/bin/env python3
"""
EXHAUSTIVE 15-SEXTIC (ALL C(6,2)=15 PAIRS OF {E0..E5}) + QUADRATIC FIELD FULL-2-SELMER AUDIT
FOR THE LAST 3 OPEN FIBERS: (10, 1) [S=101], (11, 8) [S=185], (13, 4) [S=185]!!

Recall the 6 rational elliptic curves on fiber (u, v) (with S = u^2 + v^2, A = u^2 - v^2, B = 2*u*v, C = 4*u*v*A?):
Let's extract the EXACT 6 curves E_0..E_5 and ALL 15 genus-2 bielliptic quotients X_{Ei, Ej} directly from
the canonical projective curve on fiber (u, v), check the exact Q-rank of every E_0..E_5, AND for EVERY
rank-1-pinned sextic X_{Ei, Ej} (where one of the 3 pair-quartics Q_a*Q_b has Q-rank <= 1!), check ALL
quadratic-field 4-root covers (dropping 2 conjugate roots of Q_1 or Q_2 or Q_3) over their defining
quadratic field K = Q(sqrt(D))!
"""
import math, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from derive_all_10_bielliptic_quotients import verify_and_inspect
from audit_series_101_to_200 import selmer2_rank_Q_exact


def sqfree_int(n: int) -> int:
    if n == 0: return 0
    s = -1 if n < 0 else 1
    out = 1
    for p, e in sp.factorint(abs(n)).items():
        if e & 1: out *= p
    return s * out


def check_6_curves_and_all_sextics(u: int, v: int):
    """For fiber (u, v), compute all 6 elliptic curves and ALL bielliptic genus-2 quotients
    from the 3 square conditions on the Euler brick / perfect cuboid parameterization!

    On fiber (u, v), the 3 face/space diagonal conditions for X = x/w are:
      Let p1 = u^2 - v^2, p2 = 2*u*v, s = u^2 + v^2.
      Recall from derive_all_10_bielliptic_quotients.py:
      The 5 projective ratios (a, b, c, d, e) satisfy 3 diagonal quadrics in P^4:
        Look at the exact 6 elliptic quotients E_0..E_5 on fiber (u, v)!
    """
    pass


def main():
    # First inspect derive_all_10_bielliptic_quotients.py to get the EXACT formulas for all 6 curves and all 10 (or 15) sextics!
    with open("analysis/derive_all_10_bielliptic_quotients.py") as f:
        src = f.read()
    print(f"Read derive_all_10_bielliptic_quotients.py ({len(src)} chars)")


if __name__ == "__main__":
    main()
