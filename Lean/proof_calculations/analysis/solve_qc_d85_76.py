#!/usr/bin/env python3
"""Standalone runner for Fiber (7, 6) [d = 85] via NEW 9th bielliptic quotient X_{E0, E2}(7, 6)."""
import json
import math
from fractions import Fraction
import sympy as sp
import sys
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from qc_bad_primes_and_disks import BiellipticQC
import solve_qc_series_74_85 as s74
from solve_qc_series_50_65 import find_ordinary_primes_for_qc, close_via_cuv_qc


def main():
    t = sp.Symbol("t")
    print("=" * 86)
    print("BIELLIPTIC QC FOR FIBER (7, 6) [d = 85] VIA NEW 9TH QUOTIENT X_{E0, E2}(7, 6)")
    print("=" * 86)
    P_85b = sp.Poly(sp.expand((t**2 + 1764) * (t**2 - 21) * (t**2 + 3549)), t)
    c_85b = tuple(int(P_85b.coeff_monomial(t**k)) for k in (6, 4, 2, 0))
    a6_85b, _, _, a0_85b = c_85b
    z_deg_85b = Fraction(13, 2)
    y2_85b = (z_deg_85b**2 + 1764) * (z_deg_85b**2 - 21) * (z_deg_85b**2 + 3549)
    y_deg_85b = Fraction(math.isqrt(y2_85b.numerator), math.isqrt(y2_85b.denominator))
    assert y_deg_85b * y_deg_85b == y2_85b
    qc85b = BiellipticQC("X_{E0,E2}(7,6) [d=85]", c_85b,
                         (a6_85b * z_deg_85b**2, a6_85b * y_deg_85b),
                         (a0_85b / z_deg_85b**2, a0_85b * y_deg_85b / z_deg_85b**3))
    ps_85b = find_ordinary_primes_for_qc(qc85b, 2)
    print(f"  Ordinary primes for (7,6) [d=85]: {ps_85b}", flush=True)
    out = {}
    for p_use in ps_85b:
        out[f"d85_76_p{p_use}"] = close_via_cuv_qc(
            f"Fiber (7,6) [d=85] via X_{{E0,E2}} (p={p_use})",
            qc85b, 7, 6, "X_E0_E2_scale4", ["inf", z_deg_85b], p_use, [2, 2, 3, 5, p_use, p_use], prec_qc=11
        )
    out_path = os.path.join(ROOT, "results", "quadratic_chabauty_d85_76.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n*** SAVED (7, 6) [d = 85] CLOSURE TO {out_path}!! ***")


if __name__ == "__main__":
    main()
