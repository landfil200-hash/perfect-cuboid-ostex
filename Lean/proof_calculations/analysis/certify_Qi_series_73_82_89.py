#!/usr/bin/env python3
"""
Rigorous Q(i)-Chabauty + Mordell-Weil CRT Sieve + Prime Saturation + Rank-0 Selmer
Certificates for the THREE Q(i)-closable fibers in Series 65 < S <= 100:
  1. Fiber (8, 3) [S = d = 73]:
       - Rank-0 covers: E_A^(165) and E_A^(12045) (2-isogeny rank_ub = 0!)
       - Rank-1 covers: E_B^(55) [degenerate w=16, 6] and E_B^(4015) [2nd generator or find_Qi_generator]
  2. Fiber (9, 1) [S = d = 82]:
       - All 4 admissible pairs covered by Rank-1 curves:
         E_A^(5i), E_A^(5), E_A^(205i), E_A^(205) (all min_ub = 1!)
  3. Fiber (8, 5) [S = d = 89]:
       - E2(8, 5) has EXACT full S1/S2 image pinning delta_2 in {39i, 195i} (only 2 values!),
         and BOTH E_C^(39i) and E_C^(195i) have min_ub = 1 -> just TWO curves close 100% of d = 89!
"""
import json
import math
from fractions import Fraction
import sympy as sp
import sys
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from certify_Qi_series_41_53_65 import certify_twist_general, make_cover_model_only, minimize_r1_r2
from deep_descent_d5_10_13 import gmul, gadd, gsub
from rigorous_closure_2_1_3_1_3_2 import two_isogeny_descent_Qi_exact
from deep_audit_41_to_65 import find_full_2selmer_generators_Q, sqfree_int
from audit_series_41_to_65 import sqfree_gauss


def certify_rank0_Qi(name, u, v, kind, delta):
    r1, r2, scale, shift = make_cover_model_only(u, v, kind, delta)
    r1m, r2m, _ = minimize_r1_r2(r1, r2)
    centers = [(r1m, r2m), ((-r1m[0], -r1m[1]), gsub(r2m, r1m)), ((-r2m[0], -r2m[1]), gsub(r1m, r2m))]
    ubs = [two_isogeny_descent_Qi_exact(gadd(s1, s2), gmul(s1, s2), name)["rank_ub"] for s1, s2 in centers]
    assert min(ubs) == 0, f"{name}: expected rank_ub=0, got {ubs}"
    print(f"  [RANK 0 OK] {name}: min_ub = 0 {ubs} (r1={r1m}, r2={r2m})", flush=True)
    return {"name": name, "u": u, "v": v, "kind": kind, "delta": list(delta),
            "r1": list(r1m), "r2": list(r2m), "ubs": ubs, "rank": 0}


def find_w_for_twist(u, v, which_E, target_delta):
    """Find rational w_Q (if any) from E1 or E2 rational points whose twist equals target_delta."""
    S = u * u + v * v
    B1 = 4 * S * u * v
    al, ab = (u, v), (u, -v)
    ab2 = gmul(ab, ab)
    d_sf_S = sqfree_int(Fraction(S))
    if which_E == "E1":
        a, b = 0, B1 * B1
        base_pts = [(Fraction(4 * S * u * u), Fraction(8 * S * S * u * u)),
                    (Fraction(4 * S * v * v), Fraction(8 * S * S * v * v))]
    else:
        a, b = -16 * u * u * v * v, B1 * B1
        base_pts = [(Fraction(4 * S * u * u), Fraction(8 * S * u * u * (u * u - v * v))),
                    (Fraction(4 * S * v * v), Fraction(8 * S * v * v * (u * u - v * v)))]
    des, f1, f2, pts2 = find_full_2selmer_generators_Q(f"{which_E}({u},{v})", a, b, max_xz=220)
    r2_root = gmul((0, 4 * u * v), ab2)
    for P in base_pts + list(f1.values()) + list(pts2.values()):
        if P is None or P[0] <= 0: continue
        if sqfree_int(P[0]) != d_sf_S: continue
        x_q = P[0] / S
        wn = math.isqrt(x_q.numerator)
        wd = math.isqrt(x_q.denominator)
        if wn * wn != x_q.numerator or wd * wd != x_q.denominator:
            continue
        w_f = Fraction(wn, wd)
        px, qx = P[0].numerator, P[0].denominator
        if which_E == "E1":
            psi = sqfree_gauss(gmul((qx, 0), (px, 4 * u * v * S * qx)))
        else:
            val = gsub((px, 0), gmul((qx, 0), r2_root))
            psi = sqfree_gauss(gmul((qx, 0), val))
        dl = sqfree_gauss(gmul(ab, psi))
        if dl == target_delta:
            return w_f
    return None


def main():
    pool = [p for p in sp.primerange(7, 240) if p % 4 == 3]
    certs = {}

    print("=" * 84)
    print("1. CERTIFYING FIBER (8, 3) [S = d = 73]")
    print("=" * 84)
    # Check degenerate w = 16 (= 2u) and w = 6 (= 2v) twists!
    certs["d73_EA_165_rank0"] = certify_rank0_Qi("(8,3) E_A^(165)", 8, 3, "A", (165, 0))
    certs["d73_EA_12045_rank0"] = certify_rank0_Qi("(8,3) E_A^(12045)", 8, 3, "A", (12045, 0))
    # For E_B^(55): check if w = 16 or w = 6 lands on it!
    for label, delta, w_try in [
        ("d73_EB_55", (55, 0), Fraction(16)),
        ("d73_EB_4015", (4015, 0), None),
    ]:
        print(f"  Certifying {label}...", flush=True)
        try:
            certs[label] = certify_twist_general(label, 8, 3, "B", delta, w_try, pool)
        except AssertionError:
            certs[label] = certify_twist_general(label, 8, 3, "B", delta, None, pool)
        print(f"  [OK] {label} certified.", flush=True)

    print("\n" + "=" * 84)
    print("2. CERTIFYING FIBER (9, 1) [S = d = 82]")
    print("=" * 84)
    for label, delta, w_try in [
        ("d82_EA_5i",   (0, 5),   Fraction(18)),
        ("d82_EA_5",    (5, 0),   None),
        ("d82_EA_205i", (0, 205), None),
        ("d82_EA_205",  (205, 0), None),
    ]:
        print(f"  Certifying {label}...", flush=True)
        try:
            certs[label] = certify_twist_general(label, 9, 1, "A", delta, w_try, pool)
        except AssertionError:
            certs[label] = certify_twist_general(label, 9, 1, "A", delta, None, pool)
        print(f"  [OK] {label} certified.", flush=True)

    print("\n" + "=" * 84)
    print("3. CERTIFYING FIBER (8, 5) [S = d = 89]")
    print("=" * 84)
    w_39i = find_w_for_twist(8, 5, "E2", (0, 39))
    w_195i = find_w_for_twist(8, 5, "E2", (0, 195))
    print(f"  Found rational w on E2(8,5): w(39i)={w_39i}, w(195i)={w_195i}", flush=True)
    for label, delta, w_try in [
        ("d89_EC_39i",  (0, 39),  w_39i),
        ("d89_EC_195i", (0, 195), w_195i),
    ]:
        print(f"  Certifying {label}...", flush=True)
        certs[label] = certify_twist_general(label, 8, 5, "C", delta, w_try, pool)
        print(f"  [OK] {label} certified.", flush=True)

    out_path = os.path.join(ROOT, "results", "chabauty_series_73_82_89_Qi_certs.json")
    with open(out_path, "w") as f:
        json.dump(certs, f, indent=2)
    print(f"\n*** SAVED ALL Q(i) CERTIFICATES FOR d IN {{73, 82, 89}} TO {out_path}!! ***")


if __name__ == "__main__":
    main()
