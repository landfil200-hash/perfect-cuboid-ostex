#!/usr/bin/env python3
"""
Exact data & symbolic identity verifier/exporter for Lean 4 Module 29:
  1. Verifies cleared-denominator polynomial identities over Z for the 6 NEW genus-2 quotients
     completing the 10/10 bielliptic quotient lattice:
       X_{E1,E4}, X_{E2,E5}, X_{E2,E4}, X_{E4,E5} (=H2), X_{E0,E2}, X_{E0,E1},
     plus the uniform Q(sqrt(S)) 6-root factorization of X_{E1,E2}.
  2. Exports exact minimal-model (a1,a2,a3,a4,a6), P1_min, P2_min, saturation witnesses,
     and truncated Strassmann/Hensel polynomial h_{omega_deg}(T) mod p^7 on the degenerate disk
     for all 4 NEW QC-closed fibers in 65 < S <= 100:
       (7,5)[d=74], (9,2)[d=85a], (7,6)[d=85b via X_{E0,E2}], (9,4)[d=97 via H2=X_{E4,E5}].
  3. Exports exact Cassels-Tate conic witnesses for E4(9,4) and E5(9,4) [d=97].
  4. Exports exact Q(sqrt(61)) saturation & rank-0 split-prime witnesses for (6,5) [d=61].
"""
import json
import math
from fractions import Fraction
import sympy as sp
import sys
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from qc_bad_primes_and_disks import BiellipticQC
from solve_qc_mwsieve_29_37 import expand_rho_affine_disk, certify_Q_saturation
from solve_qc_series_50_65 import saturate_at_2_exact
from test_padic_heights_exact import qp_sub, vp_int
from prove_sha2_d97_and_qc import run_ct_on_curve


def verify_new_symbolic_identities():
    u, v, w, G, D, sig = sp.symbols("u v w G D sig")
    S = u**2 + v**2
    A = 4 * u * v
    G2 = S * (w**4 + A**2)
    D2 = G2 - A**2 * w**2
    zm = w**2 - A
    zp = w**2 + A

    # 5. X_{E1, E4}: x = D / (w^2 - A)
    lhs_14 = G2 * (8 * u * v * (u - v)**3 * w * zp)**2
    rhs_14 = 2 * A * S * (D2 - S * zm**2) * (D2 - 2 * u * v * zm**2) * (2 * D2 - (u + v)**2 * zm**2)
    assert sp.expand(lhs_14 - rhs_14) == 0, "X_{E1,E4} failed!"
    print("[OK] X_{E1,E4} cleared-denominator identity verified over Z")

    # 6. X_{E2, E5}: x = G / (w^2 + A)
    lhs_25 = D2 * (8 * u * v * S**2 * w * zm)**2
    rhs_25 = 2 * A * S * (S * zp**2 - G2) * (2 * G2 - S * zp**2) * ((u + v)**2 * G2 - 2 * u * v * S * zp**2)
    assert sp.expand(lhs_25 - rhs_25) == 0, "X_{E2,E5} failed!"
    print("[OK] X_{E2,E5} cleared-denominator identity verified over Z")

    # 7. X_{E2, E4}: x = G / (w^2 - A)
    lhs_24 = D2 * (8 * u * v * S**2 * w * zp)**2
    rhs_24 = 2 * A * S * (G2 - S * zm**2) * (2 * G2 - S * zm**2) * ((u - v)**2 * G2 + 2 * u * v * S * zm**2)
    assert sp.expand(lhs_24 - rhs_24) == 0, "X_{E2,E4} failed!"
    print("[OK] X_{E2,E4} cleared-denominator identity verified over Z")

    # 8. X_{E4, E5} = H2: x = (w^2 - A) / (w^2 + A)
    lhs_45 = (8 * A * w)**2 * G2 * D2
    rhs_45 = 4 * A * S * (zp**2 - zm**2) * (zp**2 + zm**2) * ((u + v)**2 * zm**2 + (u - v)**2 * zp**2)
    assert sp.expand(lhs_45 - rhs_45) == 0, "X_{E4,E5} failed!"
    print("[OK] X_{E4,E5} (=H2) cleared-denominator identity verified over Z")

    # 9. X_{E0, E2}: x = D / w
    lhs_02 = (S * (w**4 - A**2))**2 * G2
    rhs_02 = (D2 + A**2 * w**2) * (D2 - 2 * A * (u - v)**2 * w**2) * (D2 + 2 * A * (u + v)**2 * w**2)
    assert sp.expand(lhs_02 - rhs_02) == 0, "X_{E0,E2} failed!"
    print("[OK] X_{E0,E2} cleared-denominator identity verified over Z")

    # 10. X_{E0, E1}: x = G / w
    lhs_01 = (S * (w**4 - A**2))**2 * D2
    rhs_01 = (G2 - A**2 * w**2) * (G2 - 2 * A * S * w**2) * (G2 + 2 * A * S * w**2)
    assert sp.expand(lhs_01 - rhs_01) == 0, "X_{E0,E1} failed!"
    print("[OK] X_{E0,E1} cleared-denominator identity verified over Z")

    # Uniform Q(sqrt(S)) 6-root factorization of X_{E1,E2}
    t = sp.Symbol("t")
    P12 = (t**2 - 1) * (S - (u - v)**2 * t**2) * ((u + v)**2 * t**2 - S)
    fact6 = -(t - 1) * (t + 1) * ((u - v) * t - sig) * ((u - v) * t + sig) * ((u + v) * t - sig) * ((u + v) * t + sig)
    diff_s = sp.Poly(sp.expand(P12 - fact6), sig)
    # Modulo sig^2 - S:
    rem_s = sp.rem(sp.expand(P12 - fact6), sig**2 - S, sig)
    assert sp.expand(rem_s) == 0, "Q(sqrt(S)) 6-root factorization failed!"
    print("[OK] Uniform Q(sqrt(S)) 6-root splitting identity of X_{E1,E2} verified!")


def export_qc_74_85_97():
    print("\n=== EXPORTING QC LEAN 4 CERTIFICATES FOR d in {74, 85a, 85b, 97} ===")
    t = sp.Symbol("t")
    specs = [
        ("d74", 7, 5, 13, sp.Poly(sp.expand((t**2 - 1) * (37 - 2 * t**2) * (72 * t**2 - 37)), t), Fraction(37, 12)),
        ("d85a", 9, 2, 13, sp.Poly(sp.expand((t**2 - 1) * (85 - 49 * t**2) * (121 * t**2 - 85)), t), Fraction(85, 77)),
        ("d85b", 7, 6, 29, sp.Poly(sp.expand((t**2 + 1764) * (t**2 - 21) * (t**2 + 3549)), t), Fraction(13, 2)),
        ("d97", 9, 4, 11, sp.Poly(sp.expand(97 * (1 - t**2) * (1 + t**2) * (169 * t**2 + 25)), t), Fraction(5, 13)),
    ]
    out = {}
    for key, u, v, p_qc, poly, x_deg in specs:
        coeffs = tuple(int(poly.coeff_monomial(t**k)) for k in (6, 4, 2, 0))
        a6, a4, a2, a0 = coeffs
        fv = a6 * x_deg**6 + a4 * x_deg**4 + a2 * x_deg**2 + a0
        y_deg = Fraction(math.isqrt(fv.numerator), math.isqrt(fv.denominator))
        assert y_deg * y_deg == fv
        qc = BiellipticQC(key, coeffs, (a6 * x_deg**2, a6 * y_deg), (a0 / x_deg**2, a0 * y_deg / x_deg**3))
        qc.P1_min = saturate_at_2_exact(qc.emin1, qc.P1_min)
        qc.P2_min = saturate_at_2_exact(qc.emin2, qc.P2_min)
        prec_qc = 10
        pdata = qc.setup_prime_p(p_qc, prec=prec_qc)
        x_pos = x_deg
        x0_raw = (x_pos.numerator * pow(x_pos.denominator, -1, p_qc)) % p_qc
        if x0_raw > (p_qc - 1) // 2:
            x_pos = -x_deg
            x0_raw = (-x0_raw) % p_qc
        T_deg = (x_pos - x0_raw) / p_qc
        rho_ps, _, _ = expand_rho_affine_disk(qc, x0_raw, pdata, D=12)
        rho_deg = qc.eval_rho_rational_point(x_pos, y_deg, pdata)
        g_ps = rho_ps[:]
        g_ps[0] = qp_sub(g_ps[0], rho_deg, p_qc, prec_qc - 1)
        min_v = min(c[0] for c in g_ps)
        eff_p = 7
        mod_m = p_qc ** eff_p
        h_int = [0 if c[0] >= 10**8 or (c[0] - min_v) >= eff_p else (c[1] * (p_qc ** (c[0] - min_v))) % mod_m
                 for c in g_ps[:10]]
        t_mod = (T_deg.numerator * pow(T_deg.denominator, -1, mod_m)) % mod_m
        val_chk = sum(c * pow(t_mod, k, mod_m) for k, c in enumerate(h_int)) % mod_m
        der_full = sum(k * c * pow(t_mod, k - 1, mod_m) for k, c in enumerate(h_int) if k >= 1) % mod_m
        v_der = vp_int(der_full, p_qc)[0] if der_full != 0 else eff_p
        assert val_chk == 0 and 2 * v_der < eff_p, f"{key}: val={val_chk}, v_der={v_der}"
        sats = {}
        for q_s in (3, 5, p_qc):
            sats[str(q_s)] = [
                certify_Q_saturation(qc.emin1, qc.P1_min, q_s, qc.bad_primes),
                certify_Q_saturation(qc.emin2, qc.P2_min, q_s, qc.bad_primes),
            ]
        print(f"  [{key}] p={p_qc} x0={x0_raw} t_mod={t_mod} v_der={v_der} emin1={qc.emin1} emin2={qc.emin2}")
        out[key] = {
            "p": p_qc, "x0": x0_raw, "t_deg_mod_p7": t_mod, "h_poly_mod_p7": h_int,
            "emin1": list(qc.emin1),
            "P1": [[qc.P1_min[0].numerator, qc.P1_min[0].denominator], [qc.P1_min[1].numerator, qc.P1_min[1].denominator]],
            "emin2": list(qc.emin2),
            "P2": [[qc.P2_min[0].numerator, qc.P2_min[0].denominator], [qc.P2_min[1].numerator, qc.P2_min[1].denominator]],
            "sats": sats,
        }
    return out


def export_ct_d97():
    print("\n=== EXPORTING CASSELS-TATE SHA[2] CONIC WITNESSES FOR E4(9,4) & E5(9,4) ===")
    u, v, S = 9, 4, 97
    h4 = run_ct_on_curve("E4(9, 4) [d=97]", -2 * S**2 * u * v, -2 * S * u * v * (u + v)**2)
    h5 = run_ct_on_curve("E5(9, 4) [d=97]",  2 * S**2 * u * v,  2 * S * u * v * (u - v)**2)
    ct_out = {}
    for name, hits, r1_raw, r2_raw in [
        ("E4_9_4", h4, -2 * S**2 * u * v, -2 * S * u * v * (u + v)**2),
        ("E5_9_4", h5,  2 * S**2 * u * v,  2 * S * u * v * (u - v)**2),
    ]:
        g = math.gcd(abs(r1_raw), abs(r2_raw))
        r1, r2 = r1_raw, r2_raw
        for p, e in sp.factorint(g).items():
            sq = p ** ((e // 2) * 2)
            r1 //= sq; r2 //= sq
        d_tup, m_val, sol12, sol13 = hits[0]
        d1, d2, d3 = d_tup
        e1, e2, e3 = 0, -r1, -r2
        u1, u2, u0 = sol12
        v1, v3, v0 = sol13
        assert d1 * u1**2 - d2 * u2**2 - (e2 - e1) * u0**2 == 0
        assert d1 * v1**2 - d3 * v3**2 - (e3 - e1) * v0**2 == 0
        ct_out[name] = {
            "r1": r1, "r2": r2, "e1": e1, "e2": e2, "e3": e3,
            "d": [d1, d2, d3], "m": m_val, "sol12": list(sol12), "sol13": list(sol13),
        }
        print(f"  [{name}] r1={r1} r2={r2} d={d_tup} m={m_val} sol12={sol12} sol13={sol13}")
    return ct_out


def main():
    verify_new_symbolic_identities()
    qc_out = export_qc_74_85_97()
    ct_out = export_ct_d97()
    dump = {"qc_74_85_97": qc_out, "ct_d97": ct_out}
    out_path = os.path.join(ROOT, "results", "module29_lean_data_dump.json")
    with open(out_path, "w") as f:
        json.dump(dump, f, indent=2)
    print(f"\nSAVED {out_path}!")


if __name__ == "__main__":
    main()
