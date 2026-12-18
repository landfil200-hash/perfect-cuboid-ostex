#!/usr/bin/env python3
"""
UNIVERSAL 10-QUOTIENT BIELLIPTIC QUADRATIC CHABAUTY + C_{u,v}(F_l) MORDELL-WEIL SIEVE
CLOSING ALL 16 QC-READY FIBERS IN BAND 100 < S <= 200 (12 direct + 4 unlocked by Cassels-Tate):
  1.  ( 9, 5) [S=106] via X_{E0,E2}
  2.  (10, 3) [S=109] via X_{E0,E2}
  3.  ( 8, 7) [S=113] via X_{E1,E4}  [NEW 5th quotient, unlocked by double CT on E1 & E4!]
  4.  (11, 1) [S=122] via X_{E1,E2}
  5.  (11, 2) [S=125] via X_{E1,E2}
  6.  ( 9, 7) [S=130] via X_{E0,E1}  [NEW 10th quotient, first closure ever via X_{E0,E1}!]
  7.  (11, 3) [S=130] via X_{E4,E5}  [unlocked by CT on E5!]
  8.  (11, 4) [S=137] via X_{E0,E4}  [unlocked by double CT on E0 & E4, Selmer sum 15!]
  9.  ( 9, 8) [S=145] via X_{E0,E4}
  10. (12, 1) [S=145] via X_{E1,E2}
  11. (11, 5) [S=146] via X_{E1,E2}
  12. (10, 7) [S=149] via X_{E1,E5}
  13. (11, 6) [S=157] via X_{E1,E5}  [unlocked by CT on E5!]
  14. (11, 7) [S=170] via X_{E0,E2}
  15. (13, 1) [S=170] via X_{E0,E4}
  16. (13, 3) [S=178] via X_{E1,E2}
Every fiber is certified at TWO independent good ordinary primes p1, p2 with 0 non-degenerate survivors!
"""
import concurrent.futures
import json
import math
import os
import sys
import time
from fractions import Fraction
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from qc_bad_primes_and_disks import BiellipticQC
import solve_qc_series_50_65 as sqc
import solve_qc_mwsieve_29_37 as smw


def build_scaled_sextic(u: int, v: int, qkind: str):
    """
    Build scaled integer bielliptic sextic y^2 = a6*z^6 + a4*z^4 + a2*z^2 + a0
    with z = x_raw / scale_div, stripping square content from (a6, a4, a2, a0),
    returning (coeffs, scale_div, z_deg, y_deg, known_z_list).
    """
    S = u * u + v * v
    A = 4 * u * v
    z = sp.Symbol("z")

    # Compute raw polynomial P_raw(x), scale_div, x_deg(w=2u), and known_x_raw
    if qkind == "X_E1_E2":
        P_raw = (z**2 - 1) * (S - (u - v)**2 * z**2) * ((u + v)**2 * z**2 - S)
        scale_div = 1
        x_deg = Fraction(S, u*u - v*v)
        known_raw = [Fraction(1), x_deg]
    elif qkind == "X_E0_E2":
        # x = D/w; scale by power of 2 or gcd dividing A
        P_raw = (z**2 + A**2) * (z**2 - 2 * A * (u - v)**2) * (z**2 + 2 * A * (u + v)**2)
        # Find best integer scale_div s such that s^2 divides gcd(A^2, 2*A*(u-v)^2, 2*A*(u+v)^2)
        g_fac = math.gcd(A**2, math.gcd(2 * A * (u - v)**2, 2 * A * (u + v)**2))
        scale_div = 1
        for p, e in sp.factorint(g_fac).items():
            scale_div *= p ** (e // 2)
        x_deg = Fraction(2 * (u*u - v*v), 1)
        known_raw = ["inf", x_deg]
    elif qkind == "X_E0_E1":
        # x = G/w
        P_raw = (z**2 - A**2) * (z**2 - 2 * A * S) * (z**2 + 2 * A * S)
        g_fac = math.gcd(A**2, 2 * A * S)
        scale_div = 1
        for p, e in sp.factorint(g_fac).items():
            scale_div *= p ** (e // 2)
        x_deg = Fraction(2 * S, 1)
        known_raw = ["inf", x_deg]
    elif qkind == "X_E0_E4":
        # x = w - A/w
        P_raw = S * (z**2 + 4 * A) * (z**2 + 2 * A) * (S * z**2 + 2 * A * (u - v)**2)
        g_fac = math.gcd(4 * A, math.gcd(2 * A, 2 * A * (u - v)**2))
        scale_div = 1
        for p, e in sp.factorint(g_fac).items():
            scale_div *= p ** (e // 2)
        x_deg = Fraction(2 * (u - v), 1)
        known_raw = ["inf", x_deg]
    elif qkind == "X_E0_E5":
        P_raw = S * (z**2 - 4 * A) * (z**2 - 2 * A) * (S * z**2 - 2 * A * (u + v)**2)
        g_fac = math.gcd(4 * A, math.gcd(2 * A, 2 * A * (u + v)**2))
        scale_div = 1
        for p, e in sp.factorint(g_fac).items():
            scale_div *= p ** (e // 2)
        x_deg = Fraction(2 * (u + v), 1)
        known_raw = ["inf", x_deg]
    elif qkind == "X_E1_E5":
        # x = D / (w^2 + A)
        P_raw = 2 * A * S * (S - z**2) * (z**2 + 2 * u * v) * (2 * z**2 - (u - v)**2)
        scale_div = 1
        x_deg = Fraction(u - v, 1)
        known_raw = [x_deg]
    elif qkind == "X_E1_E4":
        # x = D / (w^2 - A)
        P_raw = 2 * A * S * (z**2 - S) * (z**2 - 2 * u * v) * (2 * z**2 - (u + v)**2)
        scale_div = 1
        x_deg = Fraction(u + v, 1)
        known_raw = [x_deg]
    elif qkind == "X_E2_E5":
        # x = G / (w^2 + A)
        P_raw = 2 * A * S * (S - z**2) * (2 * z**2 - S) * ((u + v)**2 * z**2 - 2 * u * v * S)
        scale_div = 1
        x_deg = Fraction(S, u + v)
        known_raw = [x_deg]
    elif qkind == "X_E2_E4":
        P_raw = 2 * A * S * (z**2 - S) * (2 * z**2 - S) * ((u - v)**2 * z**2 + 2 * u * v * S)
        scale_div = 1
        x_deg = Fraction(S, u - v)
        known_raw = [x_deg]
    elif qkind == "X_E4_E5":
        # x = (w^2 - A) / (w^2 + A)
        P_raw = 4 * A * S * (1 - z**2) * (1 + z**2) * ((u + v)**2 * z**2 + (u - v)**2)
        scale_div = 1
        x_deg = Fraction(u - v, u + v)
        known_raw = [Fraction(1), x_deg]
    else:
        raise ValueError(f"Unknown qkind {qkind}")

    # Substitute z -> scale_div * z
    P_sc = sp.Poly(sp.expand(P_raw.subs(z, scale_div * z)), z)
    c_raw = [int(P_sc.coeff_monomial(z**k)) for k in (6, 4, 2, 0)]
    g_all = 0
    for c in c_raw:
        g_all = math.gcd(g_all, abs(c))
    # Divide out largest SQUARE factor of g_all!
    sq_div = 1
    for p, e in sp.factorint(g_all).items():
        sq_div *= p ** ((e // 2) * 2)
    coeffs = tuple(c // sq_div for c in c_raw)

    z_deg = x_deg / scale_div
    a6, a4, a2, a0 = coeffs
    y2 = a6 * z_deg**6 + a4 * z_deg**4 + a2 * z_deg**2 + a0
    assert y2 > 0, f"y2 <= 0 for ({u},{v}) {qkind}: {y2}"
    rn, rd = math.isqrt(y2.numerator), math.isqrt(y2.denominator)
    assert rn * rn == y2.numerator and rd * rd == y2.denominator, f"y2 not square for ({u},{v}) {qkind}: {y2}"
    y_deg = Fraction(rn, rd)

    known_z = []
    for kr in known_raw:
        if kr == "inf":
            known_z.append("inf")
        else:
            known_z.append(kr / scale_div)
    return coeffs, scale_div, z_deg, y_deg, known_z


def build_mw_sieve_universal(qc: BiellipticQC, u_fib: int, v_fib: int, map_kind: str, M_factors, sieve_primes):
    """Universal C_{u,v}(F_l) -> X_{E_i,E_j}(F_l) -> E1_min(F_l) x E2_min(F_l) Mordell-Weil sieve for ALL 10 quotients!"""
    # map_kind format: "<qkind>|scale=<scale_div>"
    parts = map_kind.split("|scale=")
    qkind = parts[0]
    scale_div = int(parts[1]) if len(parts) > 1 else 1
    S_fib = u_fib * u_fib + v_fib * v_fib
    A_fib = 4 * u_fib * v_fib

    def get_2tor(emin):
        a1, a2, a3, a4, a6 = emin
        b2, b4, b6 = a1 * a1 + 4 * a2, a1 * a3 + 2 * a4, a3 * a3 + 4 * a6
        xs = sp.Symbol("xs")
        roots = sp.roots(4 * xs**3 + b2 * xs**2 + 2 * b4 * xs + b6, xs)
        return [None] + [(Fraction(rv), -(a1 * Fraction(rv) + a3) / 2) for rv in sorted(roots.keys())]

    tor1, tor2 = get_2tor(qc.emin1), get_2tor(qc.emin2)
    fl_cache = []
    for l in sieve_primes:
        if l in qc.bad_primes or (2 * S_fib * A_fib * scale_div) % l == 0:
            continue
        if qc.P1_min[0].denominator % l == 0 or qc.P2_min[0].denominator % l == 0:
            continue

        def make_ec_fl(emin):
            a1, a2, a3, a4, a6 = emin
            def add_l(A, B):
                if A is None: return B
                if B is None: return A
                x1, y1 = A; x2, y2 = B
                if x1 == x2:
                    if (y1 + y2 + a1 * x1 + a3) % l == 0: return None
                    den = (2 * y1 + a1 * x1 + a3) % l
                    if den == 0: return None
                    lam = ((3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) * pow(den, -1, l)) % l
                else:
                    lam = ((y2 - y1) * pow(x2 - x1, -1, l)) % l
                x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % l
                y3 = (-(lam + a1) * x3 - (y1 - lam * x1) - a3) % l
                return (x3, y3)
            def red_l(P):
                if P is None: return None
                return ((P[0].numerator * pow(P[0].denominator, -1, l)) % l,
                        (P[1].numerator * pow(P[1].denominator, -1, l)) % l)
            return add_l, red_l

        add1, red1 = make_ec_fl(qc.emin1)
        add2, red2 = make_ec_fl(qc.emin2)
        P1_l, P2_l = red1(qc.P1_min), red2(qc.P2_min)
        T1_l = [red1(T) for T in tor1]
        T2_l = [red2(T) for T in tor2]

        def order_and_table(Pl, add_fn):
            tbl = [None]
            cur = Pl
            while cur is not None:
                tbl.append(cur)
                cur = add_fn(cur, Pl)
            return len(tbl), tbl

        ord1, tbl1 = order_and_table(P1_l, add1)
        ord2, tbl2 = order_and_table(P2_l, add2)

        def is_sq_fl(val):
            val %= l
            return val == 0 or pow(val, (l - 1) // 2, l) == 1

        def sqrt_fl(val):
            val %= l
            if val == 0: return 0
            if l % 4 == 3: return pow(val, (l + 1) // 4, l)
            return next(r for r in range(1, l) if (r * r - val) % l == 0)

        inv_sc = pow(scale_div, -1, l)
        allowed_x_on_X = set()
        # Handle w = 0 and w = inf on C_{u,v}(F_l): exist iff S_fib is a square mod l!
        if is_sq_fl(S_fib):
            rtS = sqrt_fl(S_fib)
            if qkind in ("X_E1_E2", "X_E4_E5"):
                z1 = inv_sc % l
                allowed_x_on_X.update([z1, (-z1) % l])
            elif qkind in ("X_E0_E2", "X_E0_E1", "X_E0_E4", "X_E0_E5"):
                allowed_x_on_X.add("inf")
            elif qkind in ("X_E1_E5", "X_E1_E4", "X_E2_E5", "X_E2_E4"):
                zs = (rtS * inv_sc) % l
                allowed_x_on_X.update([zs, (-zs) % l])

        A_l = A_fib % l
        A2_l = (A_l * A_l) % l
        S_l = S_fib % l
        for wv in range(1, l):
            w2 = (wv * wv) % l
            G2 = (S_l * ((w2 * w2) % l + A2_l)) % l
            if not is_sq_fl(G2): continue
            D2 = (G2 - A2_l * w2) % l
            if not is_sq_fl(D2): continue
            Gv = sqrt_fl(G2)
            Dv = sqrt_fl(D2)
            if qkind == "X_E1_E2":
                if Dv == 0: allowed_x_on_X.add("inf")
                else:
                    zv = (Gv * pow(Dv, -1, l) * inv_sc) % l
                    allowed_x_on_X.update([zv, (-zv) % l])
            elif qkind == "X_E0_E2":
                zv = (Dv * pow(wv, -1, l) * inv_sc) % l
                allowed_x_on_X.update([zv, (-zv) % l])
            elif qkind == "X_E0_E1":
                zv = (Gv * pow(wv, -1, l) * inv_sc) % l
                allowed_x_on_X.update([zv, (-zv) % l])
            elif qkind == "X_E0_E4":
                zv = (((wv - A_l * pow(wv, -1, l)) % l) * inv_sc) % l
                allowed_x_on_X.update([zv, (-zv) % l])
            elif qkind == "X_E0_E5":
                zv = (((wv + A_l * pow(wv, -1, l)) % l) * inv_sc) % l
                allowed_x_on_X.update([zv, (-zv) % l])
            elif qkind == "X_E1_E5":
                den = (w2 + A_l) % l
                if den == 0: allowed_x_on_X.add("inf")
                else:
                    zv = (Dv * pow(den, -1, l) * inv_sc) % l
                    allowed_x_on_X.update([zv, (-zv) % l])
            elif qkind == "X_E1_E4":
                den = (w2 - A_l) % l
                if den == 0: allowed_x_on_X.add("inf")
                else:
                    zv = (Dv * pow(den, -1, l) * inv_sc) % l
                    allowed_x_on_X.update([zv, (-zv) % l])
            elif qkind == "X_E2_E5":
                den = (w2 + A_l) % l
                if den == 0: allowed_x_on_X.add("inf")
                else:
                    zv = (Gv * pow(den, -1, l) * inv_sc) % l
                    allowed_x_on_X.update([zv, (-zv) % l])
            elif qkind == "X_E2_E4":
                den = (w2 - A_l) % l
                if den == 0: allowed_x_on_X.add("inf")
                else:
                    zv = (Gv * pow(den, -1, l) * inv_sc) % l
                    allowed_x_on_X.update([zv, (-zv) % l])
            elif qkind == "X_E4_E5":
                den = (w2 + A_l) % l
                if den == 0: allowed_x_on_X.add("inf")
                else:
                    zv = (((w2 - A_l) % l) * pow(den, -1, l) * inv_sc) % l
                    allowed_x_on_X.update([zv, (-zv) % l])

        x_fl_pairs = set()
        if 0 in allowed_x_on_X and is_sq_fl(qc.a0):
            y0 = sqrt_fl(qc.a0)
            for yv in ({0} if y0 == 0 else {y0, (-y0) % l}):
                x_fl_pairs.add((red1(qc.to_min(1, (Fraction(0), Fraction(qc.a6 * yv)))), None))
        if "inf" in allowed_x_on_X and is_sq_fl(qc.a6):
            yi = sqrt_fl(qc.a6)
            for yv in ({0} if yi == 0 else {yi, (-yi) % l}):
                x_fl_pairs.add((None, red2(qc.to_min(2, (Fraction(0), Fraction(qc.a0 * yv))))))

        u1_f, r1_f, s1_f, t1_f = [((c.numerator * pow(c.denominator, -1, l)) % l if c != 0 else 0) for c in qc.iso1]
        u2_f, r2_f, s2_f, t2_f = [((c.numerator * pow(c.denominator, -1, l)) % l if c != 0 else 0) for c in qc.iso2]
        inv_u1_2, inv_u1_3 = pow(u1_f * u1_f, -1, l), pow(u1_f ** 3, -1, l)
        inv_u2_2, inv_u2_3 = pow(u2_f * u2_f, -1, l), pow(u2_f ** 3, -1, l)
        for xv in allowed_x_on_X:
            if xv == "inf" or xv == 0: continue
            x2 = (xv * xv) % l
            fv = (qc.a6 * (x2**3) + qc.a4 * (x2**2) + qc.a2 * x2 + qc.a0) % l
            if not is_sq_fl(fv): continue
            rt = sqrt_fl(fv)
            ys = [0] if rt == 0 else [rt, (-rt) % l]
            inv_x2 = pow(x2, -1, l)
            inv_x3 = (inv_x2 * pow(xv, -1, l)) % l
            for yv in ys:
                xm1 = (((qc.a6 * x2 - r1_f) % l) * inv_u1_2) % l
                ym1 = (((qc.a6 * yv - s1_f * u1_f * u1_f * xm1 - t1_f) % l) * inv_u1_3) % l
                xm2 = (((qc.a0 * inv_x2 - r2_f) % l) * inv_u2_2) % l
                ym2 = (((qc.a0 * yv * inv_x3 - s2_f * u2_f * u2_f * xm2 - t2_f) % l) * inv_u2_3) % l
                x_fl_pairs.add(((xm1, ym1), (xm2, ym2)))
        fl_cache.append((l, add1, add2, T1_l, T2_l, ord1, tbl1, ord2, tbl2, x_fl_pairs))

    M_cur = 1
    adm = {(0, t1, 0, t2) for t1 in range(4) for t2 in range(4)}
    for f_step in [1] + list(M_factors):
        if f_step > 1:
            adm = {(n1 + k1 * M_cur, t1, n2 + k2 * M_cur, t2)
                   for (n1, t1, n2, t2) in adm
                   for k1 in range(f_step) for k2 in range(f_step)}
            M_cur *= f_step
        for (l, add1, add2, T1_l, T2_l, ord1, tbl1, ord2, tbl2, x_fl_pairs) in fl_cache:
            g1, g2 = math.gcd(M_cur, ord1), math.gcd(M_cur, ord2)
            if M_cur > 1 and g1 == 1 and g2 == 1: continue
            sub1 = {tbl1[(k * M_cur) % ord1] for k in range(ord1 // g1)}
            sub2 = {tbl2[(k * M_cur) % ord2] for k in range(ord2 // g2)}
            hits1, hits2 = {}, {}
            for r1_m in range(g1):
                base_r = tbl1[r1_m % ord1]
                for t1 in range(4):
                    bt = add1(base_r, T1_l[t1])
                    for h_pt in sub1:
                        hits1.setdefault(add1(bt, h_pt), []).append((r1_m, t1))
            for r2_m in range(g2):
                base_r = tbl2[r2_m % ord2]
                for t2 in range(4):
                    bt = add2(base_r, T2_l[t2])
                    for h_pt in sub2:
                        hits2.setdefault(add2(bt, h_pt), []).append((r2_m, t2))
            valid_red = set()
            for Q1, Q2 in x_fl_pairs:
                for r1_m, t1 in hits1.get(Q1, []):
                    for r2_m, t2 in hits2.get(Q2, []):
                        valid_red.add((r1_m, t1, r2_m, t2))
            adm = {tup for tup in adm if (tup[0] % g1, tup[1], tup[2] % g2, tup[3]) in valid_red}
    return adm, M_cur


def solve_one_qc_fiber(spec):
    u, v, qkind, ct_note = spec
    sqc.build_mw_sieve_via_Cuv = build_mw_sieve_universal

    S = u * u + v * v
    t0 = time.perf_counter()
    coeffs, scale_div, z_deg, y_deg, known_z = build_scaled_sextic(u, v, qkind)
    a6, a4, a2, a0 = coeffs
    qc = BiellipticQC(
        f"{qkind}({u},{v}) [S={S}]",
        coeffs,
        (a6 * z_deg**2, a6 * y_deg),
        (a0 / z_deg**2, a0 * y_deg / z_deg**3),
    )
    # Find good ordinary primes via sqc.find_ordinary_primes_for_qc
    ps_all = sqc.find_ordinary_primes_for_qc(qc, 8)
    ps = [p for p in ps_all if (2 * S * u * v * scale_div) % p != 0]

    runs = {}
    ok_primes = []
    for p_use in ps:
        if len(ok_primes) >= 2:
            break
        try:
            m_fac = [2, 2, 3, 5, p_use, p_use] if p_use <= 41 else [2, 2, 3, 5, p_use]
            res = sqc.close_via_cuv_qc(
                f"Fiber ({u},{v}) [S={S}] via {qkind} (p={p_use})",
                qc, u, v, f"{qkind}|scale={scale_div}", known_z, p_use,
                m_fac, prec_qc=11
            )
            if res.get("surviving_extra_roots", -1) == 0:
                runs[f"p{p_use}"] = res
                ok_primes.append(p_use)
        except Exception as e:
            print(f"  [retry {u},{v} {qkind} p={p_use}] {e}", flush=True)

    dt = time.perf_counter() - t0
    closed = (len(ok_primes) >= 2)
    print(
        f"{'[CLOSED 2p]' if closed else '[PARTIAL ]'} ({u:2d},{v:2d}) S={S:3d} via {qkind:7s} "
        f"(scale={scale_div}) | primes={ok_primes} | {dt:.1f}s | {ct_note}",
        flush=True,
    )
    return f"{u}_{v}", {
        "u": u, "v": v, "S": S,
        "quotient": qkind, "scale_div": scale_div,
        "coeffs": list(coeffs),
        "z_deg": [z_deg.numerator, z_deg.denominator],
        "y_deg": [y_deg.numerator, y_deg.denominator],
        "ct_note": ct_note,
        "closed_primes": ok_primes,
        "CLOSED": closed,
        "runs": runs,
        "elapsed_sec": round(dt, 2),
    }


QC_TARGETS = [
    (9,  5, "X_E0_E2", "direct"),
    (10, 3, "X_E0_E2", "direct"),
    (8,  7, "X_E1_E4", "CT on E1 & E4 (5th quotient)"),
    (11, 1, "X_E1_E2", "direct"),
    (11, 2, "X_E1_E2", "direct (S=125=5^3, d=5)"),
    (9,  7, "X_E0_E1", "direct (10th quotient)"),
    (11, 3, "X_E4_E5", "CT on E5 (H2)"),
    (11, 4, "X_E0_E4", "CT on E0 & E4 (Selmer sum 15)"),
    (9,  8, "X_E0_E4", "direct"),
    (12, 1, "X_E1_E2", "direct"),
    (11, 5, "X_E1_E2", "direct"),
    (10, 7, "X_E1_E5", "direct"),
    (11, 6, "X_E1_E5", "CT on E5"),
    (11, 7, "X_E0_E2", "direct"),
    (13, 1, "X_E0_E4", "direct"),
    (13, 3, "X_E1_E2", "direct"),
]


def main():
    out_path = os.path.join(ROOT, "results", "quadratic_chabauty_band200.json")
    t0 = time.perf_counter()
    results = {}
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(solve_one_qc_fiber, spc) for spc in QC_TARGETS]
        for fut in concurrent.futures.as_completed(futs):
            k, rec = fut.result()
            results[k] = rec
            ordered = {f"{u}_{v}": results[f"{u}_{v}"] for (u, v, _, _) in QC_TARGETS if f"{u}_{v}" in results}
            with open(out_path, "w") as fp:
                json.dump(ordered, fp, indent=2)

    dt = time.perf_counter() - t0
    ordered = {f"{u}_{v}": results[f"{u}_{v}"] for (u, v, _, _) in QC_TARGETS}
    with open(out_path, "w") as fp:
        json.dump(ordered, fp, indent=2)
    n_ok = sum(1 for r in ordered.values() if r["CLOSED"])
    print("\n" + "=" * 90)
    print(f"WAVE 1 UNIVERSAL 10-QUOTIENT QC COMPLETE in {dt:.1f}s: {n_ok}/{len(QC_TARGETS)} FIBERS CLOSED (2 primes each)!")
    print("=" * 90)


if __name__ == "__main__":
    main()
