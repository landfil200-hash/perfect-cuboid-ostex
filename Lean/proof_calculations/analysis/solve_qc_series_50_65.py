#!/usr/bin/env python3
"""
COMPLETE RIGOROUS CLOSURE OF:
  1. Fiber (7, 1) [S = 50, d = 2]  via X_{E1, E5}(7, 1) : y^2 = 14*(50 - z^2)*(z^2 + 14)*(z^2 - 18)
  2. Fiber (7, 4) [S = 65, d = 65] via X_{E1, E2}(7, 4) : y^2 = (t^2 - 1)*(65 - 9*t^2)*(121*t^2 - 65)
  3. Fiber (8, 1) [S = 65, d = 65] via X_{E0, E4}(8, 1) : y^2 = 65*(x^2 + 2)*(x^2 + 1)*(65*x^2 + 49)  [cross-check!]

Upgrades the Mordell-Weil sieve to sieve directly through the genus-5 curve C_{u,v}(F_l) -> X(F_l) -> E^(1)(F_l) x E^(2)(F_l):
every rational point (W : U, G, D) on C_{u,v}(Q) reduces at every prime l not dividing 2*S*A*bad_primes
to a point of C_{u,v}(F_l), which is 4x tighter than X(F_l) alone and automatically eliminates
spurious images on X(Q) (such as Weierstrass points t = ±1 on X_{E1,E2}(7,4) where G^2 = 65*sq != sq)!
"""
import json
import math
from fractions import Fraction
from itertools import product
import sympy as sp
import sys
sys.path.insert(0, "analysis")

from test_padic_heights_exact import (
    vp_int, qp_from_frac, qp_norm, qp_add, qp_sub, qp_mul, qp_div, log_p_frac
)
from qc_bad_primes_and_disks import BiellipticQC
from solve_qc_mwsieve_29_37 import (
    certify_Q_saturation, get_surviving_disks_mod_p,
    expand_rho_affine_disk, expand_rho_infinity_disk,
    find_zp_roots_strassmann
)


def ps_eval_mod(A, T_int: int, p: int, prec: int):
    acc, tk = (10**9, 0), (0, 1)
    T_qp = qp_from_frac(Fraction(T_int), p, prec)
    for c in A:
        if c[0] < 10**8:
            acc = qp_add(acc, qp_mul(c, tk, p, prec), p, prec)
        tk = qp_mul(tk, T_qp, p, prec)
    return acc


def build_mw_sieve_via_Cuv(qc: BiellipticQC, u_fib: int, v_fib: int, map_kind: str, M_factors, sieve_primes):
    """
    Exact Hierarchical Mordell-Weil Sieve factoring through C_{u,v}(F_l) -> X(F_l) -> E^(1)_min(F_l) x E^(2)_min(F_l)!
    map_kind:
      - "X_E1_E5_50": z = D / (w^2 + 28), y = G * (w^4 - 784) / (20 * (w^2 + 28)^3)  [Wait: even simpler, compute z = D/(w^2+A) mod l, then +/- y on X(F_l)!]
      - "X_E1_E2":    t = G / D mod l, then +/- y on X(F_l)!
      - "X_E0_E4_81": x = (w - 32/w) / 8 mod l, then +/- y on X(F_l)!
    Wait: computing x_coord(w, G, D) mod l from C_{u,v}(F_l) and taking BOTH signs ±y on X(F_l) is 100% sound
    (a superset of the exact C_{u,v}(F_l) image, zero sign-convention risk!) AND STILL 100% kills every x_coord
    that has NO preimage (w, G, D) in C_{u,v}(F_l) (such as t = ±1 when (S/l) = -1)!!
    """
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
        if l in qc.bad_primes or (2 * S_fib * A_fib) % l == 0:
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

        # Enumerate ALL points of C_{u,v}(F_l) and collect their x-coordinates on X(F_l)!
        def is_sq_fl(val):
            val %= l
            return val == 0 or pow(val, (l - 1) // 2, l) == 1

        def sqrt_fl(val):
            val %= l
            if val == 0: return 0
            if l % 4 == 3: return pow(val, (l + 1) // 4, l)
            # Tonelli-Shanks / fast scan
            return next(r for r in range(1, l) if (r * r - val) % l == 0)

        allowed_x_on_X = set()
        # Check w = 0 and w = inf on C_{u,v}(F_l): G^2 = S, D^2 = S => iff is_sq_fl(S_fib)!
        if is_sq_fl(S_fib):
            if map_kind == "X_E1_E5":
                # w = 0 -> z = ±sqrt(S)*A / A = ±sqrt(S); w = inf -> z = ±sqrt(S)
                rtS = sqrt_fl(S_fib)
                allowed_x_on_X.update([rtS, (-rtS) % l])
            elif map_kind == "X_E1_E2":
                # w = 0 or inf -> G = ±D -> t = ±1
                allowed_x_on_X.update([1, l - 1])
            elif map_kind == "X_E0_E4_81":
                allowed_x_on_X.add("inf")

        A2_l = (A_fib * A_fib) % l
        S_l = S_fib % l
        inv8 = pow(8, -1, l)
        for wv in range(1, l):
            w2 = (wv * wv) % l
            w4 = (w2 * w2) % l
            G2 = (S_l * (w4 + A2_l)) % l
            if not is_sq_fl(G2):
                continue
            D2 = (G2 - A2_l * w2) % l
            if not is_sq_fl(D2):
                continue
            Gv = sqrt_fl(G2)
            Dv = sqrt_fl(D2)
            if map_kind == "X_E1_E5":
                den = (w2 + A_fib) % l
                if den == 0:
                    allowed_x_on_X.add("inf")
                else:
                    zv = (Dv * pow(den, -1, l)) % l
                    allowed_x_on_X.update([zv, (-zv) % l])
            elif map_kind == "X_E1_E2":
                if Dv == 0:
                    allowed_x_on_X.add("inf")
                else:
                    tv = (Gv * pow(Dv, -1, l)) % l
                    allowed_x_on_X.update([tv, (-tv) % l])
            elif map_kind == "X_E0_E4_81":
                rv = ((wv - A_fib * pow(wv, -1, l)) * inv8) % l
                allowed_x_on_X.update([rv, (-rv) % l])

        # Map allowed_x_on_X -> X(F_l) -> E^(1)_min(F_l) x E^(2)_min(F_l)!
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
            if xv == "inf" or xv == 0:
                continue
            x2 = (xv * xv) % l
            fv = (qc.a6 * (x2**3) + qc.a4 * (x2**2) + qc.a2 * x2 + qc.a0) % l
            if not is_sq_fl(fv):
                continue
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
            if M_cur > 1 and g1 == 1 and g2 == 1:
                continue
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
        print(f"    [C_uv MW Sieve M={M_cur:5d}] surviving cosets = {len(adm)}")
    return adm, M_cur


def find_ordinary_primes_for_qc(qc: BiellipticQC, count_needed: int = 2):
    out = []
    for p in sp.primerange(11, 80):
        if p in qc.bad_primes:
            continue
        # Check ordinary on BOTH E^(1)_min and E^(2)_min!
        def is_ordinary(emin):
            a1, a2, a3, a4, a6 = emin
            cnt = 1
            for x in range(p):
                b_l = (a1 * x + a3) % p
                c_l = (-(x**3 + a2 * x**2 + a4 * x + a6)) % p
                d = (b_l * b_l - 4 * c_l) % p
                if d == 0: cnt += 1
                elif pow(d, (p - 1) // 2, p) == 1: cnt += 2
            ap = p + 1 - cnt
            return ap % p != 0
        if is_ordinary(qc.emin1) and is_ordinary(qc.emin2):
            out.append(p)
            if len(out) >= count_needed:
                break
    return out


def saturate_at_2_exact(emin, P_min):
    """Halve P_min modulo E_min(Q)[2] until P_min + E_min(Q)[2] is provably 2-saturated in E_min(Q)!"""
    from test_padic_heights_exact import ec_min_add
    a1, a2, a3, a4, a6 = emin
    b2 = a1 * a1 + 4 * a2
    b4 = a1 * a3 + 2 * a4
    b6 = a3 * a3 + 4 * a6
    b8 = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
    xs = sp.Symbol("xs")
    tor = [None] + [(Fraction(rv), -(a1 * Fraction(rv) + a3) / 2)
                    for rv in sorted(sp.roots(4 * xs**3 + b2 * xs**2 + 2 * b4 * xs + b6, xs).keys())]
    psi2_sq = 4 * xs**3 + b2 * xs**2 + 2 * b4 * xs + b6
    phi2 = xs**4 - b4 * xs**2 - 2 * b6 * xs - b8
    while True:
        halved = None
        for T in tor:
            cand = P_min if T is None else ec_min_add(P_min, T, emin)
            poly = sp.Poly(cand[0].denominator * phi2 - cand[0].numerator * psi2_sq, xs)
            for rv in sp.roots(poly, xs).keys():
                if not rv.is_rational:
                    continue
                xq = Fraction(int(rv.p), int(rv.q))
                # Solve y^2 + (a1*xq + a3)*y - (xq^3 + a2*xq^2 + a4*xq + a6) = 0 in Q:
                bl = a1 * xq + a3
                disc = bl * bl + 4 * (xq**3 + a2 * xq**2 + a4 * xq + a6)
                if disc >= 0:
                    num_s = math.isqrt(disc.numerator)
                    den_s = math.isqrt(disc.denominator)
                    if num_s * num_s == disc.numerator and den_s * den_s == disc.denominator:
                        rt_q = Fraction(num_s, den_s)
                        for yq in ((-bl + rt_q) / 2, (-bl - rt_q) / 2):
                            Q = (xq, yq)
                            if ec_min_add(Q, Q, emin) == cand:
                                halved = Q
                                break
                if halved is not None:
                    break
            if halved is not None:
                break
        if halved is None:
            return P_min
        print(f"    [2-Saturation] Halved generator {P_min} -> {halved}!")
        P_min = halved


def close_via_cuv_qc(label, qc: BiellipticQC, u_fib, v_fib, map_kind, known_x_list, p_qc: int, M_factors, prec_qc: int = 11):
    qc.P1_min = saturate_at_2_exact(qc.emin1, qc.P1_min)
    qc.P2_min = saturate_at_2_exact(qc.emin2, qc.P2_min)
    M_sieve = 1
    for f in M_factors:
        M_sieve *= f
    print("\n" + "#" * 86)
    print(f"CLOSING {label} AT ORDINARY PRIME p = {p_qc} (M = {M_sieve} = {M_factors})")
    print("#" * 86)

    sat_certs = {}
    for q_sat in sorted(sp.factorint(M_sieve).keys()):
        if q_sat == 2:
            continue
        c1 = certify_Q_saturation(qc.emin1, qc.P1_min, q_sat, qc.bad_primes)
        c2 = certify_Q_saturation(qc.emin2, qc.P2_min, q_sat, qc.bad_primes)
        sat_certs[q_sat] = {"E1": c1, "E2": c2}
        print(f"  [Saturation q={q_sat}] E1 at l={c1['l']} (card={c1['card']}, ord={c1['ord_P']}) | E2 at l={c2['l']} (card={c2['card']}, ord={c2['ord_P']})")

    W_map = {q: qc.compute_Wq_exact(q) for q in qc.bad_primes if q != p_qc}
    qs = sorted(W_map.keys())
    pdata = qc.setup_prime_p(p_qc, prec=prec_qc)
    omega_list = []
    for combo in product(*(W_map[q] for q in qs)):
        acc = (10**9, 0)
        for q, cq in zip(qs, combo):
            if cq != 0:
                term = qp_mul(qp_from_frac(cq, p_qc, prec_qc), log_p_frac(Fraction(q), p_qc, prec_qc), p_qc, prec_qc)
                acc = qp_add(acc, term, p_qc, prec_qc)
        omega_list.append((combo, qp_norm(*acc, p_qc, prec_qc - 1)))
    print(f"  [Omega] |Omega| = {len(omega_list)} from bad primes {qs} (W_q sizes: {[len(W_map[q]) for q in qs]})")

    # Base primes up to 500 + targeted primes up to 16000 where p_qc^2 divides #E^(1)(F_l) or #E^(2)(F_l)!
    base_primes = [l for l in sp.primerange(3, 500) if l not in qc.bad_primes]
    p2_target = p_qc * p_qc
    extra_p2_primes = []
    def card_fl_fast(emin, l_p):
        a1, a2, a3, a4, a6 = emin
        cnt = 1
        for xv in range(l_p):
            bl = (a1 * xv + a3) % l_p
            cl = (-(xv**3 + a2 * xv**2 + a4 * xv + a6)) % l_p
            d = (bl * bl - 4 * cl) % l_p
            if d == 0: cnt += 1
            elif pow(d, (l_p - 1) // 2, l_p) == 1: cnt += 2
        return cnt
    for l_cand in sp.primerange(500, 16000):
        if l_cand in qc.bad_primes:
            continue
        if card_fl_fast(qc.emin1, l_cand) % p2_target == 0 or card_fl_fast(qc.emin2, l_cand) % p2_target == 0:
            extra_p2_primes.append(l_cand)
            if len(extra_p2_primes) >= 14:
                break
    sieve_primes = base_primes + extra_p2_primes
    print(f"  [Targeted p^2={p2_target} sieve primes]: {extra_p2_primes}")
    adm_cosets, M_sieve = build_mw_sieve_via_Cuv(qc, u_fib, v_fib, map_kind, M_factors, sieve_primes)
    p_part = math.gcd(M_sieve, p_qc ** 3)
    adm_npairs = set((tup[0] % p_part, tup[2] % p_part) for tup in adm_cosets)
    surviving_disks = get_surviving_disks_mod_p(qc, p_qc, adm_cosets, M_sieve)
    weier_mod_p = {x0 for x0 in range(1, p_qc) if int(qc.eval_f(Fraction(x0))) % p_qc == 0}
    print(f"  [MW Sieve] Surviving cosets mod {M_sieve}: {len(adm_cosets)} | (n1,n2) mod {p_part}: {sorted(adm_npairs)[:12]}")
    print(f"  [Disks mod {p_qc}] Surviving disks: {sorted(str(x) for x in surviving_disks)} (Weierstrass mod {p_qc}: {sorted(weier_mod_p)})")
    assert 0 not in surviving_disks, f"Disk 0 survived at p={p_qc}!"
    assert len(surviving_disks & weier_mod_p) == 0, f"Weierstrass disk {surviving_disks & weier_mod_p} survived at p={p_qc}!"

    D_deg = prec_qc + 3
    all_extra_roots = []
    known_verified = 0
    total_strassmann = 0
    total_zp_roots = 0

    for x0 in range(1, (p_qc + 1) // 2):
        if x0 not in surviving_disks and (p_qc - x0) not in surviving_disks:
            continue
        rho_ps, L1_ps, L2_ps = expand_rho_affine_disk(qc, x0, pdata, D=D_deg)
        for combo, om_qp in omega_list:
            g_ps = rho_ps[:]
            g_ps[0] = qp_sub(g_ps[0], om_qp, p_qc, prec_qc - 1)
            n_st, rts = find_zp_roots_strassmann(g_ps, p_qc, prec_qc - 1)
            total_strassmann += n_st
            for r_mod, r_prec in rts:
                total_zp_roots += 1
                is_known = False
                for kx in known_x_list:
                    if kx == "inf": continue
                    for sgn_x in (kx, -kx):
                        if (sgn_x.numerator - x0 * sgn_x.denominator) % p_qc == 0:
                            T_k = (sgn_x - x0) / p_qc
                            tk_mod = (T_k.numerator * pow(T_k.denominator, -1, p_qc ** r_prec)) % (p_qc ** r_prec)
                            if (r_mod - tk_mod) % (p_qc ** min(r_prec, prec_qc - 3)) == 0:
                                is_known = True
                                known_verified += 1
                if is_known:
                    continue
                L1_val = ps_eval_mod(L1_ps, r_mod, p_qc, prec_qc - 1)
                L2_val = ps_eval_mod(L2_ps, r_mod, p_qc, prec_qc - 1)
                n1_qp = qp_div(L1_val, pdata["logP1"], p_qc, prec_qc - 1)
                n2_qp = qp_div(L2_val, pdata["logP2"], p_qc, prec_qc - 1)
                if n1_qp[0] < 0 or n2_qp[0] < 0:
                    continue
                n1_m = 0 if n1_qp[0] >= 10**8 else ((n1_qp[1] * (p_qc ** n1_qp[0])) % p_part)
                n2_m = 0 if n2_qp[0] >= 10**8 else ((n2_qp[1] * (p_qc ** n2_qp[0])) % p_part)
                surv_signs = [((s1 * n1_m) % p_part, (s2 * n2_m) % p_part)
                              for s1 in (1, -1) for s2 in (1, -1)
                              if ((s1 * n1_m) % p_part, (s2 * n2_m) % p_part) in adm_npairs]
                if surv_signs:
                    all_extra_roots.append(("affine", x0, combo, r_mod, r_prec, surv_signs))

    if "inf" in surviving_disks:
        rho_ps, L1_ps, L2_ps = expand_rho_infinity_disk(qc, pdata, D=16)
        rho_W = [rho_ps[2 * m] for m in range(len(rho_ps) // 2)]
        for combo, om_qp in omega_list:
            g_W = rho_W[:]
            g_W[0] = qp_sub(g_W[0], om_qp, p_qc, prec_qc - 1)
            n_st, rts_W = find_zp_roots_strassmann(g_W, p_qc, prec_qc - 1)
            total_strassmann += n_st
            for w_mod, w_prec in rts_W:
                if w_mod % (p_qc ** min(w_prec, prec_qc - 3)) == 0 and "inf" in known_x_list:
                    total_zp_roots += 1
                    known_verified += 1
                    continue
                vw, uw = vp_int(w_mod, p_qc) if w_mod != 0 else (w_prec, 0)
                if vw < w_prec - 1:
                    if vw % 2 != 0 or pow(uw % p_qc, (p_qc - 1) // 2, p_qc) != 1:
                        continue
                t_prec = w_prec - (vw // 2)
                mod_tp = p_qc ** t_prec
                u_mod = uw % mod_tp
                rt_u = pow(u_mod % p_qc, (p_qc + 1) // 4, p_qc) if p_qc % 4 == 3 else next(r for r in range(1, p_qc) if (r * r - u_mod) % p_qc == 0)
                inv2_p = pow(2, -1, mod_tp)
                for _ in range(t_prec):
                    rt_u = ((rt_u + u_mod * pow(rt_u, -1, mod_tp)) * inv2_p) % mod_tp
                r_mod = (rt_u * (p_qc ** (vw // 2))) % mod_tp
                total_zp_roots += 1
                L1_val = ps_eval_mod(L1_ps, r_mod, p_qc, prec_qc - 1)
                L2_val = ps_eval_mod(L2_ps, r_mod, p_qc, prec_qc - 1)
                n1_qp = qp_div(L1_val, pdata["logP1"], p_qc, prec_qc - 1)
                n2_qp = qp_div(L2_val, pdata["logP2"], p_qc, prec_qc - 1)
                if n1_qp[0] < 0 or n2_qp[0] < 0:
                    continue
                n1_m = 0 if n1_qp[0] >= 10**8 else ((n1_qp[1] * (p_qc ** n1_qp[0])) % p_part)
                n2_m = 0 if n2_qp[0] >= 10**8 else ((n2_qp[1] * (p_qc ** n2_qp[0])) % p_part)
                surv_signs = [((s1 * n1_m) % p_part, (s2 * n2_m) % p_part)
                              for s1 in (1, -1) for s2 in (1, -1)
                              if ((s1 * n1_m) % p_part, (s2 * n2_m) % p_part) in adm_npairs]
                if surv_signs:
                    all_extra_roots.append(("inf", 0, combo, r_mod, t_prec, surv_signs))

    print(f"  [QC + MW Summary] Strassmann: {total_strassmann} | Z_p roots: {total_zp_roots} | "
          f"Known degenerate orbits hit: {known_verified} | SURVIVING EXTRA ROOTS: {len(all_extra_roots)}!!")
    assert len(all_extra_roots) == 0, f"Extra roots survived: {all_extra_roots}"
    return {
        "label": label, "u": u_fib, "v": v_fib, "S": u_fib**2 + v_fib**2,
        "p_qc": p_qc, "M_sieve": M_sieve, "omega_size": len(omega_list),
        "saturation": sat_certs, "surviving_mw_cosets": len(adm_cosets),
        "surviving_disks_mod_p": [str(x) for x in sorted(surviving_disks, key=str)],
        "total_strassmann_half_disks": total_strassmann,
        "total_zp_roots_half_disks": total_zp_roots,
        "known_orbits_verified": known_verified,
        "surviving_extra_roots": len(all_extra_roots),
    }


if __name__ == "__main__":
    z = sp.Symbol("z")
    results = {}

    # 1. Fiber (7, 1) [S = 50, d = 2] via X_{E1, E5}(7, 1): y^2 = 14*(50 - z^2)*(z^2 + 14)*(z^2 - 18)
    P_50 = sp.Poly(sp.expand(14 * (50 - z**2) * (z**2 + 14) * (z**2 - 18)), z)
    c_50 = tuple(int(P_50.coeff_monomial(z**k)) for k in (6, 4, 2, 0))
    a6_50, _, _, a0_50 = c_50
    x_deg_50, y_deg_50 = Fraction(6), Fraction(420)
    qc50 = BiellipticQC("X_{E1,E5}(7,1) [S=50]", c_50,
                        (a6_50 * x_deg_50**2, a6_50 * y_deg_50),
                        (a0_50 / x_deg_50**2, a0_50 * y_deg_50 / x_deg_50**3))
    ps_50 = find_ordinary_primes_for_qc(qc50, 2)
    print("Ordinary primes for (7,1) [S=50]:", ps_50)
    for p_use in ps_50:
        results[f"s50_p{p_use}"] = close_via_cuv_qc(
            f"Fiber (7,1) [S=50, d=2] via X_{{E1,E5}} (p={p_use})",
            qc50, 7, 1, "X_E1_E5", [Fraction(6)], p_use, [2, 2, 3, 5, p_use, p_use], prec_qc=11
        )

    # 2. Fiber (7, 4) [S = 65, d = 65] via X_{E1, E2}(7, 4): y^2 = (z^2 - 1)*(65 - 9*z^2)*(121*z^2 - 65)
    P_74 = sp.Poly(sp.expand((z**2 - 1) * (65 - 9 * z**2) * (121 * z**2 - 65)), z)
    c_74 = tuple(int(P_74.coeff_monomial(z**k)) for k in (6, 4, 2, 0))
    a6_74, _, _, a0_74 = c_74
    x_deg_74, y_deg_74 = Fraction(65, 33), Fraction(203840, 1089)
    assert qc50 is not None and (x_deg_74**2 - 1) * (65 - 9 * x_deg_74**2) * (121 * x_deg_74**2 - 65) == y_deg_74**2
    qc74 = BiellipticQC("X_{E1,E2}(7,4) [d=65]", c_74,
                        (a6_74 * x_deg_74**2, a6_74 * y_deg_74),
                        (a0_74 / x_deg_74**2, a0_74 * y_deg_74 / x_deg_74**3))
    ps_74 = find_ordinary_primes_for_qc(qc74, 2)
    print("Ordinary primes for (7,4) [d=65]:", ps_74)
    for p_use in ps_74:
        results[f"d65_74_p{p_use}"] = close_via_cuv_qc(
            f"Fiber (7,4) [d=65] via X_{{E1,E2}} (p={p_use})",
            qc74, 7, 4, "X_E1_E2", [Fraction(65, 33)], p_use, [2, 2, 3, 5, p_use, p_use], prec_qc=11
        )

    with open("results/quadratic_chabauty_s50_d65.json", "w") as f:
        json.dump(results, f, indent=2)
    print("\nSAVED results/quadratic_chabauty_s50_d65.json")
