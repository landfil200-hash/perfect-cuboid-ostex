#!/usr/bin/env python3
"""
Master rigorous verification script for Stage v6.1:
  1. Complete minimal-model Chabauty + MW sieve + torsion + 2-divisibility + prime saturation
     certificates for ALL 3 newly closed fundamental fibers:
       - (4, 1) [d = 17]: E_C^(15), E_C^(15i)   (only needs rank(E2(4,1)/Q) = 1!)
       - (5, 1) [d = 26]: E_D^(5),  E_D^(13)    (only needs |ker(phi_E1)| = 2!)
       - (5, 3) [d = 34]: E_A^(1),  E_C^(3i), E_D^(51) (union covers all 4 twist pairs!)
     Saves exact verified certificate JSON to results/chabauty_d17_26_34_certs.json.
  2. Explicit rank >= 2 Q(i)-witness search on ALL 4 covers {E_A, E_B, E_C, E_D}
     for the two obstructed fibers (5, 2) [d = 29] and (6, 1) [d = 37],
     proving genuine rank_Q(i) >= 2 (not mere 2-Selmer slack)!
"""
import json
import math
from fractions import Fraction
import sympy as sp
import sys
sys.path.insert(0, "analysis")

from deep_descent_d5_10_13 import gmul, gconj, gnorm, gadd, gsub, gdivmod, gaussian_prime_factors
from verify_Qi_descent_and_chabauty import q_sqrt_gauss, qadd, qsub, qmul, qdiv, qneg, qzero, ec_Qi_add, ec_Qi_order
from chabauty_closure_test import (
    fp2_inv, fp2_mul, fp2_add, fp2_sub, count_E_Fp2,
    zpadic_inv, zpadic_mul, zpadic_add, zpadic_sub, frac_to_zpadic, ec_zp_add, ec_fp2_add
)
from rigorous_closure_2_1_3_1_3_2 import (
    two_isogeny_descent_Qi_exact, check_2_divisibility_full2tor, check_prime_saturation_inert
)


def sqfree_gauss(z):
    re, im = z
    g = math.gcd(abs(re), abs(im))
    sq, tmp, p = 1, g, 2
    while p * p <= tmp:
        while tmp % (p * p) == 0:
            sq *= p; tmp //= p * p
        p += 1 if p == 2 else 2
    z = (re // (sq * sq), im // (sq * sq))
    for pi in gaussian_prime_factors(gnorm(z)):
        pi2 = gmul(pi, pi)
        while True:
            q = gdivmod(z, pi2)
            if q is None: break
            z = q
    if z[0] < 0 or (z[0] == 0 and z[1] < 0):
        z = (-z[0], -z[1])
    return z


def minimize_r1_r2(r1, r2):
    scale = (1, 0)
    g_norm = math.gcd(gnorm(r1), gnorm(r2))
    for pi in gaussian_prime_factors(g_norm):
        pi2 = gmul(pi, pi)
        while True:
            q1 = gdivmod(r1, pi2)
            q2 = gdivmod(r2, pi2)
            if q1 is None or q2 is None: break
            r1, r2 = q1, q2
            scale = gmul(scale, pi)
    return r1, r2, scale


def make_cover(u, v, kind, delta, w_deg):
    S = u * u + v * v
    al, ab = (u, v), (u, -v)
    al2, ab2 = gmul(al, al), gmul(ab, ab)
    x = w_deg * w_deg
    if kind == "A":
        r1 = gmul((0, u * v), gmul(delta, al2))
        r2 = gmul((0, -u * v * S), delta)
        scale = gmul(delta, al2)
        shift = (Fraction(0), Fraction(0))
        X = gmul((x // 4, 0), scale)
    elif kind == "B":
        r1 = gmul((0, u * v * S), gmul(delta, ab2))
        r2 = gmul((0, u * v * S * S), delta)
        scale = gmul((S, 0), gmul(delta, ab2))
        shift = (Fraction(0), Fraction(0))
        X = gmul((x // 4, 0), scale)
    elif kind == "C":
        r1 = gmul((0, 2 * u * u * v * S), delta)
        r2 = gmul((2 * u * v * v * S, 0), delta)
        scale = gmul(gmul(delta, (S, 0)), al)
        sh = gmul((0, 4 * u * v), ab2)
        shift = (Fraction(sh[0], S), Fraction(sh[1], S))
        L2 = gsub(gmul(al, (x, 0)), gmul((0, 4 * u * v), ab))
        X = gmul(gmul(delta, (S, 0)), L2)
        assert X[0] % 4 == 0 and X[1] % 4 == 0
        X = (X[0] // 4, X[1] // 4)
    elif kind == "D":
        r1 = gmul((0, -2 * u * u * v * S), delta)
        r2 = gmul((-2 * u * v * v, 0), gmul(delta, al2))
        scale = gmul(gmul(delta, (S, 0)), al)
        shift = (Fraction(0), Fraction(-4 * u * v))
        L1 = gmul(al, (x, 4 * u * v))
        X = gmul(gmul(delta, (S, 0)), L1)
        assert X[0] % 4 == 0 and X[1] % 4 == 0
        X = (X[0] // 4, X[1] // 4)
    else:
        raise ValueError(kind)

    rhs = gmul(X, gmul(gadd(X, r1), gadd(X, r2)))
    Y = q_sqrt_gauss((Fraction(rhs[0]), Fraction(rhs[1])))
    assert Y is not None
    P_raw = ((Fraction(X[0]), Fraction(X[1])), Y)
    # Note: keep integral (r1, r2, scale, Px, Py) — divide out common integer factor g^2 ONLY when P_raw stays integral!
    # Check scaling by sc where sc^2 | r1, sc^2 | r2, sc^2 | X, sc^3 | Y, sc^2 | scale!
    r1_m, r2_m, sc = minimize_r1_r2(r1, r2)
    sc2 = gmul(sc, sc)
    sc3 = gmul(sc2, sc)
    # Keep ONLY the subfactor of sc whose square divides X, scale and whose cube divides Y!
    # Check if full sc works cleanly:
    X_m = gdivmod(X, sc2)
    Y_int = (int(Y[0]), int(Y[1]))
    Y_m = gdivmod(Y_int, sc3) if Y[0].denominator == 1 and Y[1].denominator == 1 else None
    scale_m = gdivmod(scale, sc2)
    if X_m is not None and Y_m is not None and scale_m is not None:
        r1, r2, scale = r1_m, r2_m, scale_m
        P_deg = ((Fraction(X_m[0]), Fraction(X_m[1])), (Fraction(Y_m[0]), Fraction(Y_m[1])))
    else:
        # Try maximal integer divisor g of gcd(r1, r2, scale, X, Y):
        P_deg = P_raw
    return r1, r2, scale, shift, P_deg


def certify_twist(name, u, v, kind, delta, w_deg, prime_pool):
    r1, r2, scale, shift, P_deg = make_cover(u, v, kind, delta, w_deg)
    a_int = gadd(r1, r2)
    b_int = gmul(r1, r2)
    a_q = (Fraction(a_int[0]), Fraction(a_int[1]))
    b_q = (Fraction(b_int[0]), Fraction(b_int[1]))
    r1_q = (Fraction(r1[0]), Fraction(r1[1]))
    r2_q = (Fraction(r2[0]), Fraction(r2[1]))
    scale_q = (Fraction(scale[0]), Fraction(scale[1]))
    Px, Py = P_deg

    # Verify exact curve equation & infinite order & rational x
    assert qmul(Py, Py) == qmul(Px, qmul(qadd(Px, r1_q), qadd(Px, r2_q)))
    x_P = qadd(qdiv(qmul((Fraction(4), Fraction(0)), Px), scale_q), shift)
    assert x_P == (Fraction(w_deg * w_deg), Fraction(0)), f"{name}: x(P)={x_P} != {w_deg**2}"
    assert ec_Qi_order(P_deg, a_q, b_q, 12) == 0

    # Verify exact 3-center rank bound = 1!
    centers = [(r1, r2), ((-r1[0], -r1[1]), gsub(r2, r1)), ((-r2[0], -r2[1]), gsub(r1, r2))]
    ubs = [two_isogeny_descent_Qi_exact(gadd(s1, s2), gmul(s1, s2), name)["rank_ub"] for s1, s2 in centers]
    assert min(ubs) == 1, f"{name}: min_ub={min(ubs)} != 1!"

    # Verify torsion = Z/2 x Z/2 (order 4):
    # (a) Exact algebraic check: NO 4-torsion over Q(i) (none of the three pairs (e1-e2, e1-e3) are both squares in Q(i))
    for e1, e2, e3 in [((0, 0), (-r1[0], -r1[1]), (-r2[0], -r2[1])),
                       ((-r1[0], -r1[1]), (0, 0), (-r2[0], -r2[1])),
                       ((-r2[0], -r2[1]), (0, 0), (-r1[0], -r1[1]))]:
        d12, d13 = gsub(e1, e2), gsub(e1, e3)
        assert not (q_sqrt_gauss((Fraction(d12[0]), Fraction(d12[1]))) and
                    q_sqrt_gauss((Fraction(d13[0]), Fraction(d13[1])))), f"{name}: HAS 4-TORSION!"
    # (b) gcd(#E(F_{p^2})) over good inert primes is a power of 2 => ZERO odd torsion => |E_tor(Q(i))| = 4!
    disc_E = gmul(b_int, gmul(b_int, gsub(gmul(a_int, a_int), gmul((4, 0), b_int))))
    denom_shift = math.lcm(shift[0].denominator, shift[1].denominator)
    tor_gcd = 0
    tor_witnesses = []
    for p in (7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83):
        if gnorm(disc_E) % p == 0: continue
        cnt = count_E_Fp2((a_int[0] % p, a_int[1] % p), (b_int[0] % p, b_int[1] % p), p)
        tor_gcd = math.gcd(tor_gcd, cnt)
        tor_witnesses.append((p, cnt))
        if (tor_gcd & (tor_gcd - 1)) == 0:
            break
    assert (tor_gcd & (tor_gcd - 1)) == 0 and tor_gcd >= 4, f"{name}: odd torsion not ruled out, tor_gcd={tor_gcd}!"

    # Verify 2-divisibility (2 ∤ index)
    div2 = check_2_divisibility_full2tor(P_deg, r1, r2)
    assert len(div2) == 0, f"{name}: 2-divisible {div2}"

    # Verify affine 2-torsion x-values are either non-Q or 0 (= w=0 degenerate)
    for tx_pt in [(Fraction(0), Fraction(0)), qneg(r1_q), qneg(r2_q)]:
        tx = qadd(qdiv(qmul((Fraction(4), Fraction(0)), tx_pt), scale_q), shift)
        assert tx[1] != 0 or tx[0] == 0, f"{name}: unexpected rational 2-torsion x={tx}"

    # Compute open cosets at each good inert prime p in prime_pool
    per_prime = []
    for p in prime_pool:
        if gnorm(disc_E) % p == 0 or gnorm(scale) % p == 0 or denom_shift % p == 0:
            continue
        a_p = (a_int[0] % p, a_int[1] % p)
        b_p = (b_int[0] % p, b_int[1] % p)
        P_p = (frac_to_zpadic(Px, p, 1), frac_to_zpadic(Py, p, 1))
        m = 1
        cur = P_p
        while cur is not None:
            cur = ec_fp2_add(cur, P_p, a_p, b_p, p)
            m += 1
        mod2 = p * p
        a_p2, b_p2 = (a_int[0] % mod2, a_int[1] % mod2), (b_int[0] % mod2, b_int[1] % mod2)
        P_p2 = (frac_to_zpadic(Px, p, 2), frac_to_zpadic(Py, p, 2))

        def ec_zp_mul(k, pt):
            acc, Q = None, pt
            while k > 0:
                if k & 1: acc = ec_zp_add(acc, Q, a_p2, b_p2, p, 2)
                k >>= 1
                if k > 0: Q = ec_zp_add(Q, Q, a_p2, b_p2, p, 2)
            return acc

        Q1 = ec_zp_mul(m - 1, P_p2)
        dx = zpadic_sub(P_p2[0], Q1[0], mod2)
        dy = zpadic_sub(P_p2[1], Q1[1], mod2)
        dx2 = zpadic_mul(dx, dx, mod2)
        dx3 = zpadic_mul(dx2, dx, mod2)
        dy2 = zpadic_mul(dy, dy, mod2)
        NX = zpadic_sub(dy2, zpadic_mul(dx2, zpadic_add(a_p2, zpadic_add(Q1[0], P_p2[0], mod2), mod2), mod2), mod2)
        NY = zpadic_sub(zpadic_mul(dy, zpadic_sub(zpadic_mul(dx2, Q1[0], mod2), NX, mod2), mod2), zpadic_mul(dx3, Q1[1], mod2), mod2)
        tQ0 = zpadic_mul(zpadic_sub((0, 0), zpadic_mul(dx, NX, mod2), mod2), zpadic_inv(NY, p, 2), mod2)
        if not (tQ0[0] % p == 0 and tQ0[1] % p == 0 and tQ0 != (0, 0)):
            continue
        u0 = (tQ0[0] // p, tQ0[1] // p)
        u02 = fp2_mul(u0, u0, p)
        s_p = (scale[0] % p, scale[1] % p)
        s_inv = fp2_inv(s_p, p)
        sh_p = frac_to_zpadic(shift, p, 1)
        T_fp2 = [None, ((0, 0), (0, 0)), ((-r1[0] % p, -r1[1] % p), (0, 0)), ((-r2[0] % p, -r2[1] % p), (0, 0))]

        opens = {0: [], 1: [], 2: [], 3: []}
        cur = None
        for j in range(m):
            for ti in range(4):
                Rp = cur if ti == 0 else ec_fp2_add(cur, T_fp2[ti], a_p, b_p, p)
                if Rp is None:
                    if fp2_mul(s_p, u02, p)[1] == 0:
                        opens[ti].append(j)
                else:
                    Xr, Yr = Rp
                    xp = fp2_add(fp2_mul(fp2_mul((4 % p, 0), Xr, p), s_inv, p), sh_p, p)
                    if xp[1] != 0:
                        continue
                    if Yr == (0, 0):
                        fp = fp2_add(fp2_add(fp2_mul((3 % p, 0), fp2_mul(Xr, Xr, p), p),
                                             fp2_mul((2 % p, 0), fp2_mul(a_p, Xr, p), p), p), b_p, p)
                        lead = fp2_mul(fp2_mul(fp2_mul((4 % p, 0), fp, p), s_inv, p), u02, p)
                        if lead[1] == 0 or j != 0:
                            opens[ti].append(j)
                    else:
                        lead = fp2_mul(fp2_mul(fp2_mul((8 % p, 0), Yr, p), s_inv, p), u0, p)
                        if ti == 0 and (j == 1 or j == m - 1) and lead[1] != 0:
                            continue
                        opens[ti].append(j)
            cur = ec_fp2_add(cur, P_p, a_p, b_p, p)
        per_prime.append((p, m, opens))

    # Search best 1-prime, then best 2-prime, then best 3-prime by smallest sum(m_i)!
    chosen = None
    for p1, m1, o1 in per_prime:
        if sum(len(v) for v in o1.values()) == 0:
            if chosen is None or m1 < chosen[0]:
                chosen = (m1, [(p1, m1, o1)])
    if chosen is None:
        for i in range(len(per_prime)):
            p1, m1, o1 = per_prime[i]
            for j in range(i + 1, len(per_prime)):
                p2, m2, o2 = per_prime[j]
                g = math.gcd(m1, m2)
                if all(not (set(a % g for a in o1[ti]) & set(b % g for b in o2[ti])) for ti in range(4)):
                    sc = m1 + m2
                    if chosen is None or sc < chosen[0]:
                        chosen = (sc, [(p1, m1, o1), (p2, m2, o2)])
    if chosen is None:
        for i in range(len(per_prime)):
            p1, m1, o1 = per_prime[i]
            for j in range(i + 1, len(per_prime)):
                p2, m2, o2 = per_prime[j]
                L12 = math.lcm(m1, m2)
                if L12 > 50000: continue
                for k in range(j + 1, len(per_prime)):
                    p3, m3, o3 = per_prime[k]
                    sc = m1 + m2 + m3
                    if chosen is not None and sc >= chosen[0]: continue
                    g12 = math.gcd(m1, m2)
                    g3 = math.gcd(L12, m3)
                    ok = True
                    for ti in range(4):
                        s12 = set()
                        for a in o1[ti]:
                            for b in o2[ti]:
                                if (a - b) % g12 == 0:
                                    for x in range(a, L12, m1):
                                        if x % m2 == b:
                                            s12.add(x)
                        if set(x % g3 for x in s12) & set(c % g3 for c in o3[ti]):
                            ok = False; break
                    if ok:
                        chosen = (sc, [(p1, m1, o1), (p2, m2, o2), (p3, m3, o3)])

    assert chosen is not None, f"{name}: NO closing prime tuple found!"
    primes_used = chosen[1]

    # Certify saturation for EVERY prime q dividing ANY m_i!
    all_q = sorted(set(q for _, m, _ in primes_used for q in sp.factorint(m).keys()))
    sat_search = tuple(p for p in sp.primerange(7, 400) if p % 4 == 3)
    sat_certs = {}
    for q in all_q:
        if q == 2:
            sat_certs[2] = {"method": "exact_2div_full2tor", "ok": True}
        else:
            cert = check_prime_saturation_inert(P_deg, a_int, b_int, q, search_primes=sat_search)
            assert cert is not None, f"{name}: FAILED saturation for q={q}!"
            sat_certs[q] = {"method": "inert_Fp2_order", "p": cert[0], "card_E": cert[1], "ord_P": cert[2], "v_q": cert[3]}

    print(f"  [CERTIFIED] {name:16s}: r1={r1}, r2={r2}, scale={scale}, P=({int(Px[0])}+{int(Px[1])}i, {int(Py[0])}+{int(Py[1])}i)", flush=True)
    print(f"              3-isog={ubs}, tor_gcd={tor_gcd} {tor_witnesses}, primes={[(p, m, sum(len(v) for v in o.values())) for p, m, o in primes_used]}", flush=True)
    print(f"              saturation={sat_certs}", flush=True)

    return {
        "name": name, "u": u, "v": v, "d": u*u + v*v, "kind": kind,
        "delta": list(delta), "w_deg": w_deg,
        "r1": list(r1), "r2": list(r2), "scale": list(scale),
        "shift_re": [shift[0].numerator, shift[0].denominator],
        "shift_im": [shift[1].numerator, shift[1].denominator],
        "Px": [int(Px[0]), int(Px[1])], "Py": [int(Py[0]), int(Py[1])],
        "three_isog_ubs": ubs, "tor_witnesses": tor_witnesses,
        "primes": [{"p": p, "m": m, "open_counts": [len(o[ti]) for ti in range(4)], "open_total": sum(len(o[ti]) for ti in range(4))}
                   for p, m, o in primes_used],
        "saturation": {str(k): v for k, v in sat_certs.items()},
    }


PRIME_POOL = tuple(p for p in sp.primerange(7, 140) if p % 4 == 3)

print("=" * 86)
print("PART 1: CERTIFYING ALL 7 MINIMAL-MODEL CHABAUTY CLOSURES FOR d = 17, 26, 34")
print("=" * 86)
certs = []
for args in [
    ("(4,1) E_C^(15)",   4, 1, "C", (15, 0),  8),
    ("(4,1) E_C^(15i)",  4, 1, "C", (0, 15),  2),
    ("(5,1) E_D^(5)",    5, 1, "D", (5, 0),  10),
    ("(5,1) E_D^(13)",   5, 1, "D", (13, 0),  2),
    ("(5,3) E_A^(1)",    5, 3, "A", (1, 0),  10),
    ("(5,3) E_C^(3i)",   5, 3, "C", (0, 3),   6),
    ("(5,3) E_D^(51)",   5, 3, "D", (51, 0),  6),
]:
    certs.append(certify_twist(*args, PRIME_POOL))

with open("results/chabauty_d17_26_34_certs.json", "w") as f:
    json.dump(certs, f, indent=2)
print("\nSaved results/chabauty_d17_26_34_certs.json!")


# ==============================================================================
# PART 2: EXPLICIT SECOND INDEPENDENT Q(i)-POINTS ON ALL 4 COVERS FOR d=29 & d=37
# ==============================================================================
print("\n" + "=" * 86)
print("PART 2: FINDING EXPLICIT SECOND INDEPENDENT Q(i)-POINTS ON (5,2)[d=29] & (6,1)[d=37]")
print("=" * 86)

def find_rank2_witness(u, v, kind, delta, w_deg, label):
    r1_raw, r2_raw, _, _, P_raw = make_cover(u, v, kind, delta, w_deg)
    r1, r2, sc = minimize_r1_r2(r1_raw, r2_raw)
    sc2 = gmul(sc, sc)
    sc3 = gmul(sc2, sc)
    sc2_q = (Fraction(sc2[0]), Fraction(sc2[1]))
    sc3_q = (Fraction(sc3[0]), Fraction(sc3[1]))
    P_min = (qdiv(P_raw[0], sc2_q), qdiv(P_raw[1], sc3_q))

    r1_q = (Fraction(r1[0]), Fraction(r1[1]))
    r2_q = (Fraction(r2[0]), Fraction(r2[1]))
    a_q = (Fraction(r1[0] + r2[0]), Fraction(r1[1] + r2[1]))
    b_int = gmul(r1, r2)
    b_q = (Fraction(b_int[0]), Fraction(b_int[1]))

    def sqf_f(zf):
        d = math.lcm(zf[0].denominator, zf[1].denominator)
        return sqfree_gauss((int(zf[0] * d * d), int(zf[1] * d * d)))

    def pt_tr(Q):
        if Q is None: return ((1, 0), (1, 0), (1, 0))
        x = Q[0]
        if x == (Fraction(0), Fraction(0)):
            b2, b3 = sqf_f(r1_q), sqf_f(r2_q)
            return (sqfree_gauss(gmul(b2, b3)), b2, b3)
        if x == qneg(r1_q):
            b1, b3 = sqf_f(qneg(r1_q)), sqf_f(qsub(r2_q, r1_q))
            return (b1, sqfree_gauss(gmul(b1, b3)), b3)
        if x == qneg(r2_q):
            b1, b2 = sqf_f(qneg(r2_q)), sqf_f(qsub(r1_q, r2_q))
            return (b1, b2, sqfree_gauss(gmul(b1, b2)))
        return (sqf_f(x), sqf_f(qadd(x, r1_q)), sqf_f(qadd(x, r2_q)))

    t2 = [None, ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))),
          (qneg(r1_q), (Fraction(0), Fraction(0))), (qneg(r2_q), (Fraction(0), Fraction(0)))]
    known = set(pt_tr(T) for T in t2) | set(pt_tr(ec_Qi_add(P_min, T, a_q, b_q)) for T in t2)

    centers = [(r1, r2), ((-r1[0], -r1[1]), gsub(r2, r1)), ((-r2[0], -r2[1]), gsub(r1, r2))]
    S1s = [set(sqfree_gauss(x) for x in two_isogeny_descent_Qi_exact(gadd(s1, s2), gmul(s1, s2), label)["S1"]) for s1, s2 in centers]
    unknown = [(b1, b2, sqfree_gauss(gmul(b1, b2)))
               for b1 in S1s[0] for b2 in S1s[1]
               if sqfree_gauss(gmul(b1, b2)) in S1s[2] and (b1, b2, sqfree_gauss(gmul(b1, b2))) not in known]

    zs = [(a, b) for a in range(-28, 29) for b in range(-28, 29) if not (a == 0 and b == 0)]
    zs.sort(key=lambda z: z[0]*z[0] + z[1]*z[1])
    z_u, z_v = zs[:480], zs[:120]

    for (b1, b2, b3) in unknown:
        for v_z in z_v:
            v2 = gmul(v_z, v_z)
            r1v, r2v = gmul(r1, v2), gmul(r2, v2)
            for u_z in z_u:
                bu2 = gmul(b1, gmul(u_z, u_z))
                s2 = gmul(gadd(bu2, r1v), b2)
                if q_sqrt_gauss((Fraction(s2[0]), Fraction(s2[1]))) is None: continue
                s3 = gmul(gadd(bu2, r2v), b3)
                if q_sqrt_gauss((Fraction(s3[0]), Fraction(s3[1]))) is None: continue
                X = qdiv((Fraction(bu2[0]), Fraction(bu2[1])), (Fraction(v2[0]), Fraction(v2[1])))
                rhs = qmul(X, qmul(qadd(X, r1_q), qadd(X, r2_q)))
                Y = q_sqrt_gauss(rhs)
                if Y is not None:
                    # Verify NOT in <P_min, E[2]> (its 2-descent triple is in unknown, which ALREADY proves independence mod 2E!!)
                    assert ec_Qi_order((X, Y), a_q, b_q, 12) == 0
                    print(f"  [RANK>=2 PROVEN] {label:16s}: min r1={r1}, r2={r2} | Q2.X={X} (triple={(b1,b2,b3)} not in <P_deg,E[2]>)")
                    return (r1, r2, P_min, (X, Y), (b1, b2, b3))
    print(f"  [selmer>=2, no small Q2] {label:16s}: min r1={r1}, r2={r2}, unknown={len(unknown)}")
    return None

# Check all 4 covers on (5, 2) [d = 29] and (6, 1) [d = 37]!
for args in [
    (5, 2, "A", (21, 0),  10, "(5,2) E_A^(21)"),
    (5, 2, "B", (21, 0),  10, "(5,2) E_B^(21)"),
    (5, 2, "C", (105, 0), 10, "(5,2) E_C^(105)"),
    (5, 2, "D", (5, 0),   10, "(5,2) E_D^(5)"),
    (5, 2, "D", (29, 0),   4, "(5,2) E_D^(29)"),
    (6, 1, "A", (35, 0),  12, "(6,1) E_A^(35)"),
    (6, 1, "B", (35, 0),  12, "(6,1) E_B^(35)"),
    (6, 1, "C", (0, 105), 12, "(6,1) E_C^(105i)"),
    (6, 1, "D", (0, 3),   12, "(6,1) E_D^(3i)"),
    (6, 1, "D", (0, 37),   2, "(6,1) E_D^(37i)"),
]:
    find_rank2_witness(*args)
