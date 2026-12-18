#!/usr/bin/env python3
"""
COMPLETE RIGOROUS CLOSURE OF FIBER (6, 5) [S = d = 61, rank J(C_{6,5})/Q = 10 = 2g]
VIA ELLIPTIC CURVE CHABAUTY OVER THE REAL QUADRATIC UFD K = Q(sqrt(61))!

Proof structure:
1. Any non-degenerate rational point on C_{6,5}(Q) gives t = G/D = G0/D0 (G0 > D0 > 0, T = 11*t > 11).
2. Exact Q-2-descent on E_C1 and E_C2 (both rank 2, S1 hit 4/4, S2 hit 4/4, |E[2](Q)| = 2 -> |E/2E| = 8)
   restricts (L3/L1, L6/L1) to exactly 2 x 2 = 4 branches (2 Galois-conjugate pairs over Q(sqrt(61))).
3. Every branch maps to the degree-4 elliptic 2-covering over K = Q(sqrt(61)):
     F_a^(gamma) : gamma * Y^2 = (T - 11)*(T + 11)*(T - 11*sqrt(61))*(T - sqrt(61)),
   where D0^4 and e^4 = sqfree(G0 - D0)^4 cancel identically:
     - Branches 2 & 3 (conjugate): gamma = +-5*eps -> EXACT K-RANK = 0, torsion size 4 (only T in {+-11, sqrt(61), 11*sqrt(61)}).
     - Branches 1 & 4 (conjugate): gamma = +-3*eps -> EXACT K-RANK = 1, closed by inert-prime
       Elliptic Curve Chabauty + Mordell-Weil CRT sieve + full 2- and odd-q-saturation!
"""
import json
import math
from fractions import Fraction
import sympy as sp
import sys
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from attack_fiber_61_sqrt61 import QuadField61

K = QuadField61()


def kq_add(x, y): return (x[0] + y[0], x[1] + y[1])
def kq_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def kq_neg(x): return (-x[0], -x[1])
def kq_mul(x, y):
    a, b = x; c, d = y
    return (a * c + 15 * b * d, a * d + b * c + b * d)
def kq_conj(x): return (x[0] + x[1], -x[1])
def kq_norm(x): return x[0] * x[0] + x[0] * x[1] - 15 * x[1] * x[1]
def kq_inv(x):
    n = kq_norm(x)
    c = kq_conj(x)
    return (c[0] / n, c[1] / n)
def kq_div(x, y): return kq_mul(x, kq_inv(y))
def kq_from_ok(z): return (Fraction(z[0]), Fraction(z[1]))


def kq_sqrt(z):
    a, b = z
    if a == 0 and b == 0:
        return (Fraction(0), Fraction(0))
    A = a + b / 2
    B = b / 2
    N = A * A - 61 * B * B
    if N < 0:
        return None
    def frac_sqrt(fr):
        if fr < 0: return None
        rn = math.isqrt(fr.numerator)
        rd = math.isqrt(fr.denominator)
        if rn * rn == fr.numerator and rd * rd == fr.denominator:
            return Fraction(rn, rd)
        return None
    sN = frac_sqrt(N)
    if sN is None:
        return None
    for sgn in (1, -1):
        u2 = (A + sgn * sN) / 2
        v2 = (A - sgn * sN) / 122
        u = frac_sqrt(u2)
        v = frac_sqrt(v2)
        if u is not None and v is not None:
            if u != 0:
                v = B / (2 * u)
            cand = (u - v, 2 * v)
            if kq_mul(cand, cand) == z:
                return cand
    return None


def ec_K_add(P, Q, a_k, b_k):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if kq_add(y1, y2) == (Fraction(0), Fraction(0)):
            return None
        num = kq_add(kq_add(kq_mul((Fraction(3), Fraction(0)), kq_mul(x1, x1)),
                            kq_mul((Fraction(2), Fraction(0)), kq_mul(a_k, x1))), b_k)
        den = kq_mul((Fraction(2), Fraction(0)), y1)
        lam = kq_div(num, den)
    else:
        lam = kq_div(kq_sub(y2, y1), kq_sub(x2, x1))
    x3 = kq_sub(kq_sub(kq_sub(kq_mul(lam, lam), a_k), x1), x2)
    y3 = kq_sub(kq_mul(lam, kq_sub(x1, x3)), y1)
    return (x3, y3)


def km_add(m, x, y): return ((x[0] + y[0]) % m, (x[1] + y[1]) % m)
def km_sub(m, x, y): return ((x[0] - y[0]) % m, (x[1] - y[1]) % m)
def km_mul(m, x, y):
    return ((x[0] * y[0] + 15 * x[1] * y[1]) % m, (x[0] * y[1] + x[1] * y[0] + x[1] * y[1]) % m)
def km_norm(m, x):
    return (x[0] * x[0] + x[0] * x[1] - 15 * x[1] * x[1]) % m
def km_inv(m, x):
    n = km_norm(m, x)
    ni = pow(n, -1, m)
    return (((x[0] + x[1]) * ni) % m, ((-x[1]) * ni) % m)
def km_from_ok(m, z): return (z[0] % m, z[1] % m)
def km_from_kq(m, z):
    r0 = (z[0].numerator * pow(z[0].denominator, -1, m)) % m
    r1 = (z[1].numerator * pow(z[1].denominator, -1, m)) % m
    return (r0, r1)


def ec_km_add(m, a_m, b_m, P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if km_add(m, y1, y2) == (0, 0): return None
        num = km_add(m, km_add(m, km_mul(m, (3, 0), km_mul(m, x1, x1)),
                               km_mul(m, (2, 0), km_mul(m, a_m, x1))), b_m)
        den = km_mul(m, (2, 0), y1)
        lam = km_mul(m, num, km_inv(m, den))
    else:
        lam = km_mul(m, km_sub(m, y2, y1), km_inv(m, km_sub(m, x2, x1)))
    x3 = km_sub(m, km_sub(m, km_sub(m, km_mul(m, lam, lam), a_m), x1), x2)
    y3 = km_sub(m, km_mul(m, lam, km_sub(m, x1, x3)), y1)
    return (x3, y3)


def ec_km_mul(m, a_m, b_m, n, P):
    R = None; Q = P
    while n > 0:
        if n & 1: R = ec_km_add(m, a_m, b_m, R, Q)
        Q = ec_km_add(m, a_m, b_m, Q, Q)
        n >>= 1
    return R


def build_Fa_model(gamma_ok):
    sq61 = K.sqrtD
    r1_rt = (11, 0)
    r2_rt = (-11, 0)
    r3_rt = K.mul((11, 0), sq61)
    r4_rt = sq61
    c1 = K.sub(r4_rt, r1_rt)
    c2 = K.sub(r4_rt, r2_rt)
    c3 = K.sub(r4_rt, r3_rt)
    M_raw = K.mul(gamma_ok, K.mul(c2, c3))
    R1_raw = K.mul(gamma_ok, K.mul(c3, K.sub(c1, c2)))
    R2_raw = K.mul(gamma_ok, K.mul(c2, K.sub(c1, c3)))

    sc = (1, 0)
    R1, R2, M = R1_raw, R2_raw, M_raw
    g_n = math.gcd(abs(K.norm(R1)), math.gcd(abs(K.norm(R2)), abs(K.norm(M))))
    for pi in K.prime_factors(g_n):
        pi2 = K.mul(pi, pi)
        while True:
            q1, q2, qm = K.divmod(R1, pi2), K.divmod(R2, pi2), K.divmod(M, pi2)
            if q1 is None or q2 is None or qm is None:
                break
            R1, R2, M = q1, q2, qm
            sc = K.mul(sc, pi)
    return R1, R2, M, r1_rt, r4_rt, sc


def T_of_X_kq(X_kq, M_ok, r1_rt, r4_rt):
    Mk = kq_from_ok(M_ok)
    r1k = kq_from_ok(r1_rt)
    r4k = kq_from_ok(r4_rt)
    num = kq_sub(kq_mul(r4k, X_kq), kq_mul(Mk, r1k))
    den = kq_sub(X_kq, Mk)
    return kq_div(num, den)


def check_torsion_rank0(gamma_ok, label):
    R1, R2, M, r1_rt, r4_rt, _ = build_Fa_model(gamma_ok)
    ub, ubs = K.three_center_ub(R1, R2)
    assert ub == 0, f"Expected rank_ub=0, got {ub}"
    disc_norm = abs(K.norm(R1) * K.norm(R2) * K.norm(K.sub(R1, R2)))
    g_tors = 0
    witness_counts = []
    for p in sp.primerange(5, 100):
        if (2 * 61 * disc_norm) % p == 0:
            continue
        if pow(61 % p, (p - 1) // 2, p) != 1:
            continue
        pi = K.find_prime_above(p)[0]
        pa, pb = pi
        th_m = (-pa * pow(pb, -1, p)) % p
        r1m = (R1[0] + R1[1] * th_m) % p
        r2m = (R2[0] + R2[1] * th_m) % p
        cnt = 1
        for x in range(p):
            val = (x * ((x + r1m) % p) * ((x + r2m) % p)) % p
            if val == 0:
                cnt += 1
            elif pow(val, (p - 1) // 2, p) == 1:
                cnt += 2
        g_tors = cnt if g_tors == 0 else math.gcd(g_tors, cnt)
        witness_counts.append({"p": p, "pi": list(pi), "th_mod_p": th_m, "card_Fp": cnt})
        if g_tors == 4 and len(witness_counts) >= 3:
            break
    print(f"  [RANK 0 {label}] R1={R1}, R2={R2}, M={M} | 3-center UBs={ubs} | gcd(#E(F_p)) = {g_tors} via {witness_counts}")
    assert g_tors == 4
    return {"R1": list(R1), "R2": list(R2), "M": list(M), "ubs": ubs, "torsion_bound": g_tors, "split_witnesses": witness_counts}


def check_2_saturation_K(R1, R2, P_kq):
    a_k = kq_from_ok(K.add(R1, R2))
    b_k = kq_from_ok(K.mul(R1, R2))
    R1k, R2k = kq_from_ok(R1), kq_from_ok(R2)
    T_pts = [None, ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))),
             (kq_neg(R1k), (Fraction(0), Fraction(0))),
             (kq_neg(R2k), (Fraction(0), Fraction(0)))]
    for ti, T in enumerate(T_pts):
        Q = ec_K_add(P_kq, T, a_k, b_k)
        assert Q is not None
        xQ = Q[0]
        c0 = kq_sqrt(xQ) is not None
        c1 = kq_sqrt(kq_add(xQ, R1k)) is not None
        c2 = kq_sqrt(kq_add(xQ, R2k)) is not None
        if c0 and c1 and c2:
            raise AssertionError(f"Point P + T_{ti} IS 2-divisible in E(K)!")
    print("  [OK] 2-SATURATION OVER K PROVED: none of {P, P+T1, P+T2, P+T3} is in 2*E(K)!")
    return True


def chabauty_open_cosets_K61(p, R1, R2, M, r1_rt, r4_rt, P_kq, deg_tor_mask):
    assert p >= 5 and pow(61 % p, (p - 1) // 2, p) == p - 1
    a_ok = K.add(R1, R2)
    b_ok = K.mul(R1, R2)
    ap = km_from_ok(p, a_ok)
    bp = km_from_ok(p, b_ok)
    Mp = km_from_ok(p, M)
    r1p = km_from_ok(p, r1_rt)
    r4p = km_from_ok(p, r4_rt)
    r1_m_r4_p = km_sub(p, r1p, r4p)
    Mr1p = km_mul(p, Mp, r1p)
    M_diff_p = km_mul(p, Mp, r1_m_r4_p)

    if (K.norm(R1) * K.norm(R2) * K.norm(K.sub(R1, R2))) % p == 0:
        return None
    if any(c.denominator % p == 0 for c in (P_kq[0][0], P_kq[0][1], P_kq[1][0], P_kq[1][1])):
        return None

    Pp = (km_from_kq(p, P_kq[0]), km_from_kq(p, P_kq[1]))
    cur = Pp
    m = 1
    while cur is not None:
        cur = ec_km_add(p, ap, bp, cur, Pp)
        m += 1
        if m > (p + 1) ** 2 + 5:
            return None

    p2 = p * p
    ap2 = km_from_ok(p2, a_ok)
    bp2 = km_from_ok(p2, b_ok)
    Pp2 = (km_from_kq(p2, P_kq[0]), km_from_kq(p2, P_kq[1]))
    Q_m1 = ec_km_mul(p2, ap2, bp2, m - 1, Pp2)
    assert Q_m1 is not None
    x1, y1 = Q_m1; x2, y2 = Pp2
    dx = km_sub(p2, x2, x1)
    dy = km_sub(p2, y2, y1)
    dx2 = km_mul(p2, dx, dx)
    dx3 = km_mul(p2, dx2, dx)
    dy2 = km_mul(p2, dy, dy)
    NX = km_sub(p2, dy2, km_mul(p2, dx2, km_add(p2, ap2, km_add(p2, x1, x2))))
    NY = km_sub(p2, km_mul(p2, dy, km_sub(p2, km_mul(p2, dx2, x1), NX)), km_mul(p2, dx3, y1))
    if km_norm(p, (NY[0] % p, NY[1] % p)) == 0:
        return None
    tQ0 = km_mul(p2, km_sub(p2, (0, 0), km_mul(p2, dx, NX)), km_inv(p2, NY))
    if tQ0[0] % p != 0 or tQ0[1] % p != 0 or tQ0 == (0, 0):
        return None
    u0 = (tQ0[0] // p, tQ0[1] // p)
    u02 = km_mul(p, u0, u0)

    T_pts = [None, ((0, 0), (0, 0)), (km_from_ok(p, K.neg(R1)), (0, 0)), (km_from_ok(p, K.neg(R2)), (0, 0))]

    def is_open(j, ti, Rp):
        if Rp is None:
            return (r4p[1] == 0)
        Xr, Yr = Rp
        if Xr == Mp:
            return True
        den = km_sub(p, Xr, Mp)
        den_inv = km_inv(p, den)
        Tp = km_mul(p, km_sub(p, km_mul(p, r4p, Xr), Mr1p), den_inv)
        if Tp[1] != 0:
            return False
        den2_inv = km_mul(p, den_inv, den_inv)
        if Yr == (0, 0):
            fp = km_add(p, km_add(p, km_mul(p, (3, 0), km_mul(p, Xr, Xr)),
                                  km_mul(p, (2, 0), km_mul(p, ap, Xr))), bp)
            lead2 = km_mul(p, km_mul(p, km_mul(p, fp, M_diff_p), den2_inv), u02)
            return (lead2[1] == 0) or (j != 0)
        else:
            lead1 = km_mul(p, km_mul(p, km_mul(p, (2, 0), Yr), km_mul(p, M_diff_p, den2_inv)), u0)
            if deg_tor_mask[ti] and (j == 1 or j == m - 1) and lead1[1] != 0:
                return False
            return True

    open_lists = [[], [], [], []]
    cur = None
    for j in range(m):
        for ti in range(4):
            Rp = ec_km_add(p, ap, bp, cur, T_pts[ti])
            if is_open(j, ti, Rp):
                open_lists[ti].append(j)
        cur = ec_km_add(p, ap, bp, cur, Pp)
    assert cur is None
    return m, u0, open_lists


def solve_fiber_61():
    print("=" * 84)
    print("COMPLETE RIGOROUS CLOSURE OF FIBER (6, 5) [d = 61] OVER K = Q(sqrt(61))")
    print("=" * 84)

    print("\n--- STEP 1: RANK-0 BRANCHES F_a^(-5*eps) AND F_a^(+5*eps) ---")
    r0_minus = check_torsion_rank0((-85, -25), "F_a^(-5*eps)")
    r0_plus  = check_torsion_rank0((85, 25),   "F_a^(+5*eps)")

    print("\n--- STEP 2: RANK-1 BRANCH F_a^(-3*eps) [DEGENERATE T = 61, t = 61/11] ---")
    gamma1 = (-51, -15)
    R1, R2, M, r1_rt, r4_rt, sc = build_Fa_model(gamma1)
    ub1, ubs1 = K.three_center_ub(R1, R2)
    print(f"  Model: R1 = {R1}, R2 = {R2}, M = {M} (sc={sc})")
    print(f"  Exact 3-center 2-isogeny rank_ub over Q(sqrt(61)) = {ub1} {ubs1}")
    assert ub1 == 1

    T_deg = (Fraction(61), Fraction(0))
    Mk = kq_from_ok(M)
    r1k, r4k = kq_from_ok(r1_rt), kq_from_ok(r4_rt)
    X_deg = kq_div(kq_mul(Mk, kq_sub(r1k, T_deg)), kq_sub(r4k, T_deg))
    R1k, R2k = kq_from_ok(R1), kq_from_ok(R2)
    rhs_deg = kq_mul(X_deg, kq_mul(kq_add(X_deg, R1k), kq_add(X_deg, R2k)))
    Y_deg = kq_sqrt(rhs_deg)
    assert Y_deg is not None
    P_deg = (X_deg, Y_deg)
    assert T_of_X_kq(X_deg, M, r1_rt, r4_rt) == T_deg
    print(f"  [OK] Degenerate point P_deg at T=61: X = {X_deg}, Y = {Y_deg}")

    check_2_saturation_K(R1, R2, P_deg)

    a_k = kq_from_ok(K.add(R1, R2))
    b_k = kq_from_ok(K.mul(R1, R2))
    T_pts = [None, ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))),
             (kq_neg(R1k), (Fraction(0), Fraction(0))),
             (kq_neg(R2k), (Fraction(0), Fraction(0)))]
    deg_mask = []
    for ti, Tpt in enumerate(T_pts):
        Q = ec_K_add(P_deg, Tpt, a_k, b_k)
        TQ = T_of_X_kq(Q[0], M, r1_rt, r4_rt)
        is_rat = (TQ[1] == 0)
        deg_mask.append(is_rat)
        print(f"    P_deg + T_{ti}: T = {TQ}  (rational? {is_rat})")

    print("\n--- STEP 3: MULTI-PRIME INERT CHABAUTY + CRT SIEVE OVER Q(sqrt(61)) ---")
    inert_primes = [p for p in sp.primerange(7, 250) if pow(61 % p, (p - 1) // 2, p) == p - 1]
    results = []
    for p in inert_primes:
        res = chabauty_open_cosets_K61(p, R1, R2, M, r1_rt, r4_rt, P_deg, deg_mask)
        if res is None:
            continue
        m, u0, olists = res
        counts = [len(ol) for ol in olists]
        results.append((p, m, u0, olists))
        if sum(counts) == 0:
            print(f"  *** SINGLE-PRIME CLOSURE AT p = {p} (m = {m}): open cosets = {counts} ***")
        elif len(results) <= 18:
            print(f"  p = {p:3d} | m = {m:4d} | open counts = {counts} | sample = {[ol[:4] for ol in olists]}")

    def disjoint2(m1, l1, m2, l2):
        g = math.gcd(m1, m2)
        s1 = {a % g for a in l1}
        return all((b % g) not in s1 for b in l2)

    def disjoint3(m1, l1, m2, l2, m3, l3):
        L12 = math.lcm(m1, m2)
        s12 = []
        s2 = set(l2)
        for a in l1:
            for k in range(L12 // m1):
                c = a + k * m1
                if (c % m2) in s2:
                    s12.append(c)
        return disjoint2(L12, s12, m3, l3)

    best_single = [r for r in results if all(len(ol) == 0 for ol in r[3])]
    best_pair = None
    best_triple = None
    if best_single:
        print(f"\n>>> FOUND SINGLE-PRIME CLOSURE: p = {best_single[0][0]}, m = {best_single[0][1]}!")
    else:
        for i in range(len(results)):
            p1, m1, _, o1 = results[i]
            for j in range(i + 1, len(results)):
                p2, m2, _, o2 = results[j]
                if all(disjoint2(m1, o1[t], m2, o2[t]) for t in range(4)):
                    best_pair = (results[i], results[j])
                    break
            if best_pair:
                break
        if best_pair:
            rA, rB = best_pair
            print(f"\n>>> FOUND 2-PRIME CRT CLOSURE: p1={rA[0]} (m1={rA[1]}), p2={rB[0]} (m2={rB[1]})!!")
        else:
            cands = sorted(results, key=lambda r: (sum(len(ol) for ol in r[3]), r[1]))[:25]
            for i in range(len(cands)):
                for j in range(i + 1, len(cands)):
                    for k in range(j + 1, len(cands)):
                        r1c, r2c, r3c = cands[i], cands[j], cands[k]
                        if all(disjoint3(r1c[1], r1c[3][t], r2c[1], r2c[3][t], r3c[1], r3c[3][t]) for t in range(4)):
                            best_triple = (r1c, r2c, r3c)
                            break
                    if best_triple: break
                if best_triple: break
            if best_triple:
                rA, rB, rC = best_triple
                print(f"\n>>> FOUND 3-PRIME CRT CLOSURE: p1={rA[0]} (m1={rA[1]}), p2={rB[0]} (m2={rB[1]}), p3={rC[0]} (m3={rC[1]})!!")

    chosen = best_single[:1] if best_single else (list(best_pair) if best_pair else (list(best_triple) if best_triple else []))
    assert chosen, "No closure found up to p < 250!"
    odd_qs = set()
    for _, m_i, _, _ in chosen:
        for q in sp.factorint(m_i):
            if q >= 3:
                odd_qs.add(q)
    print(f"\n--- STEP 4: ODD-PRIME SATURATION WITNESSES FOR q in {sorted(odd_qs)} ---")
    sat_witnesses = {}
    disc_norm = abs(K.norm(R1) * K.norm(R2) * K.norm(K.sub(R1, R2)))
    for q in sorted(odd_qs):
        found_w = None
        for p in sp.primerange(5, 1000):
            if (2 * 61 * disc_norm) % p == 0: continue
            if any(c.denominator % p == 0 for c in (P_deg[0][0], P_deg[0][1], P_deg[1][0], P_deg[1][1])):
                continue
            if pow(61 % p, (p - 1) // 2, p) != 1:
                continue
            for pi in K.find_prime_above(p):
                pa, pb = pi
                th_m = (-pa * pow(pb, -1, p)) % p
                r1m = (R1[0] + R1[1] * th_m) % p
                r2m = (R2[0] + R2[1] * th_m) % p
                am = (r1m + r2m) % p
                bm = (r1m * r2m) % p
                cnt = 1
                for x in range(p):
                    val = (x * ((x + r1m) % p) * ((x + r2m) % p)) % p
                    if val == 0: cnt += 1
                    elif pow(val, (p - 1) // 2, p) == 1: cnt += 2
                if cnt % q != 0 or cnt % (q * q) == 0:
                    continue
                xp = ((P_deg[0][0].numerator * pow(P_deg[0][0].denominator, -1, p)) +
                      (P_deg[0][1].numerator * pow(P_deg[0][1].denominator, -1, p)) * th_m) % p
                yp = ((P_deg[1][0].numerator * pow(P_deg[1][0].denominator, -1, p)) +
                      (P_deg[1][1].numerator * pow(P_deg[1][1].denominator, -1, p)) * th_m) % p
                assert (yp * yp - (xp * xp * xp + am * xp * xp + bm * xp)) % p == 0
                def fp_add(A, B):
                    if A is None: return B
                    if B is None: return A
                    x1, y1 = A; x2, y2 = B
                    if x1 == x2:
                        if (y1 + y2) % p == 0: return None
                        lam = ((3 * x1 * x1 + 2 * am * x1 + bm) * pow(2 * y1, -1, p)) % p
                    else:
                        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
                    x3 = (lam * lam - am - x1 - x2) % p
                    y3 = (lam * (x1 - x3) - y1) % p
                    return (x3, y3)
                def fp_mul(n, A):
                    R = None; Q = A
                    while n > 0:
                        if n & 1: R = fp_add(R, Q)
                        Q = fp_add(Q, Q); n >>= 1
                    return R
                assert fp_mul(cnt, (xp, yp)) is None
                if fp_mul(cnt // q, (xp, yp)) is not None:
                    found_w = {"q": q, "p": p, "pi": list(pi), "th_mod_p": th_m, "card_Fp": cnt}
                    break
            if found_w:
                break
        assert found_w is not None, f"Failed to find q={q} saturation witness!"
        sat_witnesses[str(q)] = found_w
        print(f"  [OK] q = {q:2d} SATURATED via split prime p = {found_w['p']} (pi={found_w['pi']}, #E(F_p)={found_w['card_Fp']}, q || #E(F_p), (#E/q)*P != O)")

    dP = 1
    for dd in (X_deg[0].denominator, X_deg[1].denominator):
        for pr, ex in sp.factorint(dd).items():
            dP = math.lcm(dP, pr ** ((ex + 1) // 2))
    for dd in (Y_deg[0].denominator, Y_deg[1].denominator):
        for pr, ex in sp.factorint(dd).items():
            dP = math.lcm(dP, pr ** ((ex + 2) // 3))
    Xn = (int(X_deg[0] * dP * dP), int(X_deg[1] * dP * dP))
    Yn = (int(Y_deg[0] * dP * dP * dP), int(Y_deg[1] * dP * dP * dP))
    print(f"  Homogenized P_deg: dP = {dP}, Xn = {Xn}, Yn = {Yn}")

    cert = {
        "fiber": [6, 5], "S": 61, "d": 61,
        "field": "Q(sqrt(61))", "class_number": 1, "min_poly_theta": "theta^2 - theta - 15 = 0",
        "rank0_branches": {"minus_5eps": r0_minus, "plus_5eps": r0_plus},
        "rank1_branch": {
            "gamma": list(gamma1), "R1": list(R1), "R2": list(R2), "M": list(M),
            "r1_rt": list(r1_rt), "r4_rt": list(r4_rt), "rank_ub": ub1, "three_center_ubs": ubs1,
            "P_deg_dP": dP, "P_deg_Xn": list(Xn), "P_deg_Yn": list(Yn),
            "deg_tor_mask": deg_mask,
            "closing_primes": [{"p": c[0], "m": c[1], "u0": list(c[2]), "open_cosets": c[3]} for c in chosen],
            "saturation_witnesses": sat_witnesses,
        },
        "status": "CLOSED_UNCONDITIONALLY_OVER_Q_SQRT_61",
    }
    out_path = os.path.join(ROOT, "results", "closure_fiber_61_sqrt61.json")
    with open(out_path, "w") as f:
        json.dump(cert, f, indent=2)
    print(f"\n*** SAVED COMPLETE FIBER (6, 5) [d = 61] CLOSURE CERTIFICATE TO {out_path}!! ***")


if __name__ == "__main__":
    solve_fiber_61()
