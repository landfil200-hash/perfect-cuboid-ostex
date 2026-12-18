#!/usr/bin/env python3
"""Exact Python mirror of Lean 4 Module 26 ZpI.openCosetsAll4 for Figure 1 audit data."""
import json
import math


def addM(m, a, b): return ((a[0] + b[0]) % m, (a[1] + b[1]) % m)
def subM(m, a, b): return ((a[0] - b[0]) % m, (a[1] - b[1]) % m)
def mulM(m, a, b): return ((a[0]*b[0] - a[1]*b[1]) % m, (a[0]*b[1] + a[1]*b[0]) % m)
def invM(p, k, z):
    m = p ** k
    n = (z[0]*z[0] + z[1]*z[1]) % m
    ni = pow(n, -1, m)
    return ((z[0]*ni) % m, (-z[1]*ni) % m)

def ecAddM(p, k, a, b, P, Q):
    m = p ** k
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if addM(m, y1, y2) == (0, 0): return None
        num = addM(m, addM(m, mulM(m, (3 % m, 0), mulM(m, x1, x1)),
                              mulM(m, (2 % m, 0), mulM(m, a, x1))), b)
        den = mulM(m, (2 % m, 0), y1)
        lam = mulM(m, num, invM(p, k, den))
    else:
        lam = mulM(m, subM(m, y2, y1), invM(p, k, subM(m, x2, x1)))
    x3 = subM(m, subM(m, subM(m, mulM(m, lam, lam), a), x1), x2)
    y3 = subM(m, mulM(m, lam, subM(m, x1, x3)), y1)
    return (x3, y3)

def ecMulM(p, k, a, b, n, P):
    acc, Q = None, P
    while n > 0:
        if n & 1: acc = ecAddM(p, k, a, b, acc, Q)
        n >>= 1
        if n > 0: Q = ecAddM(p, k, a, b, Q, Q)
    return acc

def open_cosets_all4(p, m, r1, r2, scale, Px, Py):
    a = (r1[0] + r2[0], r1[1] + r2[1])
    b = (r1[0]*r2[0] - r1[1]*r2[1], r1[0]*r2[1] + r1[1]*r2[0])
    mod2 = p * p
    am2, bm2 = (a[0] % mod2, a[1] % mod2), (b[0] % mod2, b[1] % mod2)
    P0 = ((Px[0] % mod2, Px[1] % mod2), (Py[0] % mod2, Py[1] % mod2))
    Q1 = ecMulM(p, 2, am2, bm2, m - 1, P0)
    (x1, y1), (x2, y2) = Q1, P0
    dx, dy = subM(mod2, x2, x1), subM(mod2, y2, y1)
    dx2 = mulM(mod2, dx, dx)
    dx3 = mulM(mod2, dx2, dx)
    dy2 = mulM(mod2, dy, dy)
    NX = subM(mod2, dy2, mulM(mod2, dx2, addM(mod2, am2, addM(mod2, x1, x2))))
    NY = subM(mod2, mulM(mod2, dy, subM(mod2, mulM(mod2, dx2, x1), NX)), mulM(mod2, dx3, y1))
    tQ0 = mulM(mod2, subM(mod2, (0, 0), mulM(mod2, dx, NX)), invM(p, 2, NY))
    assert tQ0[0] % p == 0 and tQ0[1] % p == 0 and tQ0 != (0, 0)
    u0 = (tQ0[0] // p, tQ0[1] // p)
    u02 = mulM(p, u0, u0)

    ap, bp = (a[0] % p, a[1] % p), (b[0] % p, b[1] % p)
    sp = (scale[0] % p, scale[1] % p)
    spInv = invM(p, 1, sp)
    Pp = ((Px[0] % p, Px[1] % p), (Py[0] % p, Py[1] % p))
    T = [None, ((0, 0), (0, 0)), ((-r1[0] % p, -r1[1] % p), (0, 0)), ((-r2[0] % p, -r2[1] % p), (0, 0))]

    def check_pt(j, ti, Rp):
        if Rp is None:
            return mulM(p, sp, u02)[1] == 0
        Xr, Yr = Rp
        xp = mulM(p, mulM(p, (4 % p, 0), Xr), spInv)
        if xp[1] != 0:
            return False
        if Yr == (0, 0):
            fp = addM(p, addM(p, mulM(p, (3 % p, 0), mulM(p, Xr, Xr)),
                                 mulM(p, (2 % p, 0), mulM(p, ap, Xr))), bp)
            lead = mulM(p, mulM(p, mulM(p, (4 % p, 0), fp), spInv), u02)
            return lead[1] == 0
        lead = mulM(p, mulM(p, mulM(p, (8 % p, 0), Yr), spInv), u0)
        if ti == 0 and (j == 1 or j == m - 1) and lead[1] != 0:
            return False
        return True

    opens = [[], [], [], []]
    cur = None
    for j in range(m):
        if j > 0: assert cur is not None
        for ti in range(4):
            Rp = cur if ti == 0 else ecAddM(p, 1, ap, bp, cur, T[ti])
            if check_pt(j, ti, Rp):
                opens[ti].append(j)
        cur = ecAddM(p, 1, ap, bp, cur, Pp)
    assert cur is None
    return opens


CASES = [
    ("(2,1) d=5: E_B^(3)",   7, 10, 11, 16,  (120, 90),     (0, 150),    (45, -60),     (180, -240),   (2700, -3600)),
    ("(2,1) d=5: E_B^(15)",  7, 10, 11, 16,  (600, 450),    (0, 750),    (225, -300),   (225, -300),   (12375, 2250)),
    ("(3,1) d=10: E_B^(i)",  7, 10, 31, 63,  (-240, 180),   (-300, 0),   (60, 80),      (540, 720),    (3600, -25200)),
    ("(3,1) d=10: E_B^(5)",  7, 10, 31, 126, (900, 1200),   (0, 1500),   (400, -300),   (400, -300),   (26000, 18000)),
    ("(3,2) d=13: E_B^(5)", 11, 26, 23, 32,  (4680, 1950),  (0, 5070),   (325, -780),   (2925, -7020), (190125, -456300)),
    ("(3,2) d=13: E_B^(65)",11, 26, 23, 32,  (60840, 25350),(0, 65910),  (4225, -10140),(16900, -40560),(10106200, -1977300)),
]

out = []
for label, p1, m1, p2, m2, r1, r2, scale, Px, Py in CASES:
    o1 = open_cosets_all4(p1, m1, r1, r2, scale, Px, Py)
    o2 = open_cosets_all4(p2, m2, r1, r2, scale, Px, Py)
    g = math.gcd(m1, m2)
    surv = sum(len(set(a % g for a in o1[ti]) & set(b % g for b in o2[ti])) for ti in range(4))
    assert surv == 0
    tot1, tot2 = 4 * m1, 4 * m2
    n1, n2 = sum(len(x) for x in o1), sum(len(x) for x in o2)
    rec = {
        "label": label, "p1": p1, "m1": m1, "p2": p2, "m2": m2, "gcd_m": g,
        "total_cosets_p1": tot1, "open_cosets_p1": n1, "pct_open_p1": round(100.0 * n1 / tot1, 2),
        "total_cosets_p2": tot2, "open_cosets_p2": n2, "pct_open_p2": round(100.0 * n2 / tot2, 2),
        "crt_survivors": surv,
        "open_p1_by_torsion": o1, "open_p2_by_torsion": o2,
    }
    out.append(rec)
    print(f"{label:24s} | p1={p1:2d} (m={m1:3d}): {n1:2d}/{tot1:3d} ({rec['pct_open_p1']:5.1f}%) | "
          f"p2={p2:2d} (m={m2:3d}): {n2:2d}/{tot2:3d} ({rec['pct_open_p2']:5.1f}%) | gcd={g:2d} | CRT surv={surv}")

with open("results/chabauty_coset_audit.json", "w") as f:
    json.dump(out, f, indent=2)
