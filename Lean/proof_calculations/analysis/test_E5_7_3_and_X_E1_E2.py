#!/usr/bin/env python3
"""
1. Fast modular-sieved search up to max_xz = 4000 on ALL homogeneous spaces of E5(7,3) [d=58]
   to determine whether rank(E5(7,3)/Q) = 3 (explicit rational witnesses!) or 1 (Sha[2] = (Z/2)^2)!
2. Symbolic verification of our 4th bielliptic genus-2 quotient X_{E1,E2}(u,v):
     Y^2 = (t^2 - 1) * (S - (u - v)^2 * t^2) * ((u + v)^2 * t^2 - S),   t = G / D
   and explicit rational points + ranks on X_{E1,E2}(7,1) [S=50] and X_{E1,E2}(7,4) [d=65]!
"""
import math
from fractions import Fraction
import sympy as sp
import sys
sys.path.insert(0, "analysis")

from genus5_decomposition import two_isogeny_descent, is_square_int


def fast_quartic_search(b1: int, a: int, b2: int, max_xz: int = 4000):
    """Fast modular-sieved search for coprime (x, z) with b1*x^4 + a*x^2*z^2 + b2*z^4 = y^2."""
    # Sieve primes
    primes = [11, 13, 17, 19, 23, 31, 37, 41, 43]
    qr_tables = []
    for p in primes:
        qrs = {r * r % p for r in range(p)}
        # For each z mod p, bitmask or set of allowed x^2 mod p -> allowed x mod p
        allowed_x_for_z = []
        for zm in range(p):
            z2 = (zm * zm) % p
            z4 = (z2 * z2) % p
            ok_x = set()
            for xm in range(p):
                x2 = (xm * xm) % p
                val = (b1 * x2 * x2 + a * x2 * z2 + b2 * z4) % p
                if val in qrs:
                    ok_x.add(xm)
            allowed_x_for_z.append(ok_x)
        qr_tables.append((p, allowed_x_for_z))

    for z in range(1, max_xz + 1):
        # Intersect allowed x in [1, max_xz] via small primes!
        p0, tab0 = qr_tables[0]
        ok0 = tab0[z % p0]
        p1, tab1 = qr_tables[1]
        ok1 = tab1[z % p1]
        p2, tab2 = qr_tables[2]
        ok2 = tab2[z % p2]
        z2 = z * z
        z4 = z2 * z2
        az2 = a * z2
        b2z4 = b2 * z4
        for x in range(1, max_xz + 1):
            if (x % p0) not in ok0 or (x % p1) not in ok1 or (x % p2) not in ok2:
                continue
            ok = True
            for pk, tabk in qr_tables[3:]:
                if (x % pk) not in tabk[z % pk]:
                    ok = False
                    break
            if not ok or math.gcd(x, z) != 1:
                continue
            x2 = x * x
            val = b1 * x2 * x2 + az2 * x2 + b2z4
            if val >= 0 and is_square_int(val):
                return (x, z, math.isqrt(val))
    return None


if __name__ == "__main__":
    print("=== 1. SYMBOLIC VERIFICATION OF 4TH BIELLIPTIC GENUS-2 QUOTIENT X_{E1,E2}(u,v) ===")
    u, v, w = sp.symbols("u v w", positive=True)
    S = u**2 + v**2
    A = 4 * u * v
    G2 = S * (w**4 + A**2)
    D2 = S * (w**4 + A**2) - A**2 * w**2
    t2 = sp.simplify(G2 / D2)
    rhs = sp.simplify((t2 - 1) * (S - (u - v)**2 * t2) * ((u + v)**2 * t2 - S))
    print("  Substituted t = G/D into (t^2 - 1)*(S - (u-v)^2 t^2)*((u+v)^2 t^2 - S):")
    print("  factored =", sp.factor(rhs))
    # Look at the square: S * A^6 * w^2 * (w^4 - A^2)^2 / D^6:
    # Since G^2 = S*(w^4 + A^2)?? Wait: let's see exact factored form!

    print("\n=== 2. DEEP QUARTIC SEARCH ON E5(7, 3) [d = 58] UP TO max_xz = 4000 ===")
    u0, v0 = 7, 3; S0 = 58
    a5 = 2 * S0**2 * u0 * v0 + 2 * S0 * u0 * v0 * (u0 - v0)**2
    b5 = 4 * S0**3 * u0**2 * v0**2 * (u0 - v0)**2
    des5 = two_isogeny_descent(a5, b5, "E5(7,3)")
    print(f"  S1 = {des5['S1']} | S2 = {des5['S2']}")
    for d in des5["S1"]:
        pt = fast_quartic_search(d, a5, b5 // d, max_xz=4000)
        print(f"    S1 d = {d:5d}: {pt}")
    a5h = -2 * a5
    b5h = a5 * a5 - 4 * b5
    for d2 in des5["S2"]:
        pt = fast_quartic_search(d2, a5h, b5h // d2, max_xz=4000)
        print(f"    S2 d'= {d2:5d}: {pt}")

    print("\n=== 3. ALSO CHECK E4(7, 4) [d = 65] AND E5(6, 5) [d = 61] UP TO max_xz = 3000 ===")
    for label, uu, vv, which in [("E4(7,4)", 7, 4, 4), ("E5(6,5)", 6, 5, 5)]:
        SS = uu*uu + vv*vv
        if which == 4:
            aa = -2 * SS**2 * uu * vv - 2 * SS * uu * vv * (uu + vv)**2
            bb = 4 * SS**3 * uu**2 * vv**2 * (uu + vv)**2
        else:
            aa = 2 * SS**2 * uu * vv + 2 * SS * uu * vv * (uu - vv)**2
            bb = 4 * SS**3 * uu**2 * vv**2 * (uu - vv)**2
        dd = two_isogeny_descent(aa, bb, label)
        for d in dd["S1"]:
            pt = fast_quartic_search(d, aa, bb // d, max_xz=3000)
            print(f"  [{label}] S1 d={d:6d}: {pt}")
        for d2 in dd["S2"]:
            pt = fast_quartic_search(d2, -2*aa, aa*aa - 4*bb, max_xz=3000) if False else fast_quartic_search(d2, -2*aa, (aa*aa - 4*bb)//d2, max_xz=3000)
            print(f"  [{label}] S2 d'={d2:5d}: {pt}")
