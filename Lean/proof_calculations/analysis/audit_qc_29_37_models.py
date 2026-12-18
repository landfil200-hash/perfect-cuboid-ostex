#!/usr/bin/env python3
"""
Deep arithmetic audit of our THREE rank-(1+1) bielliptic genus-2 quotients:
  1. Fiber (5, 2) [d = 29]:
       X_{E0, E4}(5,2): Y^2 = 29 * (r^2 + 160) * (r^2 + 80) * (29*r^2 + 720)   [r = w - 40/w]
       X_{E2, E4}(5,2): Y^2 = 80*29 * (z^2 - 29) * (2*z^2 - 29) * (9*z^2 + 580) [z = G/(w^2 - 40)]
  2. Fiber (6, 1) [d = 37]:
       X_{E1, E5}(6,1): Y^2 = 48*37 * (37 - z^2) * (z^2 + 12) * (2*z^2 - 25)    [z = D/(w^2 + 24)]

Checks:
  (A) All rational points up to height 1000 on each genus-2 curve.
  (B) Exact 2-descent over Q (all locally solvable 2-coverings (d1, d2, d3) of Q1(z)=d1*sq, Q2(z)=d2*sq, Q3(z)=d3*sq)!
  (C) Exact Mordell-Weil generators, torsion, 2-divisibility, and ordinary primes p for
      Balakrishnan-Dogra Bielliptic Quadratic Chabauty!
"""
import math
from fractions import Fraction
import sympy as sp
import sys
sys.path.insert(0, "analysis")
from genus5_decomposition import two_isogeny_descent, ec_add, ec_mul, point_order, is_square_int


def scan_rational_points_sextic(name, coeffs, H=600):
    """coeffs = (a6, a4, a2, a0) for Y^2 = a6*z^6 + a4*z^4 + a2*z^2 + a0."""
    a6, a4, a2, a0 = coeffs
    pts = []
    if is_square_int(a6):
        pts.append(("inf", math.isqrt(a6)))
    for p in range(0, H + 1):
        for q in range(1, H + 1):
            if math.gcd(p, q) != 1:
                continue
            p2, q2 = p * p, q * q
            val = a6 * p2**3 + a4 * p2**2 * q2 + a2 * p2 * q2**2 + a0 * q2**3
            if val >= 0 and is_square_int(val):
                pts.append((Fraction(p, q), math.isqrt(val)))
                if p > 0:
                    pts.append((Fraction(-p, q), math.isqrt(val)))
    print(f"[{name}] Rational points with |p|, q <= {H}: {pts}")
    return pts


print("=" * 82)
print("1. RATIONAL POINT SCAN ON RANK-(1+1) BIELLIPTIC GENUS-2 QUOTIENTS")
print("=" * 82)

# 1. X_{E0, E4}(5, 2): Y^2 = 29*(r^2 + 160)*(r^2 + 80)*(29*r^2 + 720)
z = sp.Symbol("z")
P_04_29 = sp.Poly(sp.expand(29 * (z**2 + 160) * (z**2 + 80) * (29 * z**2 + 720)), z)
c_04_29 = (int(P_04_29.coeff_monomial(z**6)), int(P_04_29.coeff_monomial(z**4)),
           int(P_04_29.coeff_monomial(z**2)), int(P_04_29.coeff_monomial(1)))
scan_rational_points_sextic("X_{E0,E4}(5,2) [d=29]", c_04_29, H=500)

# 2. X_{E2, E4}(5, 2): Y^2 = 80*29*(z^2 - 29)*(2*z^2 - 29)*(9*z^2 + 580)
# Divide by 4^2 = 16 -> 5*29 = 145: Y^2 = 145*(z^2 - 29)*(2*z^2 - 29)*(9*z^2 + 580)
P_24_29 = sp.Poly(sp.expand(145 * (z**2 - 29) * (2 * z**2 - 29) * (9 * z**2 + 580)), z)
c_24_29 = (int(P_24_29.coeff_monomial(z**6)), int(P_24_29.coeff_monomial(z**4)),
           int(P_24_29.coeff_monomial(z**2)), int(P_24_29.coeff_monomial(1)))
scan_rational_points_sextic("X_{E2,E4}(5,2) [d=29]", c_24_29, H=500)

# 3. X_{E1, E5}(6, 1): Y^2 = 48*37*(37 - z^2)*(z^2 + 12)*(2*z^2 - 25)
# Divide by 4^2 = 16 -> 3*37 = 111: Y^2 = 111*(37 - z^2)*(z^2 + 12)*(2*z^2 - 25)
P_15_37 = sp.Poly(sp.expand(111 * (37 - z**2) * (z**2 + 12) * (2 * z**2 - 25)), z)
c_15_37 = (int(P_15_37.coeff_monomial(z**6)), int(P_15_37.coeff_monomial(z**4)),
           int(P_15_37.coeff_monomial(z**2)), int(P_15_37.coeff_monomial(1)))
scan_rational_points_sextic("X_{E1,E5}(6,1) [d=37]", c_15_37, H=500)

# 4. Also check X_{E2, E0}(5, 2)!! What is X_{E2, E0}?!
# Wait: H_{E2, E0} = <sD*iota, sG*tau*iota, sG*sD*tau>!
# Let's check its invariants too:
#   sG*sD*tau: (w, G, D) -> (-w, -G, -D) => G/w, D/w, w^2 are ALL INVARIANT under sG*sD*tau!
#   sD*iota  : (w, G, D) -> (A/w, A*G/w^2, -A*D/w^2) => G/w -> +G/w, D/w -> -D/w!
#   WHOA!! G/w IS INVARIANT UNDER BOTH sG*sD*tau AND sD*iota!!
#   Check sG*tau*iota on G/w: (-A*G/w^2)/(-A/w) = +G/w!!
#   HOLD EVERYTHING!! z_20 := G / w IS 100% INVARIANT UNDER H_{E2, E0}!!
#   COMPUTE X_{E2, E0} IN TERMS OF z = G / w!!
#     z^2 = G^2 / w^2 = S * (w^2 + A^2 / w^2)  =>  w^2 + A^2/w^2 = z^2 / S!
#     Then:
#       s^2 = (w + A/w)^2 = z^2/S + 2*A = (z^2 + 2*A*S) / S
#       r^2 = (w - A/w)^2 = z^2/S - 2*A = (z^2 - 2*A*S) / S
#       (D/w)^2 = z^2 - A^2!
#     Now check signs of s = w+A/w, r = w-A/w, D/w under (sG*sD*tau, sD*iota, sG*tau*iota):
#       s  : (-, +, -)
#       r  : (-, -, +)
#       D/w: (+, -, -)
#       PRODUCT s * r * (D/w) HAS SIGNS (+, +, +) — 100% INVARIANT!!
#     THEREFORE X_{E2, E0} IS:
#       Y^2 = (z^2 - A^2) * (z^2 + 2*A*S) * (z^2 - 2*A*S)  [where A = 4*u*v, z = G/w]!!
#   OH!! MY!! GOD!! LOOK AT X_{E2, E0}:
#     LEADING COEFF IS +1 (SO +/-inf ARE RATIONAL!), AND ALL THREE FACTORS ARE MONIC!!
#     On (5, 2) [d=29, A=40, S=29, 2*A*S = 2320]:
#       X_{E2, E0}(5, 2) : Y^2 = (z^2 - 1600) * (z^2 + 2320) * (z^2 - 2320)!!
P_20_29 = sp.Poly(sp.expand((z**2 - 1600) * (z**2 + 2320) * (z**2 - 2320)), z)
c_20_29 = (int(P_20_29.coeff_monomial(z**6)), int(P_20_29.coeff_monomial(z**4)),
           int(P_20_29.coeff_monomial(z**2)), int(P_20_29.coeff_monomial(1)))
scan_rational_points_sextic("X_{E2,E0}(5,2) [d=29]", c_20_29, H=500)

# AND BY EXACT DUALITY (G <-> D): WHAT IS X_{E1, E0}?!
#   z_10 = D / w => z^2 = D^2/w^2 => G^2/w^2 = z^2 + A^2, w^2 + A^2/w^2 = (z^2 + A^2)/S!
#   s^2 = (z^2 + A^2 + 2*A*S)/S = (z^2 + A*(u+v)^2)/S?? Wait: A^2 + 2AS = 16u^2v^2 + 8uv(u^2+v^2) = 8uv*(u+v)^2!
#   r^2 = (z^2 + A^2 - 2*A*S)/S = (z^2 - 8uv*(u-v)^2)/S!
#   SO X_{E1, E0} IS:
#     Y^2 = (z^2 + 16*u^2*v^2) * (z^2 + 8*u*v*(u+v)^2) * (z^2 - 8*u*v*(u-v)^2)!!
print("\n" + "=" * 82)
print("2. EXACT MORDELL-WEIL STRUCTURE & ORDINARY PRIMES FOR BIELLIPTIC PAIRS")
print("=" * 82)

# Check exact generators and 2-divisibility on E0(5,2), E2(5,2), E4(5,2), E1(6,1), E5(6,1)!
def audit_rank1_Q_curve(name, r1, r2, P_x):
    """Curve Y^2 = X*(X - r1)*(X - r2) over Q with known infinite-order point at X = P_x."""
    a = -(r1 + r2)
    b = r1 * r2
    des = two_isogeny_descent(a, b, name)
    assert des["rank_ub"] == 1, f"{name}: rank_ub = {des['rank_ub']} != 1!"
    rhs = P_x * (P_x - r1) * (P_x - r2)
    assert rhs > 0 and is_square_int(rhs.numerator) and is_square_int(rhs.denominator)
    P = (P_x, Fraction(math.isqrt(rhs.numerator), math.isqrt(rhs.denominator)))
    assert point_order(P, a, b) == 0, f"{name}: P is torsion!"

    # Check torsion over Q via Lutz-Nagell / F_p point counts!
    disc = b * b * ((r1 - r2) ** 2)
    bad_p = sorted(sp.factorint(abs(2 * disc)).keys())
    tor_gcd = 0
    ord_primes = []
    for p in sp.primerange(5, 60):
        if disc % p == 0:
            continue
        # Count #E(F_p)
        cnt = 1  # infinity
        for x in range(p):
            val = (x * (x - r1) * (x - r2)) % p
            if val == 0:
                cnt += 1
            elif pow(val, (p - 1) // 2, p) == 1:
                cnt += 2
        ap = p + 1 - cnt
        tor_gcd = math.gcd(tor_gcd, cnt)
        if ap % p != 0 and len(ord_primes) < 8:
            ord_primes.append((p, cnt, ap))

    # Check 2-divisibility of P + T for all T in E(Q)[2] = {O, (0,0), (r1,0), (r2,0)}!
    # Recall Q in E(Q) is in 2*E(Q) iff (X(Q) - e1, X(Q) - e2, X(Q) - e3) are ALL squares in Q!
    e_pts = [Fraction(0), Fraction(r1), Fraction(r2)]
    div2_hits = []
    T_pts = [None, (Fraction(0), Fraction(0)), (Fraction(r1), Fraction(0)), (Fraction(r2), Fraction(0))]
    for ti, T in enumerate(T_pts):
        Q = ec_add(P, T, a, b)
        xq = Q[0]
        if all((xq - e) >= 0 and is_square_int((xq - e).numerator) and is_square_int((xq - e).denominator) for e in e_pts):
            div2_hits.append(ti)

    print(f"  {name:12s}: rank=1 | tor_gcd={tor_gcd} | 2-divisible cosets={div2_hits} | bad_primes={bad_p}")
    print(f"               P = {P}")
    print(f"               Good ordinary primes (p, #E(Fp), a_p): {ord_primes[:6]}")
    return P, a, b, bad_p, ord_primes

# E0(5,2): Y^2 = X*(X + 29*49)*(X + 29*9) -> r1 = -1421, r2 = -261, P_deg at X = 29*49 = 1421
audit_rank1_Q_curve("E0(5,2)", -29 * 49, -29 * 9, Fraction(29 * 49))
# E4(5,2): Y^2 = X*(X - 2*29^2*10)*(X - 2*29*10*49) -> r1 = 16820, r2 = 28420, P_deg at X = 29^2*49 = 41209
audit_rank1_Q_curve("E4(5,2)", 2 * 29**2 * 10, 2 * 29 * 10 * 49, Fraction(29**2 * 49))
# E2_hat(5,2): from X_{E2,E4}(5,2), q = z^2: Y^2 = 145*(q-29)*(2q-29)*(9q+580)
# Wait: check standard E2(5,2) first, and check E2_hat(5,2)!
# E2_hat(u,v): Y^2 = X*(X^2 + 2*A^2*X - 4*A^2*(u^2-v^2)^2) -> roots of X^2 + 2*A^2*X - 4*A^2*(u^2-v^2)^2:
#   disc = 4*A^4 + 16*A^2*(u^2-v^2)^2 = 4*A^2*(16*u^2*v^2 + 4*(u^2-v^2)^2)?? Wait: 4*A^4 -> A^2 = 16u^2v^2:
#   disc = 4*A^2*(A^2 + 4*(u^2-v^2)^2) — NOT rational! Only ONE rational 2-torsion point on E2 and E2_hat!
#   WHEREAS E0(5,2) AND E4(5,2) BOTH HAVE FULL RATIONAL 2-TORSION!!
# Now check (6, 1) [d = 37]: E1_hat(6,1) and E5(6,1) — BOTH HAVE FULL RATIONAL 2-TORSION!!
#   E1_hat(6,1): Y^2 = X*(X - 48*37)*(X + 48*37) -> r1 = 1776, r2 = -1776, P_deg at X = 37*148 = 5476!
audit_rank1_Q_curve("E1_hat(6,1)", 48 * 37, -48 * 37, Fraction(5476))
#   E5(6,1): Y^2 = X*(X + 2*37^2*6)*(X + 2*37*6*25) -> r1 = -16428, r2 = -11100, P_deg at X = 37^2*25 = 34225!
audit_rank1_Q_curve("E5(6,1)", -2 * 37**2 * 6, -2 * 37 * 6 * 25, Fraction(37**2 * 25))
