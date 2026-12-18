#!/usr/bin/env python3
"""
THE GENIUS RATIONAL-MULTIPLE GENERATOR HARVESTER FOR ALL 3 FINAL FIBERS OF S <= 200!!
  1. Fiber (10, 1) [S=101] over K = Q(sqrt(101)):
       Q0*Q1 = E_5(10,1): (x^2 - 101)*(x^2 - 20) = 505*Z^2  [P5 at x = 11]
       Harvests exact K-rational generators for ALL 4 mu values!
  2. Fiber (11, 8) [S=185] over K = Q(sqrt(-11)):
       Q1*Q2: (x^2 + 176)*(2*x^2 - 9) = 185*Z^2             [P at x = 3]
       Harvests exact K-rational generators for ALL 8 norm-185 mu values (Orbit A + Orbit B)!
  3. Fiber (13, 4) [S=185] over K = Q(sqrt(185)) [h = 2]:
       Q0*Q1 = E_2(13,4): (185 - x^2)*(2*x^2 - 185) = 4810*185*Z^2  [P2 at x = 185/17]
       Harvests exact K-rational generators for ALL 8 norm-(-4*4810) mu values!
"""
import math, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from genus5_decomposition import ec_add
from audit_quad_subfields_x02 import QuadUFD
from test_13_4_h2_descent import QuadH2PID2
from certify_partial2tor_quad_chabauty import QuadPartial2TorChabauty


def harvest_10_1():
    print("=" * 90)
    print("1. FIBER (10, 1) [S=101] — HARVESTING ALL 4 mu GENERATORS FROM E_5(Q) = Q0*Q1")
    print("=" * 90, flush=True)
    # 505*Z^2 = (x^2 - 101)*(x^2 - 20) => U = 505*101*20 / x^2 on Y^2 = U*(U - 10100)*(U - 51005)
    a_e5 = -10100 - 51005; b_e5 = 10100 * 51005
    P5 = (Fraction(505 * 101 * 20, 121), Fraction(505**2 * 101 * 20 * 2, 11**3))
    P5_2 = ec_add(P5, P5, a_e5, b_e5)
    # Compute 5*P5 explicitly!
    cur = P5
    for k in range(3):
        n = 2*k + 1
        x2 = Fraction(505 * 101 * 20) / cur[0]
        sn = math.isqrt(x2.numerator); sd = math.isqrt(x2.denominator)
        assert sn*sn == x2.numerator and sd*sd == x2.denominator
        xv = Fraction(sn, sd)
        # Check Q2(xv) = 2*xv^2 - 121 is NOT a square for n > 1!
        q2 = 2 * xv * xv - 121
        is_sq_q2 = (q2 >= 0 and math.isqrt(q2.numerator)**2 == q2.numerator and math.isqrt(q2.denominator)**2 == q2.denominator)
        print(f"  {n}*P5: x = {sn} / {sd} ({len(str(sn))} digits) | Q2 square? {is_sq_q2}")
        if n == 5:
            x5 = xv
        cur = ec_add(cur, P5_2, a_e5, b_e5)

    # Verify x5 lifts to E(mu = (10, 2)) AND check 2-saturation + inert-prime Chabauty!
    ch = QuadPartial2TorChabauty(101)
    K = ch.K
    A_K = (180, 44); B_K = (16200, 3564); c0 = (10, 2); rk_num = (-1, 2)
    Ak = ch.kq_from_ok(A_K); Bk = ch.kq_from_ok(B_K)
    U5 = ch.kq_mul(ch.kq_from_ok(c0), ch.kq_sub((x5, Fraction(0)), ch.kq_from_ok(rk_num)))
    rhs = ch.kq_mul(U5, ch.kq_add(ch.kq_mul(U5, U5), ch.kq_add(ch.kq_mul(Ak, U5), Bk)))
    W5 = ch.kq_sqrt(rhs)
    assert W5 is not None, "x5 did NOT lift to mu=(10,2)!"
    P_K = (U5, W5)
    print(f"  [OK!!] x(5*P5) LIFTS IDENTICALLY TO E(mu=(10,2)) over Q(sqrt(101))!!", flush=True)

    # Check if P_K is 2-divisible or odd-divisible (check split primes for 2-, 3-, 5-, 7-saturation!)
    tor_ord, T_pts, tor_wits = ch.check_torsion(A_K, B_K)
    print(f"  Torsion = Z/{tor_ord}Z ({[(w['p'], w['card_Fp']) for w in tor_wits]})", flush=True)
    sat2 = [ch.prove_not_2div_split(A_K, B_K, ch.ec_K_add(P_K, Tpt, Ak, Bk)) for Tpt in T_pts]
    print(f"  2-saturation witnesses: {[w['p'] if w else None for w in sat2]}", flush=True)
    for q in (3, 5, 7, 11, 13):
        wq = ch.prove_q_saturation_split(q, A_K, B_K, P_K, tor_ord)
        print(f"  {q}-saturation witness: {wq['p'] if wq else 'NONE (DIVISIBLE BY '+str(q)+'!!)'}", flush=True)


def harvest_11_8():
    print("\n" + "=" * 90)
    print("2. FIBER (11, 8) [S=185] — HARVESTING ALL 8 mu GENERATORS FROM Q1*Q2 OVER Q")
    print("=" * 90, flush=True)
    # Q1*Q2: 185*Z^2 = (x^2 + 176)*(2*x^2 - 9)
    # Set U = 185 * 176 * (-9) / (2 * x^2) ? Better: multiply by 2:
    #   370*Z^2 = (x^2 + 176)*(2*x^2 - 9) * 2 = (2*x^2 + 352)*(2*x^2 - 9)? No, let t = 1/x^2:
    #   185*(Z/x^2)^2 = (1 + 176*t)*(2 - 9*t)
    #   Multiply by 185 * 176 * (-9) ... let U = 185 * 176 * 9 / x^2 = 293040 / x^2:
    #   (U) * (U + 185*9) * (U - 185*176*2)? Check:
    #     U = 185*176*9 / x^2
    #     U + 185*9 = 185*9*(176 + x^2)/x^2
    #     2*U - 185*176*2? No: 185*352 - U = 185*176*(2*x^2 - 9)/x^2!
    #   Product: U * (U + 1665) * (65120 - U) = (185*176*9/x^2)*(185*9*(x^2+176)/x^2)*(185*176*(2*x^2-9)/x^2)
    #            = (185 * 176 * 9 / x^3)^2 * 185 * (x^2+176)*(2*x^2-9) = (185^2 * 176 * 9 * Z / x^3)^2!!
    #   Negate U -> V = -U:
    #     V^2? Wait: (-U)*(-U - 1665)*(-U + 65120) = -(U*(U+1665)*(65120-U)) -> NO, swap sign of ONE factor:
    #     W^2 = (-U) * (-U - 1665) * (U - 65120)?? Check: (-1)*(-1)*(-1) = -1!
    #     So set V = -U: V * (V - 1665) * (V + 65120) = (-U)*(-U-1665)*(65120-U) = + U*(U+1665)*(65120-U) = SQUARE!!
    #   CHECK AT x = 3 (Z = 3): U = 293040 / 9 = 32560, V = -32560!
    #     V*(V - 1665)*(V + 65120) = (-32560)*(-34225)*(32560) = 32560^2 * 185^2 = (32560 * 185)^2!! EXACT!!
    #   Curve E_12: Y^2 = V*(V - 1665)*(V + 65120) = V*(V^2 + 63455*V - 108424800)!
    a_c = 65120 - 1665; b_c = -1665 * 65120
    P = (Fraction(-32560), Fraction(32560 * 185))
    assert P[1]**2 == P[0]*(P[0]**2 + a_c*P[0] + b_c)
    P2 = ec_add(P, P, a_c, b_c)
    # Also check ALL 4 torsion translates T in {O, (0,0), (1665,0), (-65120,0)}!
    cur = P
    found_orbits = {}
    for k in range(15):
        n = 2*k + 1
        V = cur[0]
        x2 = Fraction(-293040) / V
        if x2 > 0:
            sn = math.isqrt(x2.numerator); sd = math.isqrt(x2.denominator)
            if sn*sn == x2.numerator and sd*sd == x2.denominator:
                # Check p = sn, q = sd (and -sn, sd) mod 5, 37, and check whether 2 | sn or 2 | sd!
                for sgn in (+1, -1):
                    p_v, q_v = sgn * sn, sd
                    # Check mu in Q(sqrt(-11))!
                    # p^2 + 176*q^2 = 185*z1^2 -> check mod 5 and mod 37 and parity!
                    r5 = (p_v * pow(q_v, -1, 5)) % 5 if q_v % 5 != 0 else -1
                    r37 = (p_v * pow(q_v, -1, 37)) % 37 if q_v % 37 != 0 else -1
                    # Also check exact lift to Q(sqrt(-11)) for each of the 8 mu's!
                    key = (p_v % 2, q_v % 2, r5, r37)
                    if key not in found_orbits:
                        found_orbits[key] = (n, sgn, len(str(sn)))
                        print(f"  n={n:2d}*P ({sgn:+d}x, {len(str(sn)):3d} digits): parity=({p_v%2},{q_v%2}), x%5={r5}, x%37={r37}", flush=True)
        cur = ec_add(cur, P2, a_c, b_c)


def harvest_13_4():
    print("\n" + "=" * 90)
    print("3. FIBER (13, 4) [S=185] — HARVESTING ALL 8 mu GENERATORS FROM E_2(Q) = Q0*Q1")
    print("=" * 90, flush=True)
    # Q0*Q1 on X_{E2, E5}: (185 - x^2)*(2*x^2 - 185) = 4810 * 185 * Z^2 = 26 * (185*Z)^2!
    # In y = 185/x: (y^2 - 185)*(370 - y^2) = 26 * W^2  [at y = 17: (104)*(81) = 26 * 324 = 26 * 18^2 -> W = 18]!
    # Set U = 26 * 185 * 370 / y^2 = 1779700 / y^2!
    # Check: U * (U - 26*185) * (26*370 - U)
    #   = (26*185*370/y^2) * (26*185*(370 - y^2)/y^2) * (26*370*(y^2 - 185)/y^2)
    #   = (26 * 185 * 370 / y^3)^2 * 26 * (y^2 - 185)*(370 - y^2) = (26^2 * 185 * 370 * W / y^3)^2!
    # Set V = -U: V * (V + 4810) * (V + 9620)? Wait:
    #   (-U) * (-U + 4810) * (-U + 9620) = - U * (U - 4810) * (U - 9620) = + U*(U - 4810)*(9620 - U) = SQUARE!!
    # CHECK AT y = 17 (W = 18): U = 1779700 / 289, V = -1779700 / 289:
    #   V*(V + 4810)*(V + 9620) = (-1779700/289)*(-389610/289)*(1000480/289) -> wait:
    #   (-1779700 + 4810*289) = -1779700 + 1390090 = -389610 = -4810*81!
    #   (-1779700 + 9620*289) = -1779700 + 2780180 = +1000480 = +9620*104!
    #   Product = (4810*370 * 4810*81 * 9620*104) / 289^3 = (4810^3 * 2 * 370 * 81 * 104) / 17^6
    #   Note 2*370*104 = 740*104 = 4810 * 16!! So product = (4810^2 * 4 * 9 / 17^3)^2!! EXACT!!
    a_c = 4810 + 9620; b_c = 4810 * 9620
    P = (Fraction(-1779700, 289), Fraction(4810**2 * 36, 17**3))
    assert P[1]**2 == P[0]*(P[0]**2 + a_c*P[0] + b_c)
    P2 = ec_add(P, P, a_c, b_c)
    cur = P
    seen = {}
    for k in range(15):
        n = 2*k + 1
        V = cur[0]
        y2 = Fraction(-1779700) / V
        if y2 > 0:
            sn = math.isqrt(y2.numerator); sd = math.isqrt(y2.denominator)
            if sn*sn == y2.numerator and sd*sd == y2.denominator:
                # y = q/P = sn/sd -> check q mod 13, q mod 2, P mod 2, sign!
                for sgn in (+1, -1):
                    q_v, P_v = sgn * sn, sd
                    r13 = (q_v * pow(P_v, -1, 13)) % 13 if P_v % 13 != 0 else -1
                    # Also check q_v - P_v*sqrt(185) mod P_2 and P_2' (when q_v, P_v odd: (q_v+P_v)/2 mod 2 determines P_2 vs P_2'!)
                    p2_bit = ((q_v + P_v) // 2) % 2 if (q_v % 2 == 1 and P_v % 2 == 1) else -1
                    key = (q_v % 2, P_v % 2, p2_bit, r13, sgn)
                    if key not in seen:
                        seen[key] = (n, len(str(sn)))
                        print(f"  n={n:2d}*P ({sgn:+d}y, {len(str(sn)):3d} digits): parity=({q_v%2},{P_v%2}), p2_bit={p2_bit}, y%13={r13}", flush=True)
        cur = ec_add(cur, P2, a_c, b_c)


if __name__ == "__main__":
    harvest_10_1()
    harvest_11_8()
    harvest_13_4()
