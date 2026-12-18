#!/usr/bin/env python3
"""Dump exact verified integer constants for Lean 4 Module 27 theorems."""
import json, math
from fractions import Fraction
import sys
sys.path.insert(0, "analysis")
from deep_descent_d5_10_13 import gmul, gadd, gsub
from verify_Qi_descent_and_chabauty import q_sqrt_gauss, qadd, qmul

with open("results/chabauty_d17_26_34_certs.json") as f:
    certs = json.load(f)

print("=== 7 CHABAUTY CERTIFICATES FOR MODULE 27 ===")
for c in certs:
    # Make common denominator shiftDen for (shift_re, shift_im):
    sr = Fraction(c["shift_re"][0], c["shift_re"][1])
    si = Fraction(c["shift_im"][0], c["shift_im"][1])
    den = math.lcm(sr.denominator, si.denominator)
    sh_num = (int(sr * den), int(si * den))
    print(f"{c['name']:16s}: r1={tuple(c['r1'])}, r2={tuple(c['r2'])}, scale={tuple(c['scale'])}, "
          f"shNum={sh_num}, shDen={den}, P=({tuple(c['Px'])}, {tuple(c['Py'])})")
    print(f"                  primes={[(p['p'], p['m'], p['open_total']) for p in c['primes']]}")
    print(f"                  sat={c['saturation']}")

print("\n=== 3 EXPLICIT RANK>=2 Q(i) WITNESSES FOR d=29, d=37 (HOMOGENIZED: d^3*Y = sqrt(d^6 * RHS)) ===")
witnesses = [
    ("(5,2) E_A^(21)",  (2205, 2100),  (-3045, 0), (21315, 7308),   1),
    ("(5,2) E_D^(29)",  (500, 525),    (290, 0),   (-1760, 675),   13), # X = (-1760+675i)/13^2
    ("(6,1) E_D^(37i)", (-630, 216),   (0, 111),   (219780, -422688), 29), # X = (...)/29^2
]
for label, r1, r2, Xnum, d in witnesses:
    # Wait: if X = Xnum / d^2, then d^6 * X*(X+r1)*(X+r2) = Xnum * (Xnum + d^2*r1) * (Xnum + d^2*r2) = Ynum^2!
    d2 = d * d
    t1 = gadd(Xnum, (d2 * r1[0], d2 * r1[1]))
    t2 = gadd(Xnum, (d2 * r2[0], d2 * r2[1]))
    rhs = gmul(Xnum, gmul(t1, t2))
    Ynum = q_sqrt_gauss((Fraction(rhs[0]), Fraction(rhs[1])))
    assert Ynum is not None and Ynum[0].denominator == 1 and Ynum[1].denominator == 1
    Yi = (int(Ynum[0]), int(Ynum[1]))
    assert gmul(Yi, Yi) == rhs
    print(f"  {label:16s}: r1={r1}, r2={r2}, d={d}, Xnum={Xnum}, Ynum={Yi}")

print("\n=== 6 EXPLICIT EXTRA Q-POINTS ON E1, E2 (HOMOGENIZED X = Xn/d^2) ===")
q_pts = [
    ("E1(4,1)", 0, (4*17*4)**2, 225, 1),
    ("E1(5,1)", 0, (4*26*5)**2, 576, 1),
    ("E2(5,1)", -16*25, (4*26*5)**2, 169, 1),
    ("E1(5,2)", 0, (4*29*10)**2, 289, 6),  # X = 289/36
    ("E1(6,1)", 0, (4*37*6)**2, 1225, 1),
    ("E2(6,1)", -16*36, (4*37*6)**2, 289, 3),  # X = 289/9
]
for label, a, b, xn, d in q_pts:
    d2 = d * d
    rhs = xn * (xn * xn + a * d2 * xn + b * d2 * d2)
    yn = math.isqrt(rhs)
    assert yn * yn == rhs
    print(f"  {label:10s}: a={a}, b={b}, d={d}, Xn={xn}, Yn={yn}")
