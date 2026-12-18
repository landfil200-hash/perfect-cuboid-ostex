#!/usr/bin/env python3
"""
TEST ALL 15 100%-VALID DEGREE-4 (4-ROOT) COVERS OF X_{E1, E2}(10, 1) OVER REAL QUADRATIC UFD K = Q(sqrt(101))
WITH FULL P^3 2-SELMER + PARI/GP ROOT NUMBER + EXACT 2-ADIC P^3 OBSTRUCTION!!

Recall: c1_complete=True, c2_complete=True on (10, 1) [S=101]:
  L3_set = [(-56, 11), (-45, -11)]  (1 Galois conjugate pair!)
  L6_set = [(46, 9), (55, -9)]      (1 Galois conjugate pair!)
Previously only 3-center 2-isogeny was checked (giving ub = 2 on both!).
Now check FULL P^3 Sel^2(Q(sqrt(101))) + PARI/GP ellrootno on ALL 8 1-param covers AND ALL 4 2-param covers!
If ANY cover drops to Full P^3 Sel^2 = 1 (or Sel^2 = 3 with rootno = -1 -> CT 3->1!), (10, 1) CLOSES 100%!!
"""
import math, subprocess, sys
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad

K = QuadUFD(101)
u, v, S, k = 10, 1, 101, 5
sqS = (-1, 2)  # sqrt(101) in Z[(1+sqrt(101))/2]
rt = {
    "p1": (u*u - v*v, 0),
    "m1": (-(u*u - v*v), 0),
    "ps": K.mul((u + v, 0), sqS),
    "ms": K.mul((-(u + v), 0), sqS),
    "p2": K.mul((u - v, 0), sqS),
    "m2": K.mul((-(u - v), 0), sqS),
}

def gp_rn_101(R1, R2):
    a = K.add(R1, R2); b = K.mul(R1, R2)
    gp = f"""{{
nf = nfinit(y^2 - y - 25);
w = Mod(y, y^2 - y - 25);
E = ellinit([0, ({a[0]})+({a[1]})*w, 0, ({b[0]})+({b[1]})*w, 0], nf);
gred = ellglobalred(E);
print("N=", idealnorm(nf, gred[1]), " rn=", ellrootno(E));
}}
quit;
"""
    p = subprocess.run(["gp", "-q"], input=gp, text=True, capture_output=True, timeout=30)
    return p.stdout.strip()

def check_cover(name, c4, gamma):
    c1, c2, c3, c4k = c4
    R1 = K.mul(gamma, K.mul(K.sub(rt[c4k], rt[c3]), K.sub(rt[c2], rt[c1])))
    R2 = K.mul(gamma, K.mul(K.sub(rt[c4k], rt[c2]), K.sub(rt[c3], rt[c1])))
    rk, sel2, R1m, R2m = full_2selmer_quad(K, R1, R2, name)
    rn_str = gp_rn_101(R1m, R2m)
    tag = " *** JACKPOT <= 1!! ***" if rk <= 1 else ("  <-- CT CANDIDATE (rk=3, rn=-1)!" if (rk == 3 and "rn=-1" in rn_str) else ("  <-- EVEN/ODD PARITY MISMATCH?!" if (rk == 2 and "rn=-1" in rn_str) else ""))
    print(f"  {name:28s} | FullSel2={rk} | {rn_str}{tag}", flush=True)

print("=== 1-PARAM COVERS ON r3 = (-56, 11) [ONLY 1 CONJUGATE PAIR FOR ENTIRE FIBER (10,1)!] ===", flush=True)
r3 = (-56, 11)
g1 = K.sqfree(K.mul((-k, 0), r3))
g2 = K.sqfree(r3)
for nm, c4, gm in [
    ("F_e1 (p1,ps,p2,m2)", ("p1","ps","p2","m2"), g1),
    ("F_e2 (p1,ms,p2,m2)", ("p1","ms","p2","m2"), g2),
    ("F_f1 (m1,ps,p2,m2)", ("m1","ps","p2","m2"), g1),
    ("F_f2 (m1,ms,p2,m2)", ("m1","ms","p2","m2"), g2),
]:
    check_cover(nm, c4, gm)

print("\n=== 1-PARAM COVERS ON r6 = (46, 9) [ONLY 1 CONJUGATE PAIR FOR ENTIRE FIBER (10,1)!] ===", flush=True)
r6 = (46, 9)
h1 = K.sqfree(K.neg(r6))
h2 = K.sqfree(K.mul((-k, 0), r6))
for nm, c4, gm in [
    ("F_c1 (p1,ps,ms,p2)", ("p1","ps","ms","p2"), h1),
    ("F_c2 (p1,ps,ms,m2)", ("p1","ps","ms","m2"), h2),
    ("F_d1 (m1,ps,ms,p2)", ("m1","ps","ms","p2"), h1),
    ("F_d2 (m1,ps,ms,m2)", ("m1","ps","ms","m2"), h2),
]:
    check_cover(nm, c4, gm)

print("\n=== 2-PARAM COVERS (r3, r6) [ONLY 2 NON-CONJUGATE PAIRS FOR ENTIRE FIBER (10,1)!] ===", flush=True)
for r6_cur in [(46, 9), (55, -9)]:
    # (p1, m1, ps, p2): prod ~ e * e * (-e*r3) * (k*e*r6) = -k*r3*r6
    # (p1, m1, ps, m2): prod ~ e * e * (-e*r3) * (e*r6) = -r3*r6
    # (p1, m1, ms, p2): prod ~ e * e * (k*e*r3) * (k*e*r6) = r3*r6
    # (p1, m1, ms, m2): prod ~ e * e * (k*e*r3) * (e*r6) = k*r3*r6
    r36 = K.sqfree(K.mul(r3, r6_cur))
    kr36 = K.sqfree(K.mul((k, 0), r36))
    for nm, c4, gm in [
        (f"G1 r6={r6_cur} (p1,m1,ps,p2)", ("p1","m1","ps","p2"), K.sqfree(K.neg(kr36))),
        (f"G2 r6={r6_cur} (p1,m1,ps,m2)", ("p1","m1","ps","m2"), K.sqfree(K.neg(r36))),
        (f"G3 r6={r6_cur} (p1,m1,ms,p2)", ("p1","m1","ms","p2"), r36),
        (f"G4 r6={r6_cur} (p1,m1,ms,m2)", ("p1","m1","ms","m2"), kr36),
    ]:
        check_cover(nm, c4, gm)
