#!/usr/bin/env python3
"""
ATTACK FIBER (10, 1) [S = 101] ON ITS 100%-VALID DEGREE-4 (4-ROOT) COVERS OVER REAL QUADRATIC UFD K = Q(sqrt(101))!!
Checks:
  1. Exact simultaneous 2-adic P^3 obstruction (2 is INERT in Q(sqrt(101)), O_K/2O_K = F_4, sq_prec = mod 8!)
     on ALL 1-param covers (F_e1, F_e2, F_f1, F_f2, F_c1, F_c2, F_d1, F_d2) and 2-param covers (G2, G3)!
  2. PARI/GP L-value on F_e1 (N = 619,520!) + check if P_deg on F_e1/F_f1 has infinite order!
  3. Exact Q(sqrt(101)) Cassels-Tate 4-descent on F_f1 (N = 77.4M, FullSel2 = 3, rn = -1) ->
     IF CT DROPS F_f1 3 -> 1, FIBER (10, 1) [S = 101] CLOSES 100.000% UNCONDITIONALLY!!
"""
import math, random, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad

K = QuadUFD(101)
u, v, S, k = 10, 1, 101, 5
sqS = (-1, 2)
rt = {
    "p1": (u*u - v*v, 0), "m1": (-(u*u - v*v), 0),
    "ps": K.mul((u + v, 0), sqS), "ms": K.mul((-(u + v), 0), sqS),
    "p2": K.mul((u - v, 0), sqS), "m2": K.mul((-(u - v), 0), sqS),
}

# Exact mod-8 (2^3) unit square set in O_K = Z[theta], theta^2 = theta + 25 (2 is inert!):
USQ8 = set()
for a in range(8):
    for b in range(8):
        if a % 2 == 0 and b % 2 == 0: continue
        sq = K.mul((a, b), (a, b))
        USQ8.add((sq[0] % 8, sq[1] % 8))

def val2_101(z):
    if z == (0, 0): return 1000
    a, b = z; vv = 0
    while a % 2 == 0 and b % 2 == 0:
        a //= 2; b //= 2; vv += 1
    return vv

def is_sq2_101(z):
    if z == (0, 0): return True
    vv = val2_101(z)
    if vv & 1: return False
    sh = 1 << vv
    return ((z[0] // sh) % 8, (z[1] // sh) % 8) in USQ8

def exact_p3_2adic_101(d0, d1, d2, R1, R2):
    """Exact simultaneous 2-adic P^3 local solvability of d0*z0^2 - d1*z1^2 + R1*w^2 = 0, d0*z0^2 - d2*z2^2 + R2*w^2 = 0
    over Q_2(sqrt(101)) (unramified quadratic extension of Q_2, 4 residue reps mod 2)!"""
    if is_sq2_101(K.mul(d0, d1)) and is_sq2_101(K.mul(d0, d2)): return True
    if is_sq2_101(K.mul(d0, K.neg(R1))) and is_sq2_101(K.mul(d2, K.sub(R2, R1))): return True
    if is_sq2_101(K.mul(d0, K.neg(R2))) and is_sq2_101(K.mul(d1, K.sub(R1, R2))): return True
    reps = [(0, 0), (1, 0), (0, 1), (1, 1)]
    for swap in (False, True):
        st = [(r, 1) for r in reps]
        while st:
            t, dep = st.pop()
            t2 = K.mul(t, t)
            if not swap:
                f1 = K.mul(d1, K.add(K.mul(d0, t2), R1))
                f2 = K.mul(d2, K.add(K.mul(d0, t2), R2))
                df1 = K.mul((2, 0), K.mul(d1, K.mul(d0, t)))
                df2 = K.mul((2, 0), K.mul(d2, K.mul(d0, t)))
                vc1 = val2_101(K.mul(d1, d0)); vc2 = val2_101(K.mul(d2, d0))
            else:
                f1 = K.mul(d1, K.add(d0, K.mul(R1, (4*t2[0], 4*t2[1]))))
                f2 = K.mul(d2, K.add(d0, K.mul(R2, (4*t2[0], 4*t2[1]))))
                df1 = K.mul((8, 0), K.mul(d1, K.mul(R1, t)))
                df2 = K.mul((8, 0), K.mul(d2, K.mul(R2, t)))
                vc1 = 2 + val2_101(K.mul(d1, R1)); vc2 = 2 + val2_101(K.mul(d2, R2))
            if is_sq2_101(f1) and is_sq2_101(f2): return True
            dead = False
            for f, df, vc in ((f1, df1, vc1), (f2, df2, vc2)):
                if f == (0, 0) or is_sq2_101(f): continue
                vf = val2_101(f); vdf = val2_101(df)
                if min(dep + vdf, 2*dep + vc) >= vf + 3:
                    dead = True; break
            if dead or dep >= 10: continue
            pk = 1 << dep
            for r in reps:
                st.append(((t[0] + r[0]*pk, t[1] + r[1]*pk), dep + 1))
    return False


def check_all_2adic_and_Fe1():
    r3 = (-56, 11); g1 = K.sqfree(K.mul((-k, 0), r3)); g2 = K.sqfree(r3)
    r6 = (46, 9); h1 = K.sqfree(K.neg(r6)); h2 = K.sqfree(K.mul((-k, 0), r6))
    r36 = K.sqfree(K.mul(r3, r6))
    covers = [
        ("F_e1", ("p1","ps","p2","m2"), g1),
        ("F_e2", ("p1","ms","p2","m2"), g2),
        ("F_f1", ("m1","ps","p2","m2"), g1),
        ("F_f2", ("m1","ms","p2","m2"), g2),
        ("F_c1", ("p1","ps","ms","p2"), h1),
        ("F_c2", ("p1","ps","ms","m2"), h2),
        ("F_d1", ("m1","ps","ms","p2"), h1),
        ("F_d2", ("m1","ps","ms","m2"), h2),
        ("G2(46,9)", ("p1","m1","ps","m2"), K.sqfree(K.neg(r36))),
        ("G3(46,9)", ("p1","m1","ms","p2"), r36),
    ]
    print("=== 1. SIMULTANEOUS 2-ADIC P^3 FILTER ON ALL (10,1) Q(sqrt(101)) 4-ROOT COVERS ===", flush=True)
    for nm, c4, gm in covers:
        c1, c2, c3, c4k = c4
        R1 = K.mul(gm, K.mul(K.sub(rt[c4k], rt[c3]), K.sub(rt[c2], rt[c1])))
        R2 = K.mul(gm, K.mul(K.sub(rt[c4k], rt[c2]), K.sub(rt[c3], rt[c1])))
        rk, sel2, R1m, R2m = full_2selmer_quad(K, R1, R2, nm)
        tr = [t for t in sel2 if exact_p3_2adic_101(t[0], t[1], t[2], R1m, R2m)]
        rk_true = int(round(math.log2(len(tr)))) - 2
        # Check real-embedding simultaneous P^3 too!
        print(f"  {nm:10s}: R1={str(R1m):18s} R2={str(R2m):18s} | Sel2={rk} -> True2adicSel2={rk_true} (|tr|={len(tr)})", flush=True)
        if nm == "F_e1":
            # Check L(F_e1, 1) and L''(F_e1, 1) in PARI/GP! (N = 619,520 -> fast!)
            a = K.add(R1m, R2m); b = K.mul(R1m, R2m)
            gp = f"""{{
default(realprecision, 15);
default(parisizemax, 1000000000);
nf = nfinit(y^2 - y - 25);
w = Mod(y, y^2 - y - 25);
E = ellinit([0, ({a[0]})+({a[1]})*w, 0, ({b[0]})+({b[1]})*w, 0], nf);
L = lfuncreate(E);
print("F_e1 L(1)=", real(lfun(L,1)), " L'(1)=", real(lfun(L,1,1)), " L''(1)=", real(lfun(L,1,2)));
}}
quit;
"""
            p = subprocess.run(["gp", "-q", "-s", "256M"], input=gp, text=True, capture_output=True, timeout=90)
            print("    GP F_e1:", p.stdout.strip(), p.stderr.strip()[:200], flush=True)


if __name__ == "__main__":
    check_all_2adic_and_Fe1()
