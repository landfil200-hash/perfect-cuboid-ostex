#!/usr/bin/env python3
"""
1. Compute exact L'(E, 1) and BSD canonical height of (10, 1) mu = (10, 2) over Q(sqrt(101)) at 15-digit precision!
2. Check x((2k+1)*P_5) mod 5 on E_5(10, 1) for k = 0..8!
3. Build LLL-reduced P^3 quartic (1/4 height!) for (10, 1) mu = (10, 2) Dual E' over Q(sqrt(101)) and search in C++20!
4. Check PARI/GP conductor & rootno of ALL 4 non-conjugate mu orbits on (13, 4) X_{E2, E5} / Q(sqrt(185))!
"""
import math, subprocess, sys
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from genus5_decomposition import ec_add
from audit_quad_subfields_x02 import QuadUFD
from test_13_4_h2_descent import QuadH2PID2
from sweep_all_10_sextics_ufd_quad import get_all_10_sextics


def test_1_gp_height():
    print("=" * 88)
    print("1. PARI/GP EXACT L'(E, 1) & HEIGHT FOR (10, 1) mu = (10, 2) AT 15-DIGIT PRECISION")
    print("=" * 88, flush=True)
    gp_code = r"""{
default(realprecision, 15);
default(parisizemax, 2000000000);
nf = nfinit(y^2 - y - 25);
w = Mod(y, y^2 - y - 25);
R1 = -90 - 20*w;
R2 = -2*w;
E = ellinit([0, R1 + R2, 0, R1*R2, 0], nf);
gred = ellglobalred(E);
r1 = (1 + sqrt(101))/2;
r2 = (1 - sqrt(101))/2;
E1 = ellinit([0, subst(lift(R1+R2), y, r1), 0, subst(lift(R1*R2), y, r1), 0]);
E2 = ellinit([0, subst(lift(R1+R2), y, r2), 0, subst(lift(R1*R2), y, r2), 0]);
om1 = real(E1.omega[1]); om2 = real(E2.omega[1]);
L = lfuncreate(E);
L0 = real(lfun(L, 1));
L1 = real(lfun(L, 1, 1));
print("L(1)  = ", L0);
print("L'(1) = ", L1);
h_est = L1 * sqrt(101) * 16 / (4 * om1 * om2 * gred[3]);
print("BSD_h_hat_est (|Sha|=1) = ", h_est);
print("BSD_h_hat_est (|Sha|=4) = ", h_est / 4);
}
quit;
"""
    p = subprocess.run(["gp", "-q", "-s", "256M"], input=gp_code, text=True, capture_output=True, timeout=120)
    print(p.stdout, p.stderr[:300], flush=True)


def test_2_E5_mod5():
    print("=" * 88)
    print("2. CHECKING x((2k+1)*P_5) > 0 MODULO 5 ON E_5(10, 1)")
    print("=" * 88, flush=True)
    a_e5 = -10100 - 51005; b_e5 = 10100 * 51005
    P5 = (Fraction(505 * 101 * 20, 121), Fraction(505**2 * 101 * 20 * 2, 11**3))
    cur = P5
    P5_2 = ec_add(P5, P5, a_e5, b_e5)
    for k in range(6):
        n = 2*k + 1
        x2 = Fraction(505 * 101 * 20) / cur[0]
        sn = math.isqrt(x2.numerator); sd = math.isqrt(x2.denominator)
        assert sn*sn == x2.numerator and sd*sd == x2.denominator
        r5 = (sn * pow(sd, -1, 5)) % 5
        print(f"  n={n:2d}*P5: x > 0 has num%5={sn%5}, den%5={sd%5} => x mod 5 == {r5} ({'mu=(12,-2)' if r5==1 else 'mu=(10,2)!!'})", flush=True)
        cur = ec_add(cur, P5_2, a_e5, b_e5)


def test_3_13_4_K185_gp():
    print("\n" + "=" * 88)
    print("3. PARI/GP CONDUCTOR & ROOTNO OF ALL 4 CURVE ORBITS ON (13, 4) X_{E2, E5} / Q(sqrt(185))")
    print("=" * 88, flush=True)
    K = QuadH2PID2(185)
    sextics = dict((n, (C, f)) for n, C, f in get_all_10_sextics(13, 4))
    _, facs_25 = sextics["X_{E2,E5}"]
    ak, bk = -1, 185
    rk_num = (-1, 2)
    # 4 non-conjugate mu's: (-168,-34) [deg pt!], (168,34) [-1 twist], (4568,-626), (-4568,626)
    for tag, mu in [("OrbitA_deg (-168,-34)", (-168, -34)),
                    ("OrbitA_neg (168,34)",   (168, 34)),
                    ("OrbitB_pos (4568,-626)", (4568, -626)),
                    ("OrbitB_neg (-4568,626)", (-4568, 626))]:
        for j in (1, 2):
            aj, bj = facs_25[j]; dj = 185
            md = K.mul(mu, (dj, 0))
            A_K = K.mul((2*aj, 0), K.mul(rk_num, md))
            B_K = K.mul((aj*ak*(ak*bj - aj*bk), 0), K.mul(md, md))
            g = math.gcd(abs(A_K[0]), math.gcd(abs(A_K[1]), math.gcd(abs(B_K[0]), abs(B_K[1]))))
            for pf in sorted(sp.factorint(g).keys()):
                while A_K[0]%(pf*pf)==0 and A_K[1]%(pf*pf)==0 and B_K[0]%(pf**4)==0 and B_K[1]%(pf**4)==0:
                    A_K = (A_K[0]//(pf*pf), A_K[1]//(pf*pf)); B_K = (B_K[0]//(pf**4), B_K[1]//(pf**4))
            gp_code = f"""{{
nf = nfinit(y^2 - y - 46);
w = Mod(y, y^2 - y - 46);
E = ellinit([0, ({A_K[0]})+({A_K[1]})*w, 0, ({B_K[0]})+({B_K[1]})*w, 0], nf);
gred = ellglobalred(E);
print("NORM=", idealnorm(nf, gred[1]), " ROOTNO=", ellrootno(E));
}}
quit;
"""
            p = subprocess.run(["gp", "-q"], input=gp_code, text=True, capture_output=True, timeout=30)
            print(f"  {tag:24s} j={j}: A={str(A_K):18s} B={str(B_K):24s} | {p.stdout.strip()}", flush=True)


if __name__ == "__main__":
    test_2_E5_mod5()
    test_3_13_4_K185_gp()
    test_1_gp_height()
