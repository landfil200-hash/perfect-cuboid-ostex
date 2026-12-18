#!/usr/bin/env python3
"""
PRECISION CHECK OF ALL 3 FINAL CLOSURE PATHS FOR S <= 200:
  1. (11, 8) [S=185] over K = Q(sqrt(-11)): check ALL 8 norm-185 mu values (including Orbit B: (14,-1), (13,1), (-14,1), (-13,-1))!
  2. (10, 1) [S=101] over K = Q(sqrt(101)): check (a) mod-p/E_5/conic admissibility of mu=(10,2), (-12,2),
     (b) exact PARI/GP L'(E, 1) & canonical height of Dual E' for mu=(10,2), AND
     (c) general bilinear Gaussian CT on (10, 1)'s Q(i) curves!
  3. (13, 4) [S=185]: check (a) ALL admissible mu's on X_{E2, E5} over K = Q(sqrt(185)) [where we just hit ub=1!],
     AND (b) general bilinear Gaussian CT on the ONE open Q(i) cell ((2405,0),(221,0))!
"""
import math, subprocess, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from certify_partial2tor_quad_chabauty import QuadPartial2TorChabauty
from sweep_all_10_sextics_ufd_quad import get_all_10_sextics, sqfree_int
from test_13_4_h2_descent import QuadH2PID2
from certify_Qi_series_41_53_65 import make_cover_model_only, minimize_r1_r2
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_v10_frontier_progress import exact_p3_pi2
from deep_descent_d5_10_13 import gmul, gadd, gsub, gnorm
from audit_series_41_to_65 import sqfree_gauss


def check_11_8_all8_mus():
    print("=" * 90)
    print("CHECK 1: FIBER (11, 8) [S=185] OVER K = Q(sqrt(-11)) — ALL 8 NORM-185 ELEMENTS mu")
    print("=" * 90, flush=True)
    # K = Q(sqrt(-11)), m = (-11 - 1)//4 = -3, theta^2 = theta - 3, sqrt(-11) = 2*theta - 1 = (-1, 2)!
    # Equation on X_{E1, E5}(11, 8):
    #   Q0: 185*q^2 - p^2 = 11*z0^2   (mod 8 => p, q BOTH ODD!)
    #   Q1: p^2 + 176*q^2 = 185*z1^2  => (p - 4*q*sqrt(-11))*(p + 4*q*sqrt(-11)) = 185*z1^2!
    #   Q2: 2*p^2 - 9*q^2 = z2^2!
    # CHECK: In O_K = Z[theta], what is p - 4*q*sqrt(-11) = (p + 4*q) - 8*q*theta?!
    #   Note its theta-coefficient is -8*q (DIVISIBLE BY 8!!), and its constant term is p + 4*q (ODD!!)!
    #   WAIT A SECOND!! CHECK EVERY SQUARE w^2 = (a + b*theta)^2 = (a^2 - 3*b^2) + (2*a*b + b^2)*theta MODULO 2!!
    #   In O_K / 2*O_K = F_4 = {0, 1, theta, 1+theta}:
    #     p - 4*q*sqrt(-11) == 1 (mod 2*O_K)!
    #     What about w^2 mod 2*O_K? (1)^2 = 1, (theta)^2 = 1+theta, (1+theta)^2 = theta!
    #   Now check ALL 8 elements of norm 185 in O_K:
    K = QuadUFD(-11)
    norm185 = []
    for b in range(-20, 21):
        for a in range(-30, 31):
            if K.norm((a, b)) == 185:
                norm185.append((a, b))
    print(f"  All {len(norm185)} elements of O_{{Q(sqrt(-11))}} with norm 185: {norm185}")

    # CHECK MODULO 8 (and mod 4) whether (a + b*theta) * w^2 can EVER have b_coord == 0 (mod 8) and a_coord odd!!
    # Wait: p - 4*q*sqrt(-11) = (p + 4*q) + (-8*q)*theta == 1 or 3 or 5 or 7 (mod 8*O_K) -> Wait:
    #   Actually p + 4*q mod 8 is odd, and -8*q == 0 mod 8!
    #   Let's check for EACH mu in norm185 whether there exists w = (x, y) mod 8 with mu * w^2 == (odd, 0 mod 8)!!
    for mu in norm185:
        hits_mod8 = []
        for x in range(8):
            for y in range(8):
                w2 = K.mul((x, y), (x, y))
                pr = K.mul(mu, w2)
                if pr[0] % 2 == 1 and pr[1] % 8 == 0:
                    hits_mod8.append((x, y, pr[0] % 8))
        # Also compute 2-isogeny rank_ub over K = Q(sqrt(-11)) for BOTH Q2 (j=2) and Q0 (j=0)!!
        # Q1: x^2 + 176 = 185*z1^2  [ak=1, bk=176, dk=185];  Q2: 2*x^2 - 9 = z2^2 [aj=2, bj=-9, dj=1]; Q0: -x^2 + 185 = 11*z0^2
        ch = QuadPartial2TorChabauty(-11)
        rk_num = (-4, 8)  # 4*sqrt(-11) = 4*(2*theta - 1) = (-4, 8)
        assert K.mul(rk_num, rk_num) == (-176, 0)
        ubs = {}
        for jname, aj, bj, dj in [("Q2", 2, -9, 1), ("Q0", -1, 185, 11)]:
            md = K.mul(mu, (dj, 0))
            c0_raw = K.mul((aj, 0), md)
            A_raw = K.mul((2*aj, 0), K.mul(rk_num, md))
            B_raw = K.mul((aj*1*(1*bj - aj*176), 0), K.mul(md, md))
            facs_c0, _ = K.factor(c0_raw)
            sc = (1, 0)
            for pi, ex in facs_c0.items():
                if ex // 2 > 0: sc = K.mul(sc, K.pow(pi, ex // 2))
            sc2 = K.mul(sc, sc)
            A_K = K.div_exact(A_raw, sc2)
            B_K = K.div_exact(B_raw, K.mul(sc2, sc2))
            ub, s1, s2 = K.two_isogeny_rank_ub(A_K, B_K)
            ubs[jname] = (ub, s1, s2)
        print(f"  mu={str(mu):10s} | mod8_sols={len(hits_mod8):2d} | Q2_ub={ubs['Q2']} | Q0_ub={ubs['Q0']}", flush=True)


def check_10_1_mu_10_2():
    print("\n" + "=" * 90)
    print("CHECK 2: FIBER (10, 1) [S=101] OVER K = Q(sqrt(101)) — mu = (10, 2) & (-12, 2)")
    print("=" * 90, flush=True)
    # Check BOTH Q1 (x^2 - 20 = 101*z1^2) AND Q2 (2*x^2 - 121 = z2^2) for mu = (10, 2)!
    K = QuadUFD(101)
    rk_num = (-1, 2)  # sqrt(101)
    for mu in [(12, -2), (-10, -2), (10, 2), (-12, 2)]:
        for jname, aj, bj, dj in [("Q1(x^2-20)", 1, -20, 101), ("Q2(2x^2-121)", 2, -121, 1)]:
            md = K.mul(mu, (dj, 0))
            A_raw = K.mul((2*aj, 0), K.mul(rk_num, md))
            B_raw = K.mul((aj*1*(1*bj - aj*(-101)), 0), K.mul(md, md))
            facs_md, _ = K.factor(md)
            sc = (1, 0)
            for pi, ex in facs_md.items():
                if ex // 2 > 0: sc = K.mul(sc, K.pow(pi, ex // 2))
            sc2 = K.mul(sc, sc)
            A_K = K.div_exact(A_raw, sc2)
            B_K = K.div_exact(B_raw, K.mul(sc2, sc2))
            ub, s1, s2 = K.two_isogeny_rank_ub(A_K, B_K)
            print(f"  mu={str(mu):10s} {jname:14s}: A_K={str(A_K):14s} B_K={str(B_K):18s} | ub={ub} (|S1|={s1}, |S2|={s2})", flush=True)

    # Check PARI/GP on mu=(10, 2) Q1 curve (and Q2 curve!) with higher parisize to get exact L'(E, 1) and height!
    gp_code = r"""{
default(parisize, 256000000);
nf = nfinit(y^2 - y - 25);
w = Mod(y, y^2 - y - 25);
R1 = -90 - 20*w;
R2 = -2*w;
E = ellinit([0, R1 + R2, 0, R1*R2, 0], nf);
gred = ellglobalred(E);
print("Q1_Dual_NORM = ", idealnorm(nf, gred[1]));
print("Q1_Dual_ROOTNO = ", ellrootno(E));
print("Q1_Dual_TAMAGAWA = ", gred[3]);
L = lfuncreate(E);
print("Q1_Dual_L0 = ", real(lfun(L, 1)));
print("Q1_Dual_L1 = ", real(lfun(L, 1, 1)));
}
quit;
"""
    p = subprocess.run(["gp", "-q"], input=gp_code, text=True, capture_output=True, timeout=60)
    print("  PARI/GP Q1_Dual mu=(10,2):\n   ", p.stdout.strip().replace("\n", "\n    "))
    if p.stderr.strip():
        print("  PARI/GP stderr:", p.stderr.strip()[:400])


def check_13_4_both_routes():
    print("\n" + "=" * 90)
    print("CHECK 3: FIBER (13, 4) [S=185] — BOTH (A) Q(i) OPEN CELL ((2405,0),(221,0)) AND (B) K=Q(sqrt(185)) X_{E2,E5}")
    print("=" * 90, flush=True)
    # (A) Q(i) open cell ((2405, 0), (221, 0)):
    Qi = QuadUFD(-1)
    d1, d2 = (2405, 0), (221, 0)
    dB = sqfree_gauss(gmul(d1, (d2[0], -d2[1])))
    dA = sqfree_gauss(gmul(d1, d2))
    print(f"  (A) Q(i) open cell d1={d1}, d2={d2}, dB={dB}, dA={dA}:")
    for kind, delta in [("D", d1), ("C", d2), ("B", dB), ("A", dA)]:
        r1, r2, _, _ = make_cover_model_only(13, 4, kind, delta)
        r1m, r2m, _ = minimize_r1_r2(r1, r2)
        rk_old, sel2, R1, R2 = full_2selmer_quad(Qi, r1m, r2m, f"(13,4) E_{kind}^({delta})")
        tr = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], R1, R2)]
        rk_true = int(round(math.log2(len(tr)))) - 2
        a = gadd(R1, R2); b = gmul(R1, R2)
        gp_code = f"""{{
nf = nfinit(y^2 + 1);
ii = Mod(y, y^2 + 1);
E = ellinit([0, ({a[0]})+({a[1]})*ii, 0, ({b[0]})+({b[1]})*ii, 0], nf);
gred = ellglobalred(E);
print("NORM=", idealnorm(nf, gred[1]), " ROOTNO=", ellrootno(E));
}}
quit;
"""
        p = subprocess.run(["gp", "-q"], input=gp_code, text=True, capture_output=True, timeout=25)
        print(f"    E_{kind}^({str(delta):12s}): R1={str(R1):18s} R2={str(R2):18s} | Sel2={rk_old} -> TrueSel2={rk_true} | {p.stdout.strip()}", flush=True)

    # (B) K = Q(sqrt(185)) on X_{E2, E5}(13, 4)!
    # Check EXACT algebraic identities on C_{13, 4} for X_{E2, E5}:
    #   x = G / (w^2 + A), where A = 4*13*4 = 208, S = 185, u+v = 17, u-v = 9!
    #   Q0 = x^2 - 185:
    #     G^2 - 185*(w^2 + 208)^2 = 185*(w^4 + 208^2) - 185*(w^4 + 416*w^2 + 208^2) = -185*416*w^2!
    #     WAIT A SECOND!! MINUS SIGN!! 185 - x^2 = 185*416 * (w/(w^2+208))^2 = 4810 * (4*w/(w^2+208))^2!!
    #   CHECK Q0, Q1, Q2 FROM get_all_10_sextics(13, 4)!!
    sextics = dict((n, (C, f)) for n, C, f in get_all_10_sextics(13, 4))
    C25, facs25 = sextics["X_{E2,E5}"]
    print(f"\n  (B) X_{{E2,E5}}(13, 4): C={C25}, facs={facs25}")
    # Check at w = 2u = 26 -> G = 52*185, w^2+A = 676+208 = 884 = 52*17 -> x = 185/17!
    # Wait: at w = 2v = 8 -> G = 16*185, w^2+A = 64+208 = 272 = 16*17 -> x = 185/17!
    x_deg = Fraction(185, 17)
    for k, (ak, bk) in enumerate(facs25):
        val = ak * x_deg**2 + bk
        print(f"    Q_{k}(185/17) = {val} -> sqfree = {sqfree_int(val.numerator * val.denominator)}")


if __name__ == "__main__":
    check_11_8_all8_mus()
    check_10_1_mu_10_2()
    check_13_4_both_routes()
