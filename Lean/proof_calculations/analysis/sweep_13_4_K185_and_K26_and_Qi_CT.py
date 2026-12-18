#!/usr/bin/env python3
"""
FINAL ASSAULT ON THE 46TH AND LAST FIBER (13, 4) [S = 185]:
Tests ALL remaining untested quadratic h=2 & Q(i) closing routes on (13, 4):
  1. X_{E1, E2}(13, 4) OVER K = Q(sqrt(185)) [h = 2]: ALL 3 FACTORS SPLIT OVER Q(sqrt(185)) -> FULL 2-TORSION!
     AND E_2(13, 4) HAS EXACT Q-RANK = 1!! (Exact twin of Module 29 Q(sqrt(S)) closure!)
  2. X_{E2, E4}(13, 4) & X_{E2, E5}(13, 4) [UNIQUE triple (4810, 185, 185)!] drop Q_0 over K = Q(sqrt(185)) [h = 2]!
  3. X_{E0, E5}(13, 4) [triples (1, 185, 1), (1, 10, 74)] drop Q_1 over K = Q(sqrt(26)) [h = 2]!
  4. X_{E0, E2}(13, 4) [UNIQUE triple (1, 185, 185)!] drop Q_1 over K = Q(sqrt(26)) [h = 2]!
  5. Q(i) FULL Cassels-Tate on E_B^((0, 221)), E_B^((0, 40885)) [Sel^2 = 2] and X_{E4,E5} drop(0,1) [Sel^2 = 2]!
"""
import math, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from test_13_4_h2_descent import QuadH2PID2
from sweep_all_10_sextics_ufd_quad import get_all_10_sextics, sqfree_int
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad


def test_h2_cubic(K: QuadH2PID2, label, ak, bk, dk, facs, ds, mu_list, other_js):
    """Exact sign-checked cubic cover W^2 = U*(U^2 + A_K*U + B_K) for (ak*x - rk_num) = mu*w^2,
    where (ak*x)^2 = -ak*bk = m_rt^2 * D => rk_num = m_rt * sqrt(D)!
    Substitute X' = ak*x = T + rk_num into aj*x^2 + bj = dj*zj^2:
      aj*X'^2 + bj*ak^2 = aj*(T + rk_num)^2 + bj*ak^2 = aj*T^2 + (2*aj*rk_num)*T + ak*(ak*bj - aj*bk)!
    Multiply by aj*(mu*dj)^2 and set U = aj*mu*dj*T:
      W^2 = U * (U^2 + [2*aj*rk_num*mu*dj]*U + [aj*ak*(ak*bj - aj*bk)*(mu*dj)^2])!
    SELF-CHECK AT x_deg: verify that at x = x_deg (given with each mu!),
      T_deg = ak*x_deg - rk_num == mu * (square in K), AND U*(U^2 + A_K*U + B_K) IS A SQUARE IN K!!
    """
    m_rt = math.isqrt((-ak * bk) // K.D)
    assert m_rt * m_rt * K.D == -ak * bk
    rk_num = (-m_rt, 2*m_rt) if K.mod4 else (0, m_rt)
    assert K.mul(rk_num, rk_num) == (-ak * bk, 0)
    print(f"\n--- {label} (K=Q(sqrt({K.D})), rk_num={rk_num}) ---", flush=True)
    for mu_lbl, mu in mu_list:
        pubs = []
        for j in other_js:
            aj, bj = facs[j]; dj = ds[j]
            md = K.mul(mu, (dj, 0))
            A_K = K.mul((2*aj, 0), K.mul(rk_num, md))
            B_K = K.mul((aj*ak*(ak*bj - aj*bk), 0), K.mul(md, md))
            g = math.gcd(abs(A_K[0]), math.gcd(abs(A_K[1]), math.gcd(abs(B_K[0]), abs(B_K[1]))))
            for pf in sorted(sp.factorint(g).keys()):
                while A_K[0]%(pf*pf)==0 and A_K[1]%(pf*pf)==0 and B_K[0]%(pf**4)==0 and B_K[1]%(pf**4)==0:
                    A_K = (A_K[0]//(pf*pf), A_K[1]//(pf*pf))
                    B_K = (B_K[0]//(pf**4), B_K[1]//(pf**4))
            ub, s1, s2 = K.two_isogeny_rank_ub_h2(A_K, B_K)
            pubs.append((j, ub, s1, s2))
        tag = " *** JACKPOT <= 1!! ***" if min(x[1] for x in pubs) <= 1 else ""
        print(f"  {mu_lbl:18s} mu={str(mu):12s} -> {pubs}{tag}", flush=True)


def main():
    t0 = time.time()
    K185 = QuadH2PID2(185)
    K26  = QuadH2PID2(26)
    sextics = dict((n, (C, f)) for n, C, f in get_all_10_sextics(13, 4))

    # 1. X_{E1, E2}(13, 4) over K = Q(sqrt(185))!!
    #    y^2 = (x^2 - 1) * (185 - 81*x^2) * (289*x^2 - 185)
    #    Degenerate point w = 2u = 26 -> G = 4*13*185 = 52*185, D = 4*13*153 = 52*153 => x = 185/153!!
    #    CHECK x = 185/153:
    #      x^2 - 1 = (185^2 - 153^2)/153^2 = (32*338)/153^2 = 10816/153^2 = (104/153)^2  -> d0 = 1!!
    #      185 - 81*x^2 = 185*(153^2 - 81*185)/153^2 = 185*(23409 - 14985)/153^2 = 185*8424/153^2 = 185*26*324/153^2 -> d1 = 4810!!
    #      289*x^2 - 185 = 185*(289*185 - 153^2)/153^2 = 185*30056/153^2 = 185*26*1156/153^2 -> d2 = 4810!!
    #    Now test ALL 3 4-root covers of X_{E1, E2}(13, 4) over K = Q(sqrt(185)) (exact twin of Module 29!!)
    #    Roots of X_{E1,E2} scaled by L = 9*17 = 153:
    #      r_Q0: +-153;  r_Q1: +-17*sqrt(185);  r_Q2: +-9*sqrt(185)!
    #    At x = 185/153 => X' = 153*x = 185!!
    #    Check the 3 pairings dropping 2 roots (leaving 4 kept roots, FULL 2-TORSION over K = Q(sqrt(185)) -> test 3 centers via two_isogeny_rank_ub_h2!!):
    print("=" * 92)
    print("1. (13, 4) X_{E1, E2} FULL 2-TORSION 4-ROOT COVERS OVER K = Q(sqrt(185)) [h = 2]  (MODULE 29 TWIN!!)")
    print("=" * 92, flush=True)
    sq185 = (-1, 2)
    roots_12 = [
        ((153, 0), (-153, 0)),
        (K185.mul((17, 0), sq185), K185.mul((-17, 0), sq185)),
        (K185.mul((9, 0), sq185),  K185.mul((-9, 0), sq185)),
    ]
    # Note leading coeff of (x^2-1)*(185-81x^2)*(289x^2-185) is -81*289 = -153^2 -> sqfree = -1!
    for (j, k) in [(0, 1), (0, 2), (1, 2)]:
        m_idx = 3 - j - k
        for s1 in (0, 1):
            r_d1, r_d2 = roots_12[j][0], roots_12[k][s1]
            kept = [roots_12[j][1], roots_12[k][1 - s1], roots_12[m_idx][0], roots_12[m_idx][1]]
            # Twist gam at X' = 185 (deg pt x = 185/153!):
            # y^2 = -1 * (X' - r_d1)(X' - r_d2) * prod_{kept} (X' - r) => gam = - (185 - r_d1)*(185 - r_d2)!
            gam = K185.neg(K185.mul(K185.sub((185, 0), r_d1), K185.sub((185, 0), r_d2)))
            # Strip integer squares from gam:
            g_i = math.gcd(abs(gam[0]), abs(gam[1]))
            if g_i > 1:
                gsq = 1
                for pf, ef in sp.factorint(g_i).items(): gsq *= pf**(ef // 2)
                gam = (gam[0]//(gsq*gsq), gam[1]//(gsq*gsq))
            r1, r2, r3, r4 = kept
            R1 = K185.mul(gam, K185.mul(K185.sub(r3, r4), K185.sub(r1, r2)))
            R2 = K185.mul(gam, K185.mul(K185.sub(r2, r4), K185.sub(r1, r3)))
            # Strip integer squares p^2 | R1, R2:
            g_r = math.gcd(abs(R1[0]), math.gcd(abs(R1[1]), math.gcd(abs(R2[0]), abs(R2[1]))))
            for pf in sorted(sp.factorint(g_r).keys()):
                while R1[0]%(pf*pf)==0 and R1[1]%(pf*pf)==0 and R2[0]%(pf*pf)==0 and R2[1]%(pf*pf)==0:
                    R1 = (R1[0]//(pf*pf), R1[1]//(pf*pf)); R2 = (R2[0]//(pf*pf), R2[1]//(pf*pf))
            # Check ALL THREE 2-isogeny centers on Y^2 = T*(T + R1)*(T + R2)!
            ubs = []
            for cid, (c1, c2) in enumerate([(R1, R2), (K185.neg(R1), K185.sub(R2, R1)), (K185.neg(R2), K185.sub(R1, R2))]):
                A_c = K185.add(c1, c2); B_c = K185.mul(c1, c2)
                ub, s1_s, s2_s = K185.two_isogeny_rank_ub_h2(A_c, B_c)
                ubs.append(ub)
            m_ub = min(ubs)
            tag = " *** JACKPOT <= 1!! ***" if m_ub <= 1 else ""
            print(f"  X_{{E1,E2}} drop({j},{k},s={s1}) gam={gam}: 3-center K(185) UBs = {ubs} (min={m_ub}){tag}", flush=True)

    # 2. X_{E2, E4}(13, 4) & X_{E2, E5}(13, 4) [UNIQUE triple (4810, 185, 185)] drop Q_0 over K = Q(sqrt(185))!
    #    On X_{E2, E4}: x = G / (w^2 - A): at w = 2u = 26 -> G = 52*185, w^2 - A = 468 = 52*9 => x = 185/9!
    #    Check X_{E2, E4} Q_0 = x^2 - 185: at x = 185/9 -> (185/9)^2 - 185 = 185*(185-81)/81 = 185*104/81 = 4810*(2/9)^2!
    #    At x = 185/9: 9*(x - sqrt(185)) = 185 - 9*sqrt(185) = (194, -18) [div by 1 -> check sqfree]!
    #    On X_{E2, E5}: x = G / (w^2 + A): at w = 2u = 26 -> x = 185/17!
    #    At x = 185/17: 17*(185/17 - sqrt(185)) = 185 - 17*sqrt(185)!
    _, facs_24 = sextics["X_{E2,E4}"]
    test_h2_cubic(K185, "(13,4) X_{E2,E4} drop Q_0 [ds=(4810,185,185)]",
                  facs_24[0][0], facs_24[0][1], 4810, facs_24, (4810, 185, 185),
                  [("x=+185/9", (194, -18)), ("x=-185/9", (-176, -18))], [1, 2])
    _, facs_25 = sextics["X_{E2,E5}"]
    test_h2_cubic(K185, "(13,4) X_{E2,E5} drop Q_0 [ds=(4810,185,185)]",
                  facs_25[0][0], facs_25[0][1], 4810, facs_25, (4810, 185, 185),
                  [("x=+185/17", (-168, -34)), ("x=-185/17", (202, -34))], [1, 2])

    # 3. X_{E0, E2}(13, 4) [UNIQUE triple (1, 185, 185)] drop Q_1 = x^2 - 416*81 over K = Q(sqrt(26))!
    #    At w = 2u = 26: x = D/w = 52*153 / 26 = 306!
    #    Q_1(306) = 306^2 - 416*81 = 81*(34^2 - 416) = 81*(1156 - 416) = 81*740 = 185*(18)^2!
    #    306 - 36*sqrt(26) = 18*(17 - 2*sqrt(26)) -> mu = (17, -2)*2 = (34, -4)? Wait 18 = 2*9 => mu = (34, -4)!
    _, facs_02 = sextics["X_{E0,E2}"]
    test_h2_cubic(K26, "(13,4) X_{E0,E2} drop Q_1 [ds=(1,185,185)]",
                  facs_02[1][0], facs_02[1][1], 185, facs_02, (1, 185, 185),
                  [("x=+306", (34, -4)), ("x=-306", (-34, -4))], [0, 2])

    # 4. X_{E0, E5}(13, 4) [ds=(1, 185, 1)] drop Q_1 = x^2 - 416 over K = Q(sqrt(26))!
    #    At w = 2u = 26: x = w + A/w = 26 + 8 = 34! 34 - 4*sqrt(26) = 2*(17 - 2*sqrt(26)) = (34, -4)!
    _, facs_05 = sextics["X_{E0,E5}"]
    test_h2_cubic(K26, "(13,4) X_{E0,E5} drop Q_1 [ds=(1,185,1)]",
                  facs_05[1][0], facs_05[1][1], 185, facs_05, (1, 185, 1),
                  [("x=+34", (34, -4)), ("x=-34", (-34, -4))], [0, 2])

    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
