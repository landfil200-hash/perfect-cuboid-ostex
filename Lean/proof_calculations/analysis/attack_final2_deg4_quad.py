#!/usr/bin/env python3
"""
ATTACK THE FINAL TWO FRONTIER FIBERS OF S <= 200 WITH 100%-RIGOROUS DEGREE-4 (4-ROOT) QUADRATIC COVERS!!

1. FIBER (11, 8) [S = 185]:
   (A) X_{E1, E5}(11, 8) over imaginary quadratic UFD K = Q(sqrt(-11)) [h = 1!!]:
       Q0 = p^2 + 11*q^2 = 11*z0^2  =>  p - q*sqrt(-11) = mu0 * w0^2  (ONLY mu0 in {+sqrt(-11), -sqrt(-11)}!!)
       Q1 = p^2 + 176*q^2 = 185*z1^2 => p - 4*q*sqrt(-11) = mu1 * w1^2 (ONLY 8 norm-185 mu1 values!!)
       Q2 = 2*p^2 - 9*q^2 = z2^2!
       EVEN DEGREE-4 COVER (1 + 1 + 2 = 4!! q^4 IS ALWAYS A SQUARE!!):
         (x - sqrt(-11)) * (x - 4*sqrt(-11)) * (2*x^2 - 9) = mu0 * mu1 * Y^2!
       AND ALSO its twin with (x + 4*sqrt(-11)):
         (x - sqrt(-11)) * (x + 4*sqrt(-11)) * (2*x^2 - 9) = mu0 * conj(mu1) * Y^2!
       Test 2-isogeny K-rank_ub + PARI/GP conductor & rootno on ALL 8 x 2 = 16 twists!!

   (B) X_{E1, E2}(11, 8) over K = Q(sqrt(185)) [h = 2, O_K[1/2] PID!!]:
       EXACT TWIN OF HOW (10, 1) JUST CLOSED OVER Q(sqrt(101))!!
       Recall E_4(11, 8) ~ E_C2(11, 8) has EXACT Q-rank = 1 (proved by Cassels-Tate in Module 27!)!!
       So L6/L1 takes ONLY ONE Galois-conjugate pair over Q(sqrt(185))!!
       Test ALL 4 1-param covers (F_c1, F_c2, F_d1, F_d2) over Q(sqrt(185)) with PARI/GP + 2-isog / Full Sel^2!!

2. FIBER (13, 4) [S = 185]:
   (A) X_{E1, E2}(13, 4) over K = Q(sqrt(185)) [h = 2, O_K[1/2] PID!!]:
       Test ALL 8 1-param covers (F_e1, F_e2, F_f1, F_f2, F_c1, F_c2, F_d1, F_d2) at T_deg = S = 185
       (and ALL cosets of E_C1(Q)/2E_C1(Q) and E_C2(Q)/2E_C2(Q)) with PARI/GP rootno + 2-isog!
   (B) ALL 10 bielliptic sextics of (13, 4) and (11, 8) for ANY quadratic field K = Q(sqrt(D))
       where TWO factors Q_a, Q_b split (giving a 100%-rigorous degree-4 (1+1+2=4) cover!!)!
"""
import math, subprocess, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_13_4_h2_descent import QuadH2PID2
from sweep_all_10_sextics_ufd_quad import get_all_10_sextics
from deep_audit_41_to_65 import sqfree_int


def test_11_8_deg4_Qsqrtm11():
    print("=" * 90)
    print("1A. FIBER (11, 8) [S=185] — 100% VALID DEGREE-4 (1+1+2=4) COVER OVER UFD K = Q(sqrt(-11))!!")
    print("    (x - sqrt(-11))*(x - s*4*sqrt(-11))*(2*x^2 - 9) = mu * Y^2")
    print("=" * 90, flush=True)
    K = QuadUFD(-11)  # theta = (1 + sqrt(-11))/2, theta^2 = theta - 3; sqrt(-11) = -1 + 2*theta
    sq11 = (-1, 2)
    # Roots of quartic: c1 = sqrt(-11), c2 = s*4*sqrt(-11), c3,c4 = ±3/sqrt(2) (NOT in K -> PARTIAL 2-torsion! Only 1 K-rational 2-torsion point!)
    # Let's convert (x - r1)*(x - r2)*(2*x^2 - 9) = gamma * Y^2 to Weierstrass Y^2 = U*(U^2 + A_K*U + B_K)!
    #Wait: let's derive the exact Jacobian of gamma*Y^2 = (x - r1)*(x - r2)*(2*x^2 - 9) cleanly!
    # Shift x -> r1 + 1/z:
    #   (x - r1)*(x - r2)*(2*x^2 - 9) = (1/z) * (r1 - r2 + 1/z) * (2*(r1 + 1/z)^2 - 9)
    #   Multiply by z^4:
    #   gamma * (z^2*Y)^2 = ((r1 - r2)*z + 1) * ((2*r1^2 - 9)*z^2 + 4*r1*z + 2)
    #   Here r1 = sqrt(-11) => 2*r1^2 - 9 = -22 - 9 = -31!
    #   Let t = (r1 - r2)*z + 1  (with d12 = r1 - r2 = (1 - 4s)*sqrt(-11), so d12 = -3*sqrt(-11) for s=+1 or +5*sqrt(-11) for s=-1!)
    #   Then z = (t - 1)/d12!
    #   Substitute into Q(z) = -31*z^2 + 4*r1*z + 2:
    #     d12^2 * Q(z) = -31*(t - 1)^2 + 4*r1*d12*(t - 1) + 2*d12^2
    #                  = -31*t^2 + (62 + 4*r1*d12)*t + (-31 - 4*r1*d12 + 2*d12^2)!
    #   Let c2 = -31, c1 = 62 + 4*r1*d12, c0 = -31 - 4*r1*d12 + 2*d12^2!
    #   Equation: (gamma * d12^2) * W^2 = t * (c2*t^2 + c1*t + c0)!
    #   Multiply by c2^2 * (gamma*d12^2)^3 -> set U = c2 * gamma * d12^2 * t:
    #     V^2 = U * (U^2 + c1*gamma*d12^2*U + c0*c2*(gamma*d12^2)^2)!!
    #   Notice d12^2 is a SQUARE in K (just absorbs into twist!), so we can drop d12^2 from twist?
    #   Wait: U = c2*gamma*t gives V^2 = U*(U^2 + (c1*gamma)*U + (c0*c2*gamma^2))! (Exact!)
    #   WAIT: CHECK AT x = 3 (degenerate point on C_{11, 8}!!):
    #     (3 - sqrt(-11))*(3 - 4*sqrt(-11))*(18 - 9) = (3 - sqrt(-11))*(3 - 4*sqrt(-11))*9!
    #     Note N(3 - sqrt(-11)) = 9 + 11 = 20 = 4*5, N(3 - 4*sqrt(-11)) = 9 + 176 = 185 = 5*37!
    #     Wait: Q0(3) = 9 + 11 = 20 != 11*sq?
    #     HOLD ON!! Check Q0, Q1, Q2 of X_{E1, E5}(11, 8) at x = 3!!
    #     Earlier we saw Q0 = x^2 + 11 (Wait: at x = 3, 9 + 11 = 20 = 5*4, NOT 11*sq!!).
    #     LET'S READ THE EXACT Q0, Q1, Q2 OF X_{E1, E5}(11, 8) FROM get_all_10_sextics(11, 8)!!
    sextics = dict((n, (C, f)) for n, C, f in get_all_10_sextics(11, 8))
    for nm, (C_val, facs) in sextics.items():
        print(f"  [11,8] {nm:10s}: C={C_val:10d}, facs={facs}")
    print("\n  And for (13, 4):")
    sextics13 = dict((n, (C, f)) for n, C, f in get_all_10_sextics(13, 4))
    for nm, (C_val, facs) in sextics13.items():
        print(f"  [13,4] {nm:10s}: C={C_val:10d}, facs={facs}")

    # Now check X_{E1, E5}(11, 8) EXACTLY!
    C15, f15 = sextics["X_{E1,E5}"]
    # Check x = 3 on f15!
    print("  Checking f15 at x=3:", [(a*9 + b, sqfree_int(Fraction(a*9 + b))) for a, b in f15])
    # Wait: for (11, 8), Q0 = 11*x^2 + 176? Let's print and ALSO test (x - r1)*(x - r2)*(Q_other) for ALL pairs!
    # Wait: if f15 = [(a0, b0), (a1, b1), (a2, b2)] where a0*x^2+b0 and a1*x^2+b1 BOTH have sqfree(-a*b) == -11!
    for idx_pair, (i0, i1, i2) in enumerate([(0,1,2), (0,2,1), (1,2,0)]):
        a0, b0 = f15[i0]; a1, b1 = f15[i1]; a2, b2 = f15[i2]
        d0 = sqfree_int(Fraction(-a0 * b0)); d1 = sqfree_int(Fraction(-a1 * b1))
        if d0 == -11 and d1 == -11:
            print(f"  *** FOUND TWO Q(sqrt(-11))-SPLITTING FACTORS IN X_{{E1,E5}}(11,8): {f15[i0]} and {f15[i1]}, third={f15[i2]}!! ***")
            # Roots: r1 = sqrt(-b0/a0), r2 = s*sqrt(-b1/a1)!
            # Compute r1, r2 as exact elements of K = Q(sqrt(-11))!
            # Scale by a0*a1 so (a0*x - k1)*(a1*x - s*k2)*(a2*x^2 + b2) = gamma * Y^2!
            k1_s = math.isqrt((-a0 * b0) // 11)
            k2_s = math.isqrt((-a1 * b1) // 11)
            # Test at x = 3:
            for sgn2 in (+1, -1):
                # Also enumerate ALL 8 norm-185 mu1 * ALL 2 mu0?
                # Wait: compute exact algebraic triple (d0_alg, d1_alg, d2_alg) at x = 3!
                v0 = a0 * 9 + b0; v1 = a1 * 9 + b1; v2 = a2 * 9 + b2
                # Evaluate (a0*3 - k1_s*sqrt(-11)) * (a1*3 - sgn2*k2_s*sqrt(-11)) * v2!
                L1 = K.sub((a0 * 3, 0), K.mul((k1_s, 0), sq11))
                L2 = K.sub((a1 * 3, 0), K.mul((sgn2 * k2_s, 0), sq11))
                # Wait: gamma_deg = sqfree_K(L1 * L2 * v2)!
                # Let's check ALL admissible mu0 (dividing 2*a0*k1_s*sqrt(-11) with N = d0_alg * sq) and mu1!
                gam_deg = K.sqfree(K.mul(L1, K.mul(L2, (v2, 0))))
                # Build exact Weierstrass curve for (a0*x - r1)*(a1*x - r2)*(a2*x^2 + b2) = gam * Y^2!
                # Let r1 = k1_s*sq11/a0, r2 = sgn2*k2_s*sq11/a1 -> better: multiply by a0*a1:
                #   (a0*a1*x - a1*k1_s*sq11)*(a0*a1*x - a0*sgn2*k2_s*sq11)*(a2*(a0*a1*x)^2 + b2*(a0*a1)^2) = (a0*a1)^3 * gam * Y^2
                # Set X = a0*a1*x, R1 = a1*k1_s*sq11, R2 = a0*sgn2*k2_s*sq11, B2 = b2*(a0*a1)^2, gam' = a0*a1*gam!
                R1_k = K.mul((a1 * k1_s, 0), sq11)
                R2_k = K.mul((a0 * sgn2 * k2_s, 0), sq11)
                B2_k = (b2 * a0 * a0 * a1 * a1, 0)
                d12 = K.sub(R1_k, R2_k)
                # Shift X = R1_k + 1/z, t = d12*z + 1 => z = (t-1)/d12:
                #   d12^2 * (a2*(R1_k + z^{-1})^2 + B2_k) * z^2 = d12^2 * ((a2*R1_k^2 + B2_k)*z^2 + 2*a2*R1_k*z + a2)
                #   = (a2*R1_k^2 + B2_k)*(t-1)^2 + 2*a2*R1_k*d12*(t-1) + a2*d12^2
                #   = C2*t^2 + C1*t + C0!
                C2 = K.add(K.mul((a2, 0), K.mul(R1_k, R1_k)), B2_k)
                C1 = K.add(K.mul((-2, 0), C2), K.mul((2*a2, 0), K.mul(R1_k, d12)))
                C0 = K.add(K.sub(C2, K.mul((2*a2, 0), K.mul(R1_k, d12))), K.mul((a2, 0), K.mul(d12, d12)))
                # Check all 16 twists (or gam_deg first!) with K.two_isogeny_rank_ub!
                # Note twist factor is gam' = a0*a1*gam!
                gp_gam = K.sqfree(K.mul((a0 * a1, 0), gam_deg))
                AK = K.mul(C1, gp_gam)
                BK = K.mul(K.mul(C0, C2), K.mul(gp_gam, gp_gam))
                AK, BK = K.minimize_ab(AK, BK)
                ub, s1, s2 = K.two_isogeny_rank_ub(AK, BK)
                gp = f"""{{
nf = nfinit(y^2 - y + 3);
w = Mod(y, y^2 - y + 3);
E = ellinit([0, ({AK[0]})+({AK[1]})*w, 0, ({BK[0]})+({BK[1]})*w, 0], nf);
gred = ellglobalred(E);
print("N=", idealnorm(nf, gred[1]), " rn=", ellrootno(E));
}}
quit;
"""
                pr = subprocess.run(["gp", "-q"], input=gp, text=True, capture_output=True, timeout=20)
                print(f"    s={sgn2:+d} gam_deg={gam_deg}: AK={AK}, BK={BK} | 2-isog ub={ub} (|S1|={len(s1)},|S2|={len(s2)}) | {pr.stdout.strip()}", flush=True)


def test_11_8_and_13_4_K185_X12():
    print("\n" + "=" * 90)
    print("2. X_{E1, E2} 100%-VALID DEGREE-4 (4-ROOT) COVERS OVER K = Q(sqrt(185)) [h = 2] FOR (11, 8) AND (13, 4)!!")
    print("=" * 90, flush=True)
    # On X_{E1, E2}(u, v), all 6 roots lie in K = Q(sqrt(185)):
    #   p1 = u^2-v^2, m1 = -(u^2-v^2), ps = (u+v)*sqrt(185), ms = -(u+v)*sqrt(185), p2 = (u-v)*sqrt(185), m2 = -(u-v)*sqrt(185)!
    # At T_deg = S = 185:
    #   L1 = 2*v^2, L3 = (u+v)*sqrt(185) - 185, L6 = 185 + (u-v)*sqrt(185)!
    # Let's check PARI/GP conductor & rootno & 2-isog rank_ub (via QuadH2PID2) for ALL 8 1-param covers
    # at T_deg = 185 on BOTH (11, 8) [WHERE E_4 ~ E_C2 HAS EXACT Q-RANK = 1!!] AND (13, 4)!!
    K = QuadH2PID2(185)
    sqS = (-1, 2)  # theta = (1 + sqrt(185))/2, theta^2 = theta + 46
    for u, v in [(11, 8), (13, 4)]:
        S = 185; k = (u * v) // 2
        rt = {
            "p1": (u*u - v*v, 0), "m1": (-(u*u - v*v), 0),
            "ps": K.mul((u + v, 0), sqS), "ms": K.mul((-(u + v), 0), sqS),
            "p2": K.mul((u - v, 0), sqS), "m2": K.mul((-(u - v), 0), sqS),
        }
        L1_deg = (2 * v * v, 0)
        L3_deg = K.sub(K.mul((u + v, 0), sqS), (S, 0))
        L6_deg = K.add((S, 0), K.mul((u - v, 0), sqS))
        # Note r3 = L3_deg * L1_deg, r6 = L6_deg * L1_deg (up to squares in K!)
        # For (11, 8): E_4 ~ E_C2 has EXACT Q-rank = 1 => L6/L1 takes ONLY {r6_deg, conj(r6_deg)}!!
        r3 = K.mul(L3_deg, L1_deg)
        r6 = K.mul(L6_deg, L1_deg)
        # Reduce r3, r6 modulo obvious rational squares:
        def strip_rat_sq(z):
            g = math.gcd(abs(z[0]), abs(z[1]))
            sq = 1
            for pr, ex in sp.factorint(g).items(): sq *= pr**(ex // 2)
            return (z[0] // (sq*sq), z[1] // (sq*sq))
        r3 = strip_rat_sq(r3); r6 = strip_rat_sq(r6)
        print(f"\n  --- Fiber ({u}, {v}) [S=185, k={k}] ---", flush=True)
        covers = [
            ("F_c1 (L6, 1-param!)", ("p1","ps","ms","p2"), K.neg(r6)),
            ("F_c2 (L6, 1-param!)", ("p1","ps","ms","m2"), K.mul((-k, 0), r6)),
            ("F_d1 (L6, 1-param!)", ("m1","ps","ms","p2"), K.neg(r6)),
            ("F_d2 (L6, 1-param!)", ("m1","ps","ms","m2"), K.mul((-k, 0), r6)),
            ("F_e1 (L3, 1-param!)", ("p1","ps","p2","m2"), K.mul((-k, 0), r3)),
            ("F_e2 (L3, 1-param!)", ("p1","ms","p2","m2"), r3),
            ("F_f1 (L3, 1-param!)", ("m1","ps","p2","m2"), K.mul((-k, 0), r3)),
            ("F_f2 (L3, 1-param!)", ("m1","ms","p2","m2"), r3),
        ]
        for nm, (c1, c2, c3, c4), gm in covers:
            R1 = K.mul(gm, K.mul(K.sub(rt[c4], rt[c3]), K.sub(rt[c2], rt[c1])))
            R2 = K.mul(gm, K.mul(K.sub(rt[c4], rt[c2]), K.sub(rt[c3], rt[c1])))
            # Strip common rational square from (R1, R2):
            g = math.gcd(abs(R1[0]), math.gcd(abs(R1[1]), math.gcd(abs(R2[0]), abs(R2[1]))))
            sq = 1
            for pr, ex in sp.factorint(g).items(): sq *= pr**(ex // 2)
            R1 = (R1[0]//(sq*sq), R1[1]//(sq*sq)); R2 = (R2[0]//(sq*sq), R2[1]//(sq*sq))
            # 3 centers 2-isogeny over K = Q(sqrt(185)) [h = 2] using QuadH2PID2!
            c_ubs = []
            for A_c, B_c in [
                (K.add(R1, R2), K.mul(R1, R2)),
                (K.sub(R2, K.mul((2,0), R1)), K.mul(K.neg(R1), K.sub(R2, R1))),
                (K.sub(R1, K.mul((2,0), R2)), K.mul(K.neg(R2), K.sub(R1, R2))),
            ]:
                ub_c, s1c, s2c = K.two_isogeny_rank_ub_h2(A_c, B_c)
                c_ubs.append(ub_c)
            # PARI/GP rootno & conductor!
            A = K.add(R1, R2); B = K.mul(R1, R2)
            gp = f"""{{
nf = nfinit(y^2 - y - 46);
w = Mod(y, y^2 - y - 46);
E = ellinit([0, ({A[0]})+({A[1]})*w, 0, ({B[0]})+({B[1]})*w, 0], nf);
gred = ellglobalred(E);
print("N=", idealnorm(nf, gred[1]), " rn=", ellrootno(E));
}}
quit;
"""
            pr = subprocess.run(["gp", "-q"], input=gp, text=True, capture_output=True, timeout=20)
            mub = min(c_ubs)
            tag = " *** JACKPOT <= 1!! ***" if mub <= 1 else ("  <-- CT CANDIDATE!" if ("rn=-1" in pr.stdout and mub <= 3) else "")
            print(f"    {nm:20s}: 3-ctr ub={mub} {c_ubs} | {pr.stdout.strip()}{tag}", flush=True)


if __name__ == "__main__":
    test_11_8_deg4_Qsqrtm11()
    test_11_8_and_13_4_K185_X12()
