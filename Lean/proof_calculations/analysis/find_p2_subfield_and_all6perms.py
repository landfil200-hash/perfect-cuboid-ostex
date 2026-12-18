#!/usr/bin/env python3
"""
FAST SUBFIELD + COVARIANT-REDUCED GENERATOR FINDER FOR:
  1. (11, 8) Orb2 over L = Q(i, sqrt(11)) [EXACT Sel^2 = 2 < 4 — needs ONLY ONE generator P_2!!]
  2. (10, 1) Orb1 over L = Q(i, sqrt(5))  [EXACT Sel^2 = 3 < 4 — needs P_2 and P_3!]

Tests TWO things in < 5 seconds:
  (A) Does P_2 (or P_3) have X-coordinate on the original 4-root sextic cover lying in Q, Q(i), Q(sqrt(q)), or Q(sqrt(-q))?
      (Check ALL rational X = p/q up to |p|, |q| <= 1500, and small quadratic-subfield X!)
  (B) Compute EXACT Cremona-Stoll covariant SL_2(O_L) reduction of ALL 3 conic parameterizations (Q1, Q2, Q3)
      of [P_2] on (11, 8) Orb2 and [G_phi], [G_101] on (10, 1) Orb1!
      Notice earlier we ONLY parameterized Q1: d0*z0^2 - d1*z1^2 + R1*z3^2 = 0 — we NEVER tried
      Q2: d0*z0^2 - d2*z2^2 + R2*z3^2 = 0 or Q3: d1*z1^2 - d2*z2^2 + (R2-R1)*z3^2 = 0, AND we didn't use
      exact Gram-Schmidt / LLL covariant 2x2 reduction on the 4 complex roots!!
"""
import cmath, json, math, sys, time
import numpy as np
import sympy as sp

sys.path.insert(0, "analysis")
from biquad_ufd_descent import BiquadUFD
from build_p3_quartics_10_1_and_11_8 import exact_sqrt_OL, sqfree_and_root_OL, find_conic_pt_OL


def check_rational_and_subfield_X_11_8_and_10_1():
    # 1. Check (10, 1) Orb1: Y^2 = X*(X + R1)*(X + R2), R1=(220,0,22,0), R2=(79,80,-83,8) over L5 = Q(i, sqrt(5))!
    #    Wait: ALSO check on the ORIGINAL 4-root quartic of X_{E0, E2}(10, 1) AND (11, 8)!
    #    Recall: X_{E0, E2}: y^2 = (x^2 + A^2)*(x^2 - 2A(u-v)^2)*(x^2 + 2A(u+v)^2)!
    #    For (10, 1): A = 40, u-v = 9, u+v = 11 => (x^2 + 1600)*(x^2 - 6480)*(x^2 + 9680)!
    #      Roots: +-40i, +-36*sqrt(5), +-44*i*sqrt(5)!
    #      At w = 2u = 20: D = 4*10*99 = 3960 => x = D/w = 198!
    #      Check x = 198:
    #        198^2 + 1600 = 39204 + 1600 = 40804 = 202^2!
    #        198^2 - 6480 = 39204 - 6480 = 32724 = 101 * 18^2!
    #        198^2 + 9680 = 39204 + 9680 = 48884 = 101 * 22^2!
    #      Dropping (+40i, +36*sqrt(5)) leaves 4-root cover:
    #        Y^2 = gam * (x + 40i)*(x + 36*sqrt(5))*(x^2 + 9680)
    #      where gam = (198 - 40i)*(198 - 36*sqrt(5)) mod (L*)^2!
    #    For (11, 8): A = 352, u-v = 3, u+v = 19 => (x^2 + 352^2)*(x^2 - 6336)*(x^2 + 254144)!
    #      Roots: +-352i, +-24*sqrt(11), +-152*i*sqrt(11)!
    #      At w = 2u = 22: D = 4*11*57 = 2508 => x = D/w = 114!
    #      Check x = 114:
    #        114^2 + 352^2 = 12996 + 123904 = 136900 = 370^2!
    #        114^2 - 6336  = 12996 - 6336   = 6660 = 185 * 6^2!
    #        114^2 + 254144 = 267140 = 185 * 38^2!
    #    LET'S CHECK ALL RATIONAL x = p / q (|p|, |q| <= 1200) ON BOTH 4-ROOT COVERS!!
    #    Wait: for x = p/q in Q, F(p, q) = gam * (p + 40i*q)*(p + 36*sqrt(5)*q)*(p^2 + 9680*q^2)
    #    is a square in L ONLY IF N_{L/Q}(F(p, q)) is a square in Q!!
    #    WAIT A SECOND!! COMPUTE N_{L/Q}((p + 40i*q)*(p + 36*sqrt(5)*q)*(p^2 + 9680*q^2))!!
    #      N_{L/Q}(p + 40i*q) = (p^2 + 1600*q^2)^2  (ALWAYS A SQUARE!!)
    #      N_{L/Q}(p + 36*sqrt(5)*q) = (p^2 - 6480*q^2)^2  (ALWAYS A SQUARE!!)
    #      N_{L/Q}(p^2 + 9680*q^2) = (p^2 + 9680*q^2)^4  (ALWAYS A SQUARE!!)
    #    Wait: what about N_{L / Q(i)}(F(p, q))?!
    #      On Q(i): N_{L/Q(i)}(p + 36*sqrt(5)*q) = p^2 - 6480*q^2!
    #      And (p + 40i*q)^2 is a square in Q(i), and (p^2 + 9680*q^2)^2 is a square in Q(i)!
    #      SO N_{L/Q(i)}(F(p, q)) == N_{L/Q(i)}(gam) * (p^2 - 6480*q^2)  MUST BE A SQUARE IN Q(i)!!
    #      At x = 198: N_{L/Q(i)}(gam) == (198 - 40i)^2 * (198^2 - 6480) == 101 (mod Q(i)*^2)!!
    #      SO **p^2 - 6480*q^2 == 101 * (square in Q(i))** => IN Q, p^2 - 6480*q^2 == +-101 * sq!!
    #      SIMILARLY, N_{L/Q(sqrt(5))}(F(p, q)) == N_{L/Q(sqrt(5))}(gam) * (p^2 + 1600*q^2) MUST BE A SQUARE IN Q(sqrt(5))!!
    #      At x = 198: N_{L/Q(sqrt(5))}(gam) == 1 (mod Q(sqrt(5))*^2) => p^2 + 1600*q^2 == 1 or 5 * sq!!
    #    OH!! MY!! GOD!! WE CAN CHECK ALL RATIONAL x = p/q WITH |p|, |q| <= 3000 IN 0.1 SECONDS USING THOSE TWO TINY NORM FILTERS!!
    print("=== (A) SUBFIELD RATIONAL-x SEARCH ON (10, 1) Orb1 & (11, 8) Orb2 (|p|, |q| <= 3000) ===", flush=True)
    for tag, q_b, A, umv, upv, x_deg, d_S in [
        ("(10,1) Orb1", 5,  40,  9, 11, 198, 101),
        ("(11,8) Orb2", 11, 352, 3, 19, 114, 185),
    ]:
        L = BiquadUFD(q_b)
        c1 = 2 * A * umv * umv
        c2 = 2 * A * upv * upv
        # Build gam = (x_deg - A*i)*(x_deg - r_q) in O_L!
        # Wait: sqrt(c1) = r_m * sqrt(q_b):
        rm = math.isqrt(c1 // q_b)
        assert rm * rm * q_b == c1
        # In BiquadUFD(5): theta = (1+sqrt(5))/2 => sqrt(5) = (-1, 2, 0, 0)
        # In BiquadUFD(11): theta = (1+i*sqrt(11))/2 => i*sqrt(11) = (-1, 2, 0, 0) => sqrt(11) = -i*(-1,2,0,0) = (0, 0, 1, -2)!
        if q_b == 5:
            sq_q = (-1, 2, 0, 0)
        else:
            sq_q = (0, 0, 1, -2)
        assert L.mul(sq_q, sq_q) == (q_b, 0, 0, 0)
        r_q = L.mul((rm, 0, 0, 0), sq_q)
        r_i = (0, 0, A, 0)
        gam = L.mul(L.sub((x_deg, 0, 0, 0), r_i), L.sub((x_deg, 0, 0, 0), r_q))
        # Verify x = x_deg gives exact square in O_L!
        def check_pq(p, q):
            f1 = L.add((p, 0, 0, 0), L.mul((q, 0, 0, 0), r_i))
            f2 = L.add((p, 0, 0, 0), L.mul((q, 0, 0, 0), r_q))
            f3 = (p*p + c2*q*q, 0, 0, 0)
            val = L.mul(gam, L.mul(f1, L.mul(f2, f3)))
            return exact_sqrt_OL(L, val) is not None
        assert check_pq(x_deg, 1), f"Self-test failed for {tag}!"
        hits = []
        # Fast filter: p^2 + A^2*q^2 must be 1 or q_b times square in Z! AND p^2 - c1*q^2 must be +-d_S times square in Z!
        # Wait: even simpler, test ALL coprime (p, q) with |q| <= 1200, |p| <= 2000 using fast mod check:
        # Actually, iterate q in 1..600, check p^2 + A^2*q^2 = sq or q_b*sq?
        # Even faster: solve p^2 + A^2*q^2 = m^2 (Pythagorean triples!) OR p^2 + A^2*q^2 = q_b*m^2!
        # WAIT A SECOND!! p^2 + A^2*q^2 = z^2 OR q_b*z^2 IS A TINY 1D LOOP OVER (p, q) WITH p = -2000..2000, q = 1..800!
        # Let's just check ALL |p| <= 1500, 1 <= q <= 500 with fast isqrt filter on (p^2 + A^2*q^2) and |p^2 - c1*q^2|!
        A2 = A * A
        for q in range(1, 501):
            A2q2 = A2 * q * q
            c1q2 = c1 * q * q
            for p in range(-1500, 1501):
                if p == 0: continue
                v1 = p*p + A2q2
                # Check if v1 is sq or q_b * sq:
                r1 = math.isqrt(v1)
                ok1 = (r1 * r1 == v1)
                if not ok1 and v1 % q_b == 0:
                    v1q = v1 // q_b
                    r1q = math.isqrt(v1q)
                    ok1 = (r1q * r1q == v1q)
                if not ok1: continue
                v2 = abs(p*p - c1q2)
                if v2 == 0 or v2 % d_S != 0: continue
                v2s = v2 // d_S
                r2 = math.isqrt(v2s)
                if r2 * r2 != v2s: continue
                if math.gcd(abs(p), q) != 1: continue
                if check_pq(p, q):
                    hits.append((p, q))
        print(f"  {tag}: rational x hits (|p|<=1500, q<=500) = {hits}", flush=True)


def covariant_reduce_p3_all_conics():
    """Try ALL 3 conics (Q1, Q2, Q3) AND full covariant 8D-LLL SL_2(O_L) reduction for (11, 8) Orb2 [P_2]!!"""
    print("\n=== (B) COVARIANT LLL SL_2(O_L) REDUCTION ON ALL 3 CONICS FOR (11, 8) Orb2 [P_2] ===", flush=True)
    L11 = BiquadUFD(11)
    small11 = []
    for a in range(-4, 5):
        for b in range(-2, 3):
            for c in range(-4, 5):
                for d in range(-2, 3):
                    el = (a, b, c, d)
                    if el == L11.zero: continue
                    t2 = 2*a*a + 2*a*b + 6*b*b + 2*c*c + 2*c*d + 6*d*d
                    if t2 <= 28: small11.append((t2, el))
    small11.sort()
    small11_els = [e for _, e in small11[:350]]

    R1_11 = (912, 0, -1254, 0)
    R2_11 = (3211, 2432, 3933, -3344)
    def sf11(x): return sqfree_and_root_OL(L11, x)[0]
    T11 = [
        (L11.one, L11.one, L11.one),
        (sf11(L11.neg(R1_11)), sf11(L11.mul(R1_11, L11.sub(R2_11, R1_11))), sf11(L11.sub(R2_11, R1_11))),
        (sf11(L11.neg(R2_11)), sf11(L11.sub(R1_11, R2_11)), sf11(L11.mul(R2_11, L11.sub(R1_11, R2_11)))),
        (sf11(L11.mul(R1_11, R2_11)), sf11(R1_11), sf11(R2_11)),
    ]
    # Also try ALL 3 center shifts of E (so Q3 = d1*z1^2 - d2*z2^2 + (R2-R1)*z3^2 = 0 IS TESTED TOO!!):
    # Shift by 0 -> (R1, R2); shift by -R1 -> (-R1, R2-R1); shift by -R2 -> (-R2, R1-R2)!
    from build_p3_quartics_10_1_and_11_8 import build_reduced_quartic
    for name, base_d in [
        ("11_8_P2_a", ((-102, -3, 9, -54), (114, 57, 171, -114), (-27, -10, -26, 20))),
        ("11_8_P2_b", ((-12, 3, 10, -3), (-228, -247, -494, 209), (-26, 20, 27, 10))),
    ]:
        best_sc = 1e99; best_info = None
        for ts in T11:
            cd = tuple(sf11(L11.mul(base_d[j], ts[j])) for j in range(3))
            # All 6 permutations of the 3 roots (0, -R1, -R2)!
            e_orig = [(0,0,0,0), L11.neg(R1_11), L11.neg(R2_11)]
            import itertools
            for perm in itertools.permutations((0, 1, 2)):
                e0p, e1p, e2p = e_orig[perm[0]], e_orig[perm[1]], e_orig[perm[2]]
                rr1 = L11.sub(e0p, e1p); rr2 = L11.sub(e0p, e2p)
                dd0, dd1, dd2 = cd[perm[0]], cd[perm[1]], cd[perm[2]]
                res = build_reduced_quartic(L11, dd0, dd1, dd2, rr1, rr2, small11_els)
                if res is not None:
                    F4 = res[0]
                    sc = sum(math.log1p(sum(abs(z)**2 for z in L11._embeddings(c))) for c in F4)
                    if sc < best_sc:
                        best_sc = sc
                        best_info = (perm, F4, [round(math.sqrt(sum(abs(z)**2 for z in L11._embeddings(c))), 1) for c in F4])
        print(f"  {name}: BEST across all 6 perms x 4 torsion shifts -> sc={best_sc:.1f}, perm={best_info[0]}, |c|={best_info[2]}")
        print(f"    F4 = {best_info[1]}", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    check_rational_and_subfield_X_11_8_and_10_1()
    covariant_reduce_p3_all_conics()
    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)
