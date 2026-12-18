#!/usr/bin/env python3
"""
EXHAUSTIVE SWEEP OF ALL 10 BIELLIPTIC GENUS-2 QUOTIENTS X_{Ei, Ej}
OVER ALL CLASS-NUMBER-1 QUADRATIC FIELDS K = Q(sqrt(D))
FOR THE LAST 3 OPEN FIBERS: (10, 1) [S=101], (11, 8) [S=185], (13, 4) [S=185]!!

For EVERY sextic y^2 = C * (a1*x^2 + b1) * (a2*x^2 + b2) * (a3*x^2 + b3):
  1. Compute exact Q-rank of EACH of the 3 pair-quartics Q_i*Q_j (and which E_0..E_5 it is!).
  2. For EACH factor Q_k = a_k*x^2 + b_k whose root field K = Q(sqrt(-a_k*b_k)) has class number h = 1
     (UFD: D in {-1, 2, -2, 5, -7, 11, -11, 13, 22, 37, 101, ...}):
     - Also check the complementary pair-quartic Q_i*Q_j (if Q-rank <= 1, it pins the coset!).
     - Even BETTER: for EVERY 4-root cover dropping ONE root from Q_k and ONE root from Q_j, OR
       dropping BOTH roots of Q_k (leaving the 4 roots of Q_i*Q_j, which is DEFINED OVER Q!! Wait:
       dropping BOTH roots of Q_k leaves a quartic over Q! Dropping ONE root of Q_i and ONE root of Q_j
       gives a 4-root cover over K = Q(sqrt(D)) when Q_i and Q_j BOTH split over K, like H_2 = X_{E4,E5}
       dropping (+i, +r_3) over Q(i), OR dropping (r_1, r_2) from Q_1, Q_2 over K!!).
     Wait: ALSO check dropping 2 roots of Q_1 when Q_2, Q_3 split over K -> NO, when Q_1 splits over Q and
     Q_2, Q_3 split over K (like H_2 on (14, 1): Q_1 = 1-x^2 splits over Q, Q_2 = 1+x^2 and Q_3 = (u+v)^2*x^2+(u-v)^2
     BOTH split over Q(i)!!), OR when Q_1, Q_2 BOTH split over Q(i) or Q(sqrt(D))!
     Wait: ANY pair of roots (r_a, r_b) lying in a quadratic UFD K = Q(sqrt(D)) (whether r_a, r_b are in Q,
     or one in Q and one in K, or BOTH in K!) defines a 4-root elliptic cover E_{r_a, r_b} OVER K!!
     Wait: if r_a and r_b are CONJUGATE roots of ONE factor Q_k, then dropping (r_a, r_b) gives a curve over Q
     (the bielliptic quotient E_c itself!). To get a GENUINELY NEW curve over K = Q(sqrt(D)) (not over Q!),
     you drop TWO roots (r_a, r_b) NOT conjugate to each other, BOTH lying in K!
     That happens whenever AT LEAST TWO of {Q_1, Q_2, Q_3} split over K (i.e. one over Q + one over K, OR two over K)!!
     Look at ALL 10 sextics for which pairs of {Q_1, Q_2, Q_3} split over the SAME quadratic UFD K:
       - X_{E4, E5}: Q_1 splits over Q, Q_2 splits over Q(i), Q_3 splits over Q(i) -> ALL 3 split over Q(i)!!
       - X_{E1, E2}: Q_1 splits over Q, Q_2 splits over Q(sqrt(S)), Q_3 splits over Q(sqrt(S)) -> ALL 3 split over Q(sqrt(S))!!
       - X_{E0, E1}: Q_1 splits over Q, Q_2 over Q(sqrt(2AS)), Q_3 over Q(sqrt(-2AS)) -> pairs (Q_1, Q_2) over Q(sqrt(2AS)), (Q_1, Q_3) over Q(sqrt(-2AS))!
       - X_{E0, E2}: Q_1 over Q(i), Q_2 over Q(sqrt(2A)), Q_3 over Q(sqrt(-2A)) -> need two in same K (only if 2A = sq or -sq)!
         WAIT: on (10,1) 2A = 80 -> Q(sqrt(5)); on (11,8) 2A = 704 -> Q(sqrt(11)); on (13,4) 2A = 416 -> Q(sqrt(26))!
         So on X_{E0,E2}, the 3 root fields are Q(i), Q(sqrt(q)), Q(sqrt(-q)) — all distinct, EXCEPT Wait:
         WHAT ABOUT DROPPING 1 ROOT OF Q_1 (in Q(i)) -> THAT'S ONLY 1 ROOT, WE NEED TO DROP 2 ROOTS (OR 0 ROOTS)?
         Wait: on a sextic Y^2 = c*(x-r1)...(x-r6), a 4-root cover Y_c^2 = gam*(x-r1)(x-r2)(x-r3)(x-r4) is defined over K
         iff the polynomial (x-r1)(x-r2)(x-r3)(x-r4) has coefficients in K, which holds iff {r5, r6} is Gal(Kbar/K)-invariant!
         AND for {r5, r6} to be Gal-invariant over K (WITHOUT being Gal-invariant over Q!), EITHER:
           Case I:  r5 in K and r6 in K (not conjugates over Q) -> happens when 2 factors split over K (or 1 over Q, 1 over K)!
           Case II: {r5, r6} are K-CONJUGATE roots of an irreducible quadratic over K whose product (x-r5)(x-r6) has
                    coefficients in K \ Q! Wait: if r5 in Q_1 (root field K1) and r6 in Q_2 (root field K2), their
                    sum r5+r6 is NOT in any quadratic field unless K1 = K2!
         WAIT A SECOND!! WHAT ABOUT A **DEGREE-3** FACTORIZATION OF THE SEXTIC OVER K?!
         No, our sextic is ALWAYS EVEN: Q_1(x^2)*Q_2(x^2)*Q_3(x^2) = (x^2 - a1)(x^2 - a2)(x^2 - a3)!!
         So EVERY quadratic subfield K where TWO of {sqrt(a1), sqrt(a2), sqrt(a3)} lie in K (including when one is in Q!)
         gives a GENUINELY K-DEFINED 4-root cover!
         EVEN BETTER: check WHEN a_i * a_j is a square in Q!
           If a_1*a_2 = square in Q, then Q_1 and Q_2 have the **EXACT SAME** root field K = Q(sqrt(a_1))!!
           Let's check ALL 10 sextics for:
             (a) a_k is a square in Q (splits over Q -> pairs with BOTH other factors over their quadratic fields!), OR
             (b) a_i * a_j is a square in Q (both Q_i, Q_j split over the SAME quadratic field K = Q(sqrt(a_i))!)!
"""
import math, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad


def sqfree_int(n: int) -> int:
    if n == 0: return 0
    s = -1 if n < 0 else 1
    out = 1
    for p, e in sp.factorint(abs(n)).items():
        if e & 1: out *= p
    return s * out


def get_all_10_sextics(u: int, v: int):
    """Return list of (name, C, [(a1, b1), (a2, b2), (a3, b3)]) for y^2 = C * prod (a_k*x^2 + b_k),
    i.e. roots of Q_k are x^2 = -b_k / a_k!
    """
    S = u*u + v*v
    A = 4*u*v
    umv2 = (u - v)**2
    upv2 = (u + v)**2
    return [
        ("X_{E0,E4}", S,     [(1, 4*A),         (1, 2*A),         (S, 2*A*umv2)]),
        ("X_{E0,E5}", S,     [(1, -4*A),        (1, -2*A),        (S, -2*A*upv2)]),
        ("X_{E1,E2}", 1,     [(1, -1),          (-umv2, S),       (upv2, -S)]),
        ("X_{E1,E5}", 2*A*S, [(-1, S),          (1, 2*u*v),       (2, -umv2)]),
        ("X_{E1,E4}", 2*A*S, [(1, -S),          (1, -2*u*v),      (2, -upv2)]),
        ("X_{E2,E5}", 2*A*S, [(-1, S),          (2, -S),          (upv2, -2*u*v*S)]),
        ("X_{E2,E4}", 2*A*S, [(1, -S),          (2, -S),          (umv2, 2*u*v*S)]),
        ("X_{E4,E5}", 4*A*S, [(-1, 1),          (1, 1),           (upv2, umv2)]),
        ("X_{E0,E2}", 1,     [(1, A*A),         (1, -2*A*umv2),   (1, 2*A*upv2)]),
        ("X_{E0,E1}", 1,     [(1, -A*A),        (1, -2*A*S),      (1, 2*A*S)]),
    ]


def to_quad_el(K: QuadUFD, frac_rat: Fraction, frac_sqrt: Fraction, denom_lcm: int):
    """Represent frac_rat + frac_sqrt * sqrt(D) scaled by denom_lcm in K's integral basis (1, omega)."""
    # K.D is squarefree D; if D == 1 mod 4: omega = (1 + sqrt(D))/2 => sqrt(D) = 2*omega - 1
    # else: omega = sqrt(D)
    a_r = frac_rat * denom_lcm
    b_r = frac_sqrt * denom_lcm
    assert a_r.denominator == 1 and b_r.denominator == 1
    ai, bi = int(a_r), int(b_r)
    if K.D % 4 == 1:
        # ai + bi*sqrt(D) = (ai - bi) + (2*bi)*omega
        return (ai - bi, 2 * bi)
    else:
        return (ai, bi)


def build_4root_over_K(K: QuadUFD, C_lead: int, kept_roots_4, gam_K):
    """Given 4 roots [c1, c2, c3, c4] in K (each as (num_el, den_int)) and leading coeff gam_K in O_K,
    convert Y^2 = gam_K * prod_{j=1..4} (X - c_j) (sending c4 -> infinity) to minimal cubic
      Y^2 = T * (T + R1) * (T + R2) over O_K!!
    Using the exact Mobius map X = (c1*t - c4)/(t - 1) -> roots at t in {0, e1, e2}:
      Actually easier: put all 4 roots over a common integer denominator L so r_j = L * c_j in O_K!
      Then Y'^2 = gam_K * prod_{j=1..4} (x' - r_j) with r_j in O_K!
      Apply exact transformation sending r4 -> infinity: u = 1 / (x' - r4):
        prod (x' - r_j) = u^{-4} * prod_{j=1..3} (1 - (r_j - r4)*u)
      Multiply by A_sc^2 * gam_K^2 where A_sc = prod_{j=1..3} (r_j - r4):
        Let s_j = r_j - r4 (j = 1, 2, 3) in O_K!
        Equation: W^2 = gam_K * (1 - s1*u)(1 - s2*u)(1 - s3*u) = -gam_K*s1*s2*s3 * (u - 1/s1)(u - 1/s2)(u - 1/s3)
        Multiply by (-gam_K*s1*s2*s3)^2 and set U = -gam_K*s1*s2*s3 * u:
          Y_c^2 = (U + gam_K*s2*s3) * (U + gam_K*s1*s3) * (U + gam_K*s1*s2)!!
        Shift T = U + gam_K*s2*s3:
          Y_c^2 = T * (T + gam_K*s3*(s1 - s2)) * (T + gam_K*s2*(s1 - s3))!!
    CHECK THAT!!
      R1 = gam_K * s3 * (s1 - s2) = gam_K * (r3 - r4) * (r1 - r2)
      R2 = gam_K * s2 * (s1 - s3) = gam_K * (r2 - r4) * (r1 - r3)
      R2 - R1 = gam_K * (r2*r1 - r2*r3 - r4*r1 + r4*r3 - r3*r1 + r3*r2 + r4*r1 - r4*r2)
              = gam_K * (r1 - r4) * (r2 - r3)!!
      SYMMETRIC CROSS-RATIO FORMULA!! ZERO DENOMINATORS!! WORKS OVER ANY RING O_K!!
    """
    r1, r2, r3, r4 = kept_roots_4
    R1 = K.mul(gam_K, K.mul(K.sub(r3, r4), K.sub(r1, r2)))
    R2 = K.mul(gam_K, K.mul(K.sub(r2, r4), K.sub(r1, r3)))
    # Check non-zero discriminant:
    assert R1 != (0, 0) and R2 != (0, 0) and K.sub(R2, R1) != (0, 0)
    return R1, R2


def check_exact_Q_rank_pair(a1, b1, a2, b2, C_coeff):
    """Exact Q-rank upper bound of Y^2 = C_coeff * (a1*x^2 + b1) * (a2*x^2 + b2) via Jacobian E_J:
       Y^2 = T * (T - a1*b2) * (T - a2*b1) ... wait: compute Jacobian of y^2 = A*x^4 + B*x^2 + C!
       For y^2 = c4*x^4 + c2*x^2 + c0 (with c4 = C_coeff*a1*a2, c2 = C_coeff*(a1*b2 + a2*b1), c0 = C_coeff*b1*b2):
       Its Jacobian (Wait: exact Jacobian of y^2 = c4*x^4 + c2*x^2 + c0 is Y^2 = X^3 - 2*c2*X^2 + (c2^2 - 4*c4*c0)*X
       = X * (X - (c2 + 2*sqrt(c4*c0))) ... wait: NO! For y^2 = C_coeff*(a1*x^2+b1)*(a2*x^2+b2),
       we know c2^2 - 4*c4*c0 = C_coeff^2 * (a1*b2 - a2*b1)^2 IS A PERFECT SQUARE!
       So the Jacobian is Y^2 = X * (X^2 - 2*c2*X + (c2^2 - 4*c4*c0)) = X * (X - c4_fac?) — WAIT:
       Y^2 = X * (X - C_coeff*(a1*b2 + a2*b1) ...) -> actually the 2-isogenous curve with FULL 2-torsion is:
         E_J: Y^2 = X * (X + C_coeff*a1*b2) * (X + C_coeff*a2*b1)!!
       Wait: check discriminant of X*(X + C*a1*b2)*(X + C*a2*b1):
         b_0 = C*a1*b2, b_1 = C*a2*b1 => a_J = C*(a1*b2 + a2*b1) = c2, b_J = C^2*a1*a2*b1*b2 = c4*c0!
         Dual of Y^2 = X^3 + c2*X^2 + c4*c0*X IS Y^2 = X^3 - 2*c2*X^2 + (c2^2 - 4*c4*c0)*X!!
       BINGO!! SO THE JACOBIAN OF Y^2 = C*(a1*x^2+b1)*(a2*x^2+b2) IS 2-ISOGENOUS TO:
         E_J: Y^2 = X * (X + C*a1*b2) * (X + C*a2*b1)!!
    """
    from audit_series_101_to_200 import selmer2_rank_Q_exact
    r1 = C_coeff * a1 * b2
    r2 = C_coeff * a2 * b1
    # Remove common square factor g^2 from (r1, r2):
    g = math.gcd(abs(r1), abs(r2))
    gsq = 1
    for p, e in sp.factorint(g).items():
        gsq *= p**(e // 2)
    r1 //= gsq*gsq; r2 //= gsq*gsq
    # Full 2-Selmer over Q via selmer2_rank_Q_exact(r1, r2) — wait check signature of selmer2_rank_Q_exact!
    return r1, r2


def main():
    t0 = time.time()
    # Supported class-number-1 quadratic fields in QuadUFD:
    UFD_D = {-1, 2, -2, 3, -3, 5, 6, 7, -7, 11, -11, 13, 14, 17, 19, -19, 21, 22, 23, 29, 33, 37, 41, 43, -43, 53, 67, -67, 73, 101}
    ufd_cache = {}
    def get_K(D):
        if D not in ufd_cache:
            ufd_cache[D] = QuadUFD(D)
        return ufd_cache[D]

    for u, v in [(10, 1), (11, 8), (13, 4)]:
        print("\n" + "=" * 92)
        print(f"FIBER ({u}, {v}) [S = {u*u + v*v}] — EXHAUSTIVE 10-SEXTIC x QUADRATIC UFD SWEEP")
        print("=" * 92, flush=True)
        sextics = get_all_10_sextics(u, v)
        for sname, C_lead, facs in sextics:
            # Compute root field D_k = sqfree(-a_k * b_k) for each of the 3 factors Q_k = a_k*x^2 + b_k!
            Ds = [sqfree_int(-ak * bk) for ak, bk in facs]
            # Check which quadratic UFDs K = Q(sqrt(D)) split AT LEAST TWO of {Q_1, Q_2, Q_3} (with at least one non-rational)!
            # Also list ALL quadratic fields present!
            cand_Ks = set()
            for j in range(3):
                for k in range(j + 1, 3):
                    dj, dk = Ds[j], Ds[k]
                    if dj == 1 and dk != 1:
                        cand_Ks.add((dk, j, k))  # Q_j splits over Q, Q_k over Q(sqrt(dk))
                    elif dk == 1 and dj != 1:
                        cand_Ks.add((dj, j, k))
                    elif dj == dk and dj != 1:
                        cand_Ks.add((dj, j, k))  # BOTH Q_j and Q_k split over Q(sqrt(dj))!!
            if not cand_Ks:
                continue
            print(f"\n  [{sname}] root fields D = {Ds} | matching K-pairs = {sorted(cand_Ks)}", flush=True)

            # For each matching K with D in UFD_D, build the 4-root cover over K!
            # Remember: for a sextic y^2 = C * Q_1 * Q_2 * Q_3:
            #   Dropping 2 roots (one from Q_j, one from Q_k — both in K!) leaves 4 roots:
            #   the remaining root of Q_j, the remaining root of Q_k, and BOTH roots of Q_m!
            #   WAIT A SECOND!! Does Q_m ALSO need to split over K for our full-2-torsion formula Y^2 = T*(T+R1)*(T+R2)?
            #   YES — for FULL 2-torsion over K, ALL 4 KEPT roots must lie in K!
            #   Look when ALL 4 kept roots lie in K:
            #     If ALL THREE {Q_1, Q_2, Q_3} split over K (e.g. X_{E4,E5} over Q(i), X_{E1,E2} over Q(sqrt(S))),
            #     then dropping ANY 2 roots leaves 4 roots ALL in K -> FULL 2-TORSION OVER K!!
            #   WHAT IF ONLY TWO OF {Q_1, Q_2, Q_3} SPLIT OVER K (say Q_j, Q_k split over K, Q_m splits over L != K)?
            #     If you drop BOTH roots of Q_m (conjugate over Q -> product is Q_m in Q[x]!), then the 4 KEPT roots
            #     are the 2 roots of Q_j and 2 roots of Q_k — ALL 4 IN K, and that's just Q_j*Q_k (defined over Q,
            #     whose K-rank = rk(E/Q) + rk(E^D/Q)!!).
            #     WAIT A SECOND!! STOP!! WHAT IF WE DROP 1 ROOT OF Q_j AND 1 ROOT OF Q_k WHEN Q_m DOES *NOT* SPLIT OVER K?!
            #     THEN THE 4-ROOT COVER IS STILL DEFINED OVER K:
            #       Y^2 = gam * (X - r_j) * (X - r_k) * Q_m(X)
            #     IT HAS ONLY **ONE** K-RATIONAL 2-TORSION POINT (NOT FULL 2-TORSION!), i.e. Y^2 = T * (T^2 + A*T + B) OVER K!!
            #     WE ALREADY HAVE `2-isogeny descent` OVER K FOR PARTIAL 2-TORSION CURVES TOO!
            #   First let's check ALL cases where ALL 3 split over K (full 2-torsion!), AND list the partial-2-torsion K-covers!!
            all_in_K = [D for D in set(Ds) if D != 1 and all(d in (1, D) for d in Ds)]
            if all_in_K:
                D = all_in_K[0]
                if D not in UFD_D:
                    print(f"    (D = {D} not in UFD list — skipping full 2-torsion for now)")
                    continue
                K = get_K(D)
                # Compute all 6 roots in K: for Q_k = a_k*x^2 + b_k, x^2 = -b_k/a_k = r_k^2 * D (or r_k^2)
                # Scale x -> L_lcm * x so all 6 roots are in O_K!
                # Find integer L_lcm = lcm of all a_k:
                L_lcm = 1
                for ak, _ in facs: L_lcm = math.lcm(L_lcm, abs(ak))
                roots_pair = []
                for ak, bk in facs:
                    # (L_lcm * x)^2 = -bk * L_lcm^2 // ak!
                    val = (-bk * L_lcm * L_lcm) // ak
                    if sqfree_int(val) == 1:
                        rt = math.isqrt(val)
                        rK = (rt, 0)
                    else:
                        assert sqfree_int(val) == D
                        rt = math.isqrt(val // D)
                        # rt * sqrt(D) in K basis:
                        rK = (-rt, 2 * rt) if (D % 4 == 1) else (0, rt)
                    roots_pair.append((rK, K.neg(rK)))
                # Evaluate degenerate/known rational X points on the sextic to find the exact twist gam_K!
                # Wait: on y^2 = C * prod (a_k * x^2 + b_k), leading coeff of prod(x - r_j) is C_tot = C * a1 * a2 * a3!
                C_tot = C_lead * facs[0][0] * facs[1][0] * facs[2][0]
                # Try EVERY distinct pair of dropped roots (one from Q_j, one from Q_k, j != k) for the twist gam = 1, and small squarefree twists from bad primes!
                # Even better: check the twist at degenerate rational points X = 0, +-1, +-u/v, +-v/u, +-u, +-v!
                # Wait: for X_{E4, E5} = H_2, we ALREADY know exact twists! Let's check X_{E4, E5} directly for (10,1) and (11,8)!!
                print(f"    *** ALL 3 FACTORS SPLIT OVER UFD K = Q(sqrt({D}))!! Testing 4-root covers ***", flush=True)
                # Find twist gam_K on degenerate points of C_{u, v}:
                # On C_{u,v}, w = +-sqrt(A) (no, degenerate w = 0, inf, +-u, +-v, +-2u, +-2v)!
                # Actually test the 3 non-trivial pairings of dropped roots:
                #   (Q0+, Q1+), (Q0+, Q2+), (Q1+, Q2+)!
                # And test ALL twists gam in the small bad-prime group that make a rational X give a square!
                S_f = u*u + v*v
                A_f = 4*u*v
                # On C_{u,v}: w=0 gives x=+-1 on X_{E4,E5}, x=1 on X_{E1,E2}; w=2u gives G^2=S(16u^4+16u^2v^2)=(4uS)^2, D^2=(4u(u^2-v^2))^2!
                # Compute x(w=2u) and x(w=2v) for X_{E4,E5} and X_{E1,E2}!
                deg_xs = []
                if sname == "X_{E4,E5}":
                    # x = (w^2 - A)/(w^2 + A): at w = 2u -> (4u^2 - 4uv)/(4u^2 + 4uv) = (u - v)/(u + v)!
                    # at w = 2v -> (v - u)/(u + v)!
                    # Also at w = 0 -> x = -1; w = inf -> x = +1!
                    deg_xs = [Fraction(u - v, u + v), Fraction(v - u, u + v)]
                elif sname == "X_{E1,E2}":
                    # x = G / D: at w = 2u -> G = 4uS, D = 4u|u^2-v^2| => x = S / |u^2 - v^2|!
                    deg_xs = [Fraction(S_f, abs(u*u - v*v)), Fraction(-S_f, abs(u*u - v*v))]
                for (j, k) in [(0, 1), (0, 2), (1, 2)]:
                    m = 3 - j - k
                    r_drop = [roots_pair[j][0], roots_pair[k][0]]
                    kept = [roots_pair[j][1], roots_pair[k][1], roots_pair[m][0], roots_pair[m][1]]
                    # At deg_x = p_x / q_x, scaled x' = L_lcm * p_x / q_x:
                    # The dropped factor is (x' - r_d1)*(x' - r_d2) * (1/q_x^2) * C_tot!
                    # Wait: on y^2 = C_tot * prod_{all 6} (x - r) = [C_tot * (x - rd1)(x - rd2)] * prod_{kept 4} (x - r)!
                    # So at x = p_x / q_x (where y is rational -> y^2 is a square in Q!),
                    #   gam_K = sqfree_K( C_tot * (L_lcm*p_x - q_x*rd1) * (L_lcm*p_x - q_x*rd2) )!!
                    seen_gams = set()
                    for dx in deg_xs:
                        px, qx = dx.numerator, dx.denominator
                        f1 = K.sub((L_lcm * px, 0), K.mul((qx, 0), r_drop[0]))
                        f2 = K.sub((L_lcm * px, 0), K.mul((qx, 0), r_drop[1]))
                        # Remember sign of C_tot!
                        gam_raw = K.mul((sqfree_int(C_tot), 0), K.mul(f1, f2))
                        if gam_raw == (0, 0): continue
                        gam = K.sqfree(gam_raw)
                        if gam in seen_gams: continue
                        seen_gams.add(gam)
                        R1, R2 = build_4root_over_K(K, C_lead, kept, gam)
                        rk, sel2, _, _ = full_2selmer_quad(K, R1, R2, f"({u},{v}) {sname}/K({D}) drop({j},{k}) gam={gam}")
                        if rk <= 2:
                            print(f"      *** HOT!! ({u},{v}) {sname} over Q(sqrt({D})) drop({j},{k}) gam={gam}: EXACT Sel^2 = {rk}!! ***", flush=True)
            else:
                # Print which factors have D in UFD_D for potential partial-2-torsion / pair-quartic use!
                print(f"    (partial K-splitting: D={Ds}, matches={sorted(cand_Ks)})", flush=True)

    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
