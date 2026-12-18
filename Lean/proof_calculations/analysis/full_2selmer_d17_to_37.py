#!/usr/bin/env python3
"""
Exact FULL 2-Selmer descent over Q(i) on full-2-torsion curves Y^2 = (X - e1)(X - e2)(X - e3),
plus point search & full 2-descent on E1(u,v)/Q and E2(u,v)/Q for the 5 fundamental fibers:
  (4,1) [d=17], (5,1) [d=26], (5,2) [d=29], (5,3) [d=34], (6,1) [d=37].
"""
import math
from fractions import Fraction
import sympy as sp
import sys
sys.path.insert(0, "analysis")

from deep_descent_d5_10_13 import (
    gmul, gconj, gnorm, gadd, gsub, gdivmod, gval,
    gaussian_prime_factors, is_gaussian_local_square
)
from verify_Qi_descent_and_chabauty import q_sqrt_gauss
from rigorous_closure_2_1_3_1_3_2 import two_isogeny_descent_Qi_exact
from explore_d17_to_37 import sqfree_gauss


def three_center_isogeny_ub_Qi(r1, r2, label=""):
    """
    On E: Y^2 = X*(X + r1)*(X + r2) over Q(i), run exact 2-isogeny descent at ALL THREE
    2-torsion centers:
      Center 0: e = 0   -> Y^2 = X*(X + r1)*(X + r2)
      Center 1: e = -r1 -> Y^2 = U*(U - r1)*(U + r2 - r1)
      Center 2: e = -r2 -> Y^2 = V*(V - r2)*(V + r1 - r2)
    Each gives an independent exact upper bound on rank_Q(i)(E)!
    Also intersect the 3 Selmer images (b1, b2) in Q(i)*/sq x Q(i)*/sq (full 2-Selmer bound)!
    """
    centers = [
        ("0",   r1, r2),
        ("-r1", (-r1[0], -r1[1]), gsub(r2, r1)),
        ("-r2", (-r2[0], -r2[1]), gsub(r1, r2)),
    ]
    ubs = []
    S1s = []
    for cname, s1, s2 in centers:
        a = gadd(s1, s2)
        b = gmul(s1, s2)
        des = two_isogeny_descent_Qi_exact(a, b, f"{label}@{cname}")
        ubs.append(des["rank_ub"])
        S1s.append(des["S1"])

    # Compute exact full 2-Selmer intersection bound!
    # Wait: S1[0] gives possible square-classes of b1 = X (mod sq)
    #       S1[1] gives possible square-classes of b2 = X + r1 (mod sq)
    #       S1[2] gives possible square-classes of b3 = X + r2 (mod sq)
    # Every element of full Sel^(2)(E/Q(i)) is a triple (b1, b2, b3) in S1[0] x S1[1] x S1[2]
    # with b1 * b2 * b3 in Q(i)*^2 AND locally solvable everywhere as the intersection of TWO quadrics:
    #   b1*z1^2 - b2*z2^2 = -r1*z0^2
    #   b1*z1^2 - b3*z3^2 = -r2*z0^2
    # Even BEFORE testing the joint pair-of-quadrics (just enforcing b1*b2*b3 = sq),
    # the size of {(b1, b2) in S1[0] x S1[1] : b1*b2 in S1[2] (mod sq)} already gives a HUGE sharp bound
    # on #Sel^(2)(E/Q(i))!
    # Let's check exact Hilbert-symbol / conic solvability on EACH individual conic too:
    #   (1) b1*z1^2 - b2*z2^2 = -r1*z0^2  <=>  b1*b2*w^2 + r1*b1*z0^2 = ... wait:
    #   Multiply by b1: (b1*z1)^2 - (b1*b2)*z2^2 = (-r1*b1)*z0^2 => Hilbert symbol (b1*b2, -r1*b1)_pi == +1!
    #   (2) b1*z1^2 - b3*z3^2 = -r2*z0^2 => Hilbert symbol (b1*b3, -r2*b1)_pi == +1!
    #   (3) b2*z2^2 - b3*z3^2 = (r1-r2)*z0^2 => Hilbert symbol (b2*b3, (r1-r2)*b2)_pi == +1!

    def canon_sq(z):
        return sqfree_gauss(z)

    s0 = set(canon_sq(x) for x in S1s[0])
    s1 = set(canon_sq(x) for x in S1s[1])
    s2 = set(canon_sq(x) for x in S1s[2])

    # Collect bad primes for conic checks
    disc_prod = 2 * gnorm(r1) * gnorm(r2) * gnorm(gsub(r1, r2))
    bad_gp = [pi for pi in gaussian_prime_factors(disc_prod)]

    def hilbert_Qi_is_plus1(A, B, pi):
        """Exact local solvability of A*x^2 + B*y^2 = z^2 in Q(i)_pi (using exact valuation + finite lifting)."""
        # Quick checks: if A or B or A+B is local square -> True
        if is_gaussian_local_square(A, pi) or is_gaussian_local_square(B, pi):
            return True
        if gadd(A, B) != (0, 0) and is_gaussian_local_square(gadd(A, B), pi):
            return True
        # Reduce valuations modulo 2 by dividing out pi^2
        pi2 = gmul(pi, pi)
        va, _ = gval(A, pi)
        vb, _ = gval(B, pi)
        while va >= 2:
            A = gdivmod(A, pi2); va -= 2
        while vb >= 2:
            B = gdivmod(B, pi2); vb -= 2
        if is_gaussian_local_square(A, pi) or is_gaussian_local_square(B, pi):
            return True
        np_ = gnorm(pi)
        if np_ != 2:
            # Odd Gaussian prime pi!
            # Standard local Hilbert symbol over odd local field K_pi:
            #   If va = vb = 0: ALWAYS +1!
            #   If va = 1, vb = 0: +1 iff B is a square mod pi!
            #   If va = 0, vb = 1: +1 iff A is a square mod pi!
            #   If va = 1, vb = 1: +1 iff -A*B / pi^2 is a square mod pi!
            if va == 0 and vb == 0:
                return True
            if va == 1 and vb == 0:
                return is_gaussian_local_square(B, pi)
            if va == 0 and vb == 1:
                return is_gaussian_local_square(A, pi)
            # va == 1 and vb == 1
            ab = gdivmod(gmul(A, B), pi2)
            return is_gaussian_local_square((-ab[0], -ab[1]), pi)
        else:
            # Dyadic prime pi = 1+i in Q(i), ramified of degree 2 over Q_2 (residue field F_2).
            # Check exact solvability of A*x^2 + B*y^2 = z^2 mod (1+i)^9 = (16+16i) (Hensel radius for dyadic quadratic form is 2*v_pi(2)+1 = 5; mod pi^7=8*(1+i) is already exact!).
            # Even better: test all (x, y, z) mod pi^6 with at least one unit (x or y or z odd) via exact mod-16 check!
            # Wait: 2 = -i*(1+i)^2, so (1+i)^6 = -8i, (1+i)^8 = 16!
            # For A*x^2 + B*y^2 = z^2 over Z[i]_{(1+i)}, by Hensel's lemma on f(z) = z^2 - (Ax^2+By^2),
            # a solution mod pi^5 = 4(1+i) with odd z lifts to Z[i]_{(1+i)}!
            # Let's test mod 8 (i.e. pi^6, 64 residues for each of x, y) -> instantaneous (4096 pairs)!
            # Actually only need to test u = (A*x^2 + B*y^2) being a local square at pi=(1,1) for x,y in Z[i]/8Z[i] with not both divisible by (1+i)!
            # Better: divide by unit so x=1 or y=1!
            # Branch 1: x = 1, y in Z[i]/8Z[i]
            for yr in range(8):
                for yi in range(8):
                    y = (yr, yi)
                    val = gadd(A, gmul(B, gmul(y, y)))
                    if val == (0, 0) or is_gaussian_local_square(val, pi):
                        return True
            # Branch 2: y = 1, x in (1+i)*Z[i]/8Z[i]
            for xr in range(8):
                for xi in range(8):
                    if (xr + xi) % 2 != 0:
                        continue
                    x = (xr, xi)
                    val = gadd(gmul(A, gmul(x, x)), B)
                    if val == (0, 0) or is_gaussian_local_square(val, pi):
                        return True
            return False

    joint = []
    for b1 in s0:
        for b2 in s1:
            b3 = canon_sq(gmul(b1, b2))
            if b3 not in s2:
                continue
            # Test all 3 pairwise conics at every bad prime!
            ok = True
            c1A, c1B = gmul(b1, b2), gmul((-r1[0], -r1[1]), b1)
            c2A, c2B = gmul(b1, b3), gmul((-r2[0], -r2[1]), b1)
            c3A, c3B = gmul(b2, b3), gmul(gsub(r1, r2), b2)
            for pi in bad_gp:
                if not (hilbert_Qi_is_plus1(c1A, c1B, pi) and
                        hilbert_Qi_is_plus1(c2A, c2B, pi) and
                        hilbert_Qi_is_plus1(c3A, c3B, pi)):
                    ok = False
                    break
            if ok:
                joint.append((b1, b2, b3))

    # Note: #joint is an UPPER BOUND on #Sel^(2)(E/Q(i)) (since every element of Sel^(2) must pass all 3 conics and all 3 2-isogenies!)
    # Check it's a power of 2 (or take floor(log2) - 2 since Sel^(2) is an F2-vector space containing E[2] of size 4)
    full2_ub = int(math.floor(math.log2(len(joint)))) - 2 if len(joint) >= 4 else 0
    return {"ubs": ubs, "min_isog_ub": min(ubs), "joint_size": len(joint), "full2_ub": full2_ub, "joint": joint}


def search_extra_points_E1_E2(u, v, max_num=4000, max_den=80):
    """Quick rational-point search on E1(u,v)/Q and E2(u,v)/Q to detect genuine rank >= 2."""
    S = u * u + v * v
    B = (4 * S * u * v) ** 2
    A2 = -16 * u * u * v * v
    # Search X = d * p^2 / q^2 for d dividing 2*S*u*v (actually squarefree part of divisors of 4*S*u*v)
    divs = set()
    n = 2 * S * u * v
    for k in range(1, int(math.isqrt(n)) + 1):
        if n % k == 0:
            divs.add(k)
            divs.add(n // k)
    sf_divs = sorted(set(int(sp.core.numbers.igcd(d, d)) and math.prod(p for p, e in sp.factorint(d).items() if e % 2 == 1) for d in divs))
    e1_classes = set()
    e2_classes = set()
    e1_pts = []
    e2_pts = []
    for d in sf_divs:
        for p in range(1, 120):
            for q in range(1, 40):
                if math.gcd(p, q) != 1:
                    continue
                # X = d * p^2 / q^2 -> multiply rhs by q^6:
                # Y_scaled^2 = d*p^2 * (d^2*p^4 + A*d*p^2*q^2 + B*q^4)
                p2, q2 = p * p, q * q
                dp2 = d * p2
                val1 = dp2 * (dp2 * dp2 + B * q2 * q2)
                r1 = math.isqrt(val1)
                if r1 * r1 == val1 and d not in e1_classes:
                    e1_classes.add(d)
                    e1_pts.append((d, Fraction(dp2, q2)))
                val2 = dp2 * (dp2 * dp2 + A2 * dp2 * q2 + B * q2 * q2)
                if val2 > 0:
                    r2 = math.isqrt(val2)
                    if r2 * r2 == val2 and d not in e2_classes:
                        e2_classes.add(d)
                        e2_pts.append((d, Fraction(dp2, q2)))
    return e1_pts, e2_pts


FIBERS = [
    (4, 1, 17),
    (5, 1, 26),
    (5, 2, 29),
    (5, 3, 34),
    (6, 1, 37),
]

for u, v, d in FIBERS:
    S = u * u + v * v
    alpha = (u, v)
    alpha_bar = (u, -v)
    alpha2 = gmul(alpha, alpha)
    alpha_bar2 = gmul(alpha_bar, alpha_bar)

    def L1(x): return gmul(alpha, (x, 4 * u * v))
    def L2(x): return gsub(gmul(alpha, (x, 0)), gmul((0, 4 * u * v), alpha_bar))

    print("\n" + "=" * 82)
    print(f"FULL 2-SELMER AUDIT: FIBER (u, v) = ({u}, {v}) [d = {d}]")
    print("=" * 82)

    e1_pts, e2_pts = search_extra_points_E1_E2(u, v)
    print(f"  Small-height rational point X-classes on E1({u},{v})/Q: {[(c, str(x)) for c, x in e1_pts]}")
    print(f"  Small-height rational point X-classes on E2({u},{v})/Q: {[(c, str(x)) for c, x in e2_pts]}")

    # Check FULL 2-Selmer over Q(i) on E1 and E2 themselves (gives upper bound on rank_Q(E) + rank_Q(E^-1)!)
    resE1_Qi = three_center_isogeny_ub_Qi((0, 4 * S * u * v), (0, -4 * S * u * v), f"E1({u},{v})")
    e2r1 = gmul((0, -4 * u * v), alpha_bar2)
    e2r2 = gmul((0, 4 * u * v), alpha2)
    resE2_Qi = three_center_isogeny_ub_Qi(e2r1, e2r2, f"E2({u},{v})")
    print(f"  E1({u},{v})/Q(i) full 2-Selmer: 3-center UBs={resE1_Qi['ubs']}, |joint|={resE1_Qi['joint_size']} => rank_Q(i) <= {resE1_Qi['full2_ub']}")
    print(f"  E2({u},{v})/Q(i) full 2-Selmer: 3-center UBs={resE2_Qi['ubs']}, |joint|={resE2_Qi['joint_size']} => rank_Q(i) <= {resE2_Qi['full2_ub']}")

    # Now check ALL 4 degenerate twist combinations on E_A and E_B with FULL 2-Selmer!
    d1_u = sqfree_gauss(L1(4 * u * u))
    d1_v = sqfree_gauss(L1(4 * v * v))
    d2_u = sqfree_gauss(L2(4 * u * u))
    d2_v = sqfree_gauss(L2(4 * v * v))
    combos = [("2u,2u", d1_u, d2_u), ("2v,2v", d1_v, d2_v), ("2u,2v", d1_u, d2_v), ("2v,2u", d1_v, d2_u)]
    for tag, dd1, dd2 in combos:
        dA = sqfree_gauss(gmul(dd1, dd2))
        dB = sqfree_gauss(gmul(dd1, gconj(dd2)))
        r1A = gmul((0, u * v), gmul(dA, alpha2))
        r2A = gmul((0, -u * v * S), dA)
        resA = three_center_isogeny_ub_Qi(r1A, r2A, f"EA({dA})")

        r1B = gmul((0, u * v * S), gmul(dB, alpha_bar2))
        r2B = gmul((0, u * v * S * S), dB)
        resB = three_center_isogeny_ub_Qi(r1B, r2B, f"EB({dB})")

        print(f"    [{tag}] dA={str(dA):10s}: 3-isog={resA['ubs']} |joint|={resA['joint_size']:2d} => full2 UB={resA['full2_ub']}  ||  "
              f"dB={str(dB):10s}: 3-isog={resB['ubs']} |joint|={resB['joint_size']:2d} => full2 UB={resB['full2_ub']}")
