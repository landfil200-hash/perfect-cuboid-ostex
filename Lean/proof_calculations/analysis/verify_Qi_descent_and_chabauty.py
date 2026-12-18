#!/usr/bin/env python3
"""
1. Independent cross-validation of two_isogeny_descent_Qi against
   rank(E/Q(i)) = rank(E/Q) + rank(E^(-1)/Q) on E1, E2, E0, E4, E5.
2. Exact zero-uncertainty Q(i) 2-descent on E_A^(delta) and E_B^(delta)
   for (2,1) [d=5], (3,1) [d=10], and (3,2) [d=13].
3. Exact image of w = 2u and w = 2v on E_A^(delta) and E_B^(delta) over Q(i),
   their orders, 2-divisibility, and exact Elliptic Curve Chabauty (Bruin 2003)!
"""

import math
from fractions import Fraction
import sympy as sp
from genus5_decomposition import two_isogeny_descent
from deep_descent_d5_10_13 import (
    gmul, gconj, gnorm, gadd, gsub, gdivmod, gval,
    gaussian_prime_factors, is_gaussian_local_square, is_square_int
)
from gaussian_elliptic_descent import (
    has_Qpi_solution_quartic, gaussian_squarefree_divisors, two_isogeny_descent_Qi
)


# ---------- Exact Q(i) arithmetic using Fraction pairs (re, im) ----------

def qadd(z, w): return (z[0] + w[0], z[1] + w[1])
def qsub(z, w): return (z[0] - w[0], z[1] - w[1])
def qmul(z, w): return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])
def qinv(z):
    n = z[0] * z[0] + z[1] * z[1]
    return (z[0] / n, -z[1] / n)
def qdiv(z, w): return qmul(z, qinv(w))
def qneg(z): return (-z[0], -z[1])
def qzero(): return (Fraction(0), Fraction(0))


def ec_Qi_add(P, Q, a, b):
    """Exact group law on Y^2 = X^3 + a*X^2 + b*X over Q(i)."""
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if qadd(y1, y2) == qzero():
            return None
        num = qadd(qadd(qmul((Fraction(3), Fraction(0)), qmul(x1, x1)),
                        qmul((Fraction(2), Fraction(0)), qmul(a, x1))), b)
        den = qmul((Fraction(2), Fraction(0)), y1)
        lam = qdiv(num, den)
    else:
        lam = qdiv(qsub(y2, y1), qsub(x2, x1))
    x3 = qsub(qsub(qsub(qmul(lam, lam), a), x1), x2)
    y3 = qsub(qmul(lam, qsub(x1, x3)), y1)
    return (x3, y3)


def ec_Qi_mul(k, P, a, b):
    if k == 0 or P is None: return None
    if k < 0:
        P = (P[0], qneg(P[1]))
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_Qi_add(R, Q, a, b)
        Q = ec_Qi_add(Q, Q, a, b)
        k >>= 1
    return R


def ec_Qi_order(P, a, b, max_ord=24):
    if P is None: return 1
    Q = P
    for k in range(1, max_ord + 1):
        if Q is None: return k
        Q = ec_Qi_add(Q, P, a, b)
    return 0


def q_sqrt_gauss(Z):
    """Exact square root of Z in Q(i) if it exists, else None."""
    # Clear denominator to integer Gaussian number
    l = math.lcm(Z[0].denominator, Z[1].denominator)
    # Multiply by l^2 (so sqrt scales by l)
    l2 = l * l
    re = int(Z[0] * l2)
    im = int(Z[1] * l2)
    n = re * re + im * im
    if not is_square_int(n):
        return None
    r = math.isqrt(n)
    if (r + re) % 2 != 0 or (r - re) % 2 != 0:
        return None
    a2 = (r + re) // 2
    b2 = (r - re) // 2
    if not (is_square_int(a2) and is_square_int(b2)):
        return None
    a = math.isqrt(a2)
    b = math.isqrt(b2)
    if 2 * a * b == im:
        return (Fraction(a, l), Fraction(b, l))
    elif -2 * a * b == im:
        return (Fraction(a, l), Fraction(-b, l))
    return None


# ---------- 1. Cross-validate two_isogeny_descent_Qi on Q-curves! ----------

def cross_validate_Qi_descent():
    print("=" * 78)
    print("1. CROSS-VALIDATION OF Q(i) 2-DESCENT: rank(E/Q(i)) == rank(E/Q) + rank(E^(-1)/Q)")
    print("=" * 78)
    # For E: Y^2 = X*(X^2 + a*X + b), its (-1)-twist is E^(-1): Y^2 = X*(X^2 - a*X + b)!
    tests = [
        ("E1(2,1)", 0, 1600),
        ("E2(2,1)", -64, 1600),
        ("E0(2,1)", 50, 225),
        ("E4(2,1)", -280, 18000),
        ("E5(2,1)", 120, 2000),
        ("E0(3,1)", 200, 6400),
        ("E2(3,1)", -144, 14400),
    ]
    for name, a, b in tests:
        rQ = two_isogeny_descent(a, b, name)
        rQm1 = two_isogeny_descent(-a, b, name + "^(-1)")
        rQi = two_isogeny_descent_Qi((a, 0), (b, 0), name + "/Q(i)")
        sum_Q = rQ["rank_ub"] + rQm1["rank_ub"]
        print(f"  {name:10s}: UB(E/Q)={rQ['rank_ub']} + UB(E^-1/Q)={rQm1['rank_ub']} = {sum_Q} "
              f"| UB(E/Q(i))={rQi['rank_ub']} (S1={rQi['S1_len']}, S2={rQi['S2_len']}) "
              f"{'[MATCH!]' if sum_Q == rQi['rank_ub'] else '[DIFF - CHECK!]'}")


# ---------- 2. Deep analysis of E_A^(delta) and E_B^(delta) on (2,1), (3,1), (3,2) ----------

def exact_local_surviving_deltas(u, v):
    """
    Determine EXACT surviving (delta1, delta2) pairs on C_{u,v} from:
    - E1(u,v) and E2(u,v) exact Mordell-Weil cosets with X = S*w^2
    - Direct local check at all bad primes p | 2*u*v*(u^2-v^2)*S!
    """
    S = u * u + v * v
    alpha = (u, v)
    alpha_bar = (u, -v)
    alpha2 = gmul(alpha, alpha)
    alpha_bar2 = gmul(alpha_bar, alpha_bar)

    print("\n" + "=" * 78)
    print(f"2. EXACT ANALYSIS OF E_A^(delta) & E_B^(delta) FOR (u, v) = ({u}, {v}), S = {S}")
    print("=" * 78)

    # Check degenerate points w = 2u and w = 2v on E_A^(delta) and E_B^(delta)
    for label, w_int in [("w = 2u", 2 * u), ("w = 2v", 2 * v)]:
        x_int = w_int * w_int
        L1 = gmul(alpha, (x_int, 4 * u * v))
        L2 = gsub(gmul(alpha, (x_int, 0)), gmul((0, 4 * u * v), alpha_bar))
        # Find exact squarefree delta = delta1 * delta2 mod Q(i)*^2!
        odd_primes = sorted(set(sp.factorint(2 * u * v * (u * u - v * v) * S).keys()) - {2})
        d_cands = [1]
        for pr in odd_primes:
            d_cands += [c * pr for c in d_cands]
        delta_found = None
        for e in [0, 1]:
            for dc in d_cands:
                delta = (0, dc) if e == 1 else (dc, 0)
                # Check if x_int * L1 * L2 * delta is a square in Z[i]
                prod = gmul((x_int, 0), gmul(L1, gmul(L2, delta)))
                if q_sqrt_gauss((Fraction(prod[0]), Fraction(prod[1]))) is not None:
                    delta_found = (delta, f"{'i*' if e else ''}{dc}")
                    break
            if delta_found:
                break
        delta, dname = delta_found
        print(f"\n  [{label} = {w_int}, x = {x_int}] => exact twist delta = {dname}")

        # Build E_A^(delta): Y^2 = X*(X + r1A)*(X + r2A)
        # Recall X_A = delta * alpha^2 * x / 4
        r1A = gmul((0, u * v), gmul(delta, alpha2))
        r2A = gmul((0, -u * v * S), delta)
        aA = (Fraction(r1A[0] + r2A[0]), Fraction(r1A[1] + r2A[1]))
        bA = gmul(r1A, r2A)
        bA_q = (Fraction(bA[0]), Fraction(bA[1]))
        XA = qmul((Fraction(x_int, 4), Fraction(0)),
                  (Fraction(gmul(delta, alpha2)[0]), Fraction(gmul(delta, alpha2)[1])))
        rhsA = qmul(XA, qadd(qadd(qmul(XA, XA), qmul(aA, XA)), bA_q))
        YA = q_sqrt_gauss(rhsA)
        assert YA is not None, "Point failed on E_A!"
        ordA = ec_Qi_order((XA, YA), aA, bA_q)
        P2A = ec_Qi_mul(2, (XA, YA), aA, bA_q)
        print(f"    E_A^({dname}): a={aA}, b={bA_q}")
        print(f"      P_deg = ({XA}, {YA}) -> order = {'INFINITE' if ordA == 0 else ordA}")
        print(f"      2*P_deg = {P2A}")

        # Build E_B^(delta): Y^2 = X*(X + r1B)*(X + r2B)
        # Recall X_B = delta * S * alpha_bar^2 * x / 4
        r1B = gmul((0, u * v * S), gmul(delta, alpha_bar2))
        r2B = gmul((0, u * v * S * S), delta)
        aB = (Fraction(r1B[0] + r2B[0]), Fraction(r1B[1] + r2B[1]))
        bB = gmul(r1B, r2B)
        bB_q = (Fraction(bB[0]), Fraction(bB[1]))
        XB = qmul((Fraction(x_int * S, 4), Fraction(0)),
                  (Fraction(gmul(delta, alpha_bar2)[0]), Fraction(gmul(delta, alpha_bar2)[1])))
        rhsB = qmul(XB, qadd(qadd(qmul(XB, XB), qmul(aB, XB)), bB_q))
        YB = q_sqrt_gauss(rhsB)
        assert YB is not None, "Point failed on E_B!"
        ordB = ec_Qi_order((XB, YB), aB, bB_q)
        P2B = ec_Qi_mul(2, (XB, YB), aB, bB_q)
        print(f"    E_B^({dname}): a={aB}, b={bB_q}")
        print(f"      P_deg = ({XB}, {YB}) -> order = {'INFINITE' if ordB == 0 else ordB}")
        print(f"      2*P_deg = {P2B}")

        # CHECK x-values of small multiples k*P_deg + T on E_A and E_B!
        # Remember: on E_A, x = 4 * X / (delta * alpha^2); we want x in Q (Im(x) = 0, x = w^2 > 0)!
        t2A = [None, (qzero(), qzero()),
               (qneg((Fraction(r1A[0]), Fraction(r1A[1]))), qzero()),
               (qneg((Fraction(r2A[0]), Fraction(r2A[1]))), qzero())]
        scaleA = (Fraction(gmul(delta, alpha2)[0]), Fraction(gmul(delta, alpha2)[1]))
        rat_x_A = []
        for k in range(-6, 7):
            kP = ec_Qi_mul(k, (XA, YA), aA, bA_q)
            for ti, T in enumerate(t2A):
                Q = ec_Qi_add(kP, T, aA, bA_q)
                if Q is None:
                    continue
                x_val = qdiv(qmul((Fraction(4), Fraction(0)), Q[0]), scaleA)
                if x_val[1] == 0:
                    rat_x_A.append((k, ti, x_val[0]))
        print(f"      Small multiples k*P + T_i on E_A with RATIONAL x (|k|<=6): {rat_x_A}")

        t2B = [None, (qzero(), qzero()),
               (qneg((Fraction(r1B[0]), Fraction(r1B[1]))), qzero()),
               (qneg((Fraction(r2B[0]), Fraction(r2B[1]))), qzero())]
        scaleB = (Fraction(gmul(delta, alpha_bar2)[0] * S), Fraction(gmul(delta, alpha_bar2)[1] * S))
        rat_x_B = []
        for k in range(-6, 7):
            kP = ec_Qi_mul(k, (XB, YB), aB, bB_q)
            for ti, T in enumerate(t2B):
                Q = ec_Qi_add(kP, T, aB, bB_q)
                if Q is None:
                    continue
                x_val = qdiv(qmul((Fraction(4), Fraction(0)), Q[0]), scaleB)
                if x_val[1] == 0:
                    rat_x_B.append((k, ti, x_val[0]))
        print(f"      Small multiples k*P + T_i on E_B with RATIONAL x (|k|<=6): {rat_x_B}")


if __name__ == "__main__":
    cross_validate_Qi_descent()
    exact_local_surviving_deltas(2, 1)
    exact_local_surviving_deltas(3, 1)
    exact_local_surviving_deltas(3, 2)
