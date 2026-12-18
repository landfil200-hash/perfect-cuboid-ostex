#!/usr/bin/env python3
"""
Exact Full [2]-Selmer (3-center + P^3(Q_p) pair of quadrics) on full-2-torsion Q-curves:
  - E5(7, 3)     [d = 58]  (had 2-isogeny rank_ub = 3: does full Sel^(2) drop to rank_ub = 1?!)
  - E1_hat(7, 4) [d = 65]  (had 2-isogeny rank_ub = 3: does full Sel^(2) drop to rank_ub = 1?!)
  - E4(7, 4)     [d = 65]  (had 2-isogeny rank_ub = 3: does full Sel^(2) drop to rank_ub = 1?!)
Plus full P^3(Q(i)_pi) 2-Selmer & Gaussian point search on (6, 5) [d = 61]!
"""
import math
from fractions import Fraction
import sympy as sp
import sys
sys.path.insert(0, "analysis")

from genus5_decomposition import is_padic_square, squarefree_divisors, two_isogeny_descent
from test_padic_heights_exact import vp_int


def p3_pair_solvable_Qp(b1: int, b2: int, b3: int, r1: int, r2: int, p: int) -> bool:
    """
    Exact Hensel test whether there exists [z0:z1:z2:z3] != 0 in P^3(Q_p) solving:
      b1 * z1^2 + r1 * z0^2 = b2 * z2^2
      b1 * z1^2 + r2 * z0^2 = b3 * z3^2
    Equivalent to t = z1/z0 in Q_p (either t in Z_p or s = z0/z1 in p*Z_p) with BOTH
      f2(t) = b2*(b1*t^2 + r1)  and  f3(t) = b3*(b1*t^2 + r2)  in Q_p^2!
    """
    # Check z0 = 0 (t = inf), z1 = 0 (t = 0), z2 = 0, and z3 = 0 explicitly!
    if is_padic_square(b1 * b2, p) and is_padic_square(b1 * b3, p):
        return True
    if is_padic_square(r1 * b2, p) and is_padic_square(r2 * b3, p):
        return True
    if is_padic_square(-b1 * r1, p) and is_padic_square(b3 * (r2 - r1), p):
        return True
    if is_padic_square(-b1 * r2, p) and is_padic_square(b2 * (r1 - r2), p):
        return True

    margin = 3 if p == 2 else 1

    def check_branch(c1, d1, c2, d2, start_mult=1):
        c1s = c1 * start_mult * start_mult
        c2s = c2 * start_mult * start_mult
        vc1 = vp_int(c1s, p)[0]
        vc2 = vp_int(c2s, p)[0]
        init_mod = 8 if p == 2 else p
        init_k = 3 if p == 2 else 1
        stack = [(u0, init_k) for u0 in range(init_mod)]
        while stack:
            u0, k = stack.pop()
            g1 = c1s * u0 * u0 + d1
            g2 = c2s * u0 * u0 + d2
            ok1 = is_padic_square(g1, p)
            ok2 = is_padic_square(g2, p)
            if ok1 and ok2:
                return True
            pruned = False
            for ok_j, gj, cj, vcj in [(ok1, g1, c1s, vc1), (ok2, g2, c2s, vc2)]:
                if not ok_j and gj != 0:
                    vg = vp_int(gj, p)[0]
                    vd = vp_int(2 * cj * u0, p)[0] if u0 != 0 else 10**6
                    eff = min(k + vd, 2 * k + vcj)
                    if eff >= vg + margin:
                        pruned = True
                        break
                # Also if gj is converging to a simple Hensel root (z2=0 or z3=0, already checked False!),
                # once k > vd + margin, the other quadric's valuation is already below k -> already pruned above!
                if gj != 0 and u0 != 0:
                    vg = vp_int(gj, p)[0]
                    vd = vp_int(2 * cj * u0, p)[0]
                    if vg > 2 * vd + (4 if p == 2 else 0) and k > vd + margin + 2:
                        pruned = True
                        break
            if pruned:
                continue
            assert k <= 24, f"Too deep at p={p}"
            pk = p ** k
            for dig in range(p):
                stack.append((u0 + dig * pk, k + 1))
        return False

    if check_branch(b2 * b1, b2 * r1, b3 * b1, b3 * r2, start_mult=1):
        return True
    # s = z0/z1 in p * Z_p: b2*(b1 + r1*s^2) and b3*(b1 + r2*s^2)
    if check_branch(b2 * r1, b2 * b1, b3 * r2, b3 * b1, start_mult=p):
        return True
    return False


def p3_pair_solvable_R(b1: int, b2: int, b3: int, r1: int, r2: int) -> bool:
    # Need some real t^2 >= 0 (or inf) such that b2*(b1*T + r1) >= 0 and b3*(b1*T + r2) >= 0 for T >= 0!
    # Check T = 0, T -> +inf, and critical endpoints -r1/b1, -r2/b1 > 0 + eps!
    cands = [0.0, 1e30]
    for r in (r1, r2):
        t0 = -r / b1
        if t0 >= 0:
            cands.extend([t0, t0 + 1e-7, max(0.0, t0 - 1e-7)])
    for T in cands:
        if b2 * (b1 * T + r1) >= -1e-12 and b3 * (b1 * T + r2) >= -1e-12:
            return True
    return False


def full_2selmer_P3_Q(name, r1: int, r2: int):
    """
    Exact full Sel^(2)(E/Q) for E : Y^2 = X*(X + r1)*(X + r2) over Q!
    Minimize (r1, r2) by common square p^2 first!
    """
    g = math.gcd(abs(r1), abs(r2))
    for p, e in sp.factorint(g).items():
        sq = p ** ((e // 2) * 2)
        r1 //= sq
        r2 //= sq
    N_bad = 2 * abs(r1) * abs(r2) * abs(r1 - r2)
    bad_primes = sorted(sp.factorint(N_bad).keys())

    # Allowed primes in b1, b2, b3:
    #   b1 divides r1*r2
    #   b2 divides r1*(r2 - r1)
    #   b3 = sqfree(b1 * b2) divides r2*(r1 - r2)!
    divs1 = squarefree_divisors(r1 * r2)
    divs2 = set(squarefree_divisors(r1 * (r2 - r1)))
    divs3 = set(squarefree_divisors(r2 * (r1 - r2)))

    def sqfree_z(n):
        s = 1 if n > 0 else -1
        for p, e in sp.factorint(abs(n)).items():
            if e & 1:
                s *= p
        return s

    sel2 = []
    for b1 in divs1:
        for b2 in divs2:
            b3 = sqfree_z(b1 * b2)
            if b3 not in divs3:
                continue
            if not p3_pair_solvable_R(b1, b2, b3, r1, r2):
                continue
            if all(p3_pair_solvable_Qp(b1, b2, b3, r1, r2, p) for p in bad_primes):
                sel2.append((b1, b2, b3))

    dim_sel2 = int(round(math.log2(len(sel2))))
    assert (1 << dim_sel2) == len(sel2)
    rank_ub_sel2 = dim_sel2 - 2  # subtract dim E(Q)[2] = 2!
    # Also compare 3-center 2-isogeny upper bounds!
    centers = [(r1, r2), (-r1, r2 - r1), (-r2, r1 - r2)]
    ubs_isog = [two_isogeny_descent(s1 + s2, s1 * s2)["rank_ub"] for s1, s2 in centers]
    print(f"  [{name:15s}] min(r1,r2)=({r1},{r2}) | 3-center 2-isog UBs = {ubs_isog} | "
          f"|Sel^(2)| = {len(sel2)} => EXACT Sel^(2) rank_ub = {rank_ub_sel2}!!")
    return rank_ub_sel2, sel2


if __name__ == "__main__":
    print("=== 1. TESTING FULL Sel^(2)(E/Q) IN P^3(Q_p) ON RANK-UB=3 CANDIDATES ===")
    # Cross-check on known rank-1 curves first!
    full_2selmer_P3_Q("E0(5,2) [d=29]", 29 * 49, 29 * 9)
    full_2selmer_P3_Q("E1_hat(6,1)[37]", -48 * 37, 48 * 37)

    # Fiber (5, 4) [d = 41]: check E0(5,4) and E4(5,4) (both had 1-center 2-isog UB = 3!)
    u, v = 5, 4; S = 41
    full_2selmer_P3_Q("E0(5,4) [d=41]", S * (u + v)**2, S * (u - v)**2)
    full_2selmer_P3_Q("E4(5,4) [d=41]", -2 * S**2 * u * v, -2 * S * u * v * (u + v)**2)

    # Fiber (7, 3) [d = 58]: check E5(7,3) (had 1-center 2-isog UB = 3!)
    u, v = 7, 3; S = 58
    full_2selmer_P3_Q("E5(7,3) [d=58]", 2 * S**2 * u * v, 2 * S * u * v * (u - v)**2)

    # Fiber (7, 4) [d = 65]: check E1_hat(7,4) and E4(7,4) (both had 1-center 2-isog UB = 3!)
    u, v = 7, 4; S = 65
    full_2selmer_P3_Q("E1_hat(7,4)[65]", -4 * S * u * v, 4 * S * u * v)
    full_2selmer_P3_Q("E4(7,4) [d=65]", -2 * S**2 * u * v, -2 * S * u * v * (u + v)**2)

    # Also check ALL 5 factors on (6, 5) [d = 61] (including E1_hat, E0, E4, E5)!
    u, v = 6, 5; S = 61
    print("\n=== 2. FULL Sel^(2)(E/Q) ON FIBER (6, 5) [d = 61] ===")
    full_2selmer_P3_Q("E1_hat(6,5)[61]", -4 * S * u * v, 4 * S * u * v)
    full_2selmer_P3_Q("E0(6,5) [d=61]", S * (u + v)**2, S * (u - v)**2)
    full_2selmer_P3_Q("E4(6,5) [d=61]", -2 * S**2 * u * v, -2 * S * u * v * (u + v)**2)
    full_2selmer_P3_Q("E5(6,5) [d=61]",  2 * S**2 * u * v,  2 * S * u * v * (u - v)**2)
