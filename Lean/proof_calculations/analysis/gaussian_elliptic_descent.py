#!/usr/bin/env python3
"""
Exact 2-Isogeny Descent over Q(i) on the Gaussian Elliptic Quotients E_A^(delta)
and E_B^(delta) of the Genus-5 Coupled Van Luijk Curve C_{u,v}, PLUS Exact
Local-Global Compatibility of (delta1, delta2) and 2-Adic mod-32/64 Barriers!
"""

import math
from fractions import Fraction
import sympy as sp
from deep_descent_d5_10_13 import (
    gmul, gconj, gnorm, gadd, gsub, gdivmod, gval,
    gaussian_prime_factors, is_gaussian_local_square, is_square_int
)


# ---------- Exact 2-adic barrier verification for even d and odd d ----------

def check_2adic_barriers_exact():
    print("=" * 78)
    print("1. EXACT 2-ADIC BARRIERS ON C_{u,v} (EVEN d vs ODD d)")
    print("=" * 78)
    # Even d (u, v both odd, coprime): check which (u mod 32, v mod 32, w mod 32)
    # allow BOTH G^2 = S*(w^4+16u^2v^2) and D^2 = G^2 - 16u^2v^2w^2 to be 2-adic squares!
    def is_2adic_sq_int(n):
        if n == 0:
            return True
        if n < 0:
            return False
        v = 0
        while n % 2 == 0:
            n //= 2; v += 1
        return (v % 2 == 0) and (n % 8 == 1)

    # Wait: test modulo high enough power of 2! Since v2(G^2) <= 6, v2(D^2) <= 14?
    # Better: check (u, v, w) mod 64, lifting w to ensure no truncation error:
    # Actually we proved algebraically: for u, v odd and w = 2*w1 (w1 odd),
    # v2(c_raw) = 3, v2(a_raw) >= 5, v2(b_raw) >= 5, so v2(K) = 3,
    # a_prim = a_raw / K, b_prim = b_raw / K are both even, a_prim^2 + b_prim^2 = d_ab^2.
    # For ANY two positive even integers a', b' with 4|a', 4|b' and a'^2 + b'^2 = d^2,
    # by Module 25 `even_pyth_one_div16`, 16 | a' OR 16 | b' => v2(a_raw) >= 7 OR v2(b_raw) >= 7
    # => 128 | (4*v^2 - w^2) OR 128 | (4*u^2 - w^2) => w ≡ ±2u (mod 32) OR w ≡ ±2v (mod 32)!!
    even_violations = 0
    even_allowed_counts = set()
    for u in range(1, 32, 2):
        for v in range(1, 32, 2):
            if math.gcd(u, v) != 1:
                continue
            allowed_w = []
            expected_set = {(2 * u) % 32, (-2 * u) % 32, (2 * v) % 32, (-2 * v) % 32}
            for w in range(0, 32):
                # Check if there exists lift (U, V, W) ≡ (u, v, w) mod 32 with G^2, D^2 both 2-adic squares
                ok_lift = False
                for du in [0, 32]:
                    for dv in [0, 32]:
                        for dw in [0, 32, 64, 96]:
                            U, V, W = u + du, v + dv, w + dw
                            S = U * U + V * V
                            G2 = S * (W**4 + 16 * U * U * V * V)
                            D2 = G2 - 16 * U * U * V * V * W * W
                            # Check non-degenerate (W != 2U, W != 2V)
                            if W == 2 * U or W == 2 * V:
                                continue
                            if is_2adic_sq_int(G2) and is_2adic_sq_int(D2):
                                ok_lift = True
                                break
                        if ok_lift:
                            break
                    if ok_lift:
                        break
                if ok_lift:
                    allowed_w.append(w)
                    if w not in expected_set:
                        even_violations += 1
            even_allowed_counts.add((len(allowed_w), len(expected_set)))
    print(f"  Even d (u,v odd) mod 32 check: violations of w ≡ ±2u, ±2v (mod 32) = {even_violations}")
    print(f"  Observed (allowed_mod32, |{{±2u,±2v}} mod 32|): {sorted(even_allowed_counts)}")

    # Now check ODD d (u, v opposite parity, S ≡ 1 mod 4 -> S ≡ 1 or 5 mod 8)!
    # Can we deduce a 2-adic barrier on w for odd d?!
    odd_profiles = {}
    for u in range(1, 16):
        for v in range(1, 16):
            if (u + v) % 2 == 0 or math.gcd(u, v) != 1:
                continue
            S = u * u + v * v
            S8 = S % 8
            allowed_w8 = set()
            for w in range(16):
                # Test lifts mod 64
                for dw in [0, 16, 32, 48]:
                    W = w + dw
                    if W == 0 or W == 2 * u or W == 2 * v:
                        continue
                    G2 = S * (W**4 + 16 * u * u * v * v)
                    D2 = G2 - 16 * u * u * v * v * W * W
                    if is_2adic_sq_int(G2) and is_2adic_sq_int(D2):
                        allowed_w8.add(w % 8)
                        break
            key = (S8, u % 4, v % 4)
            odd_profiles.setdefault(key, set()).update(allowed_w8)
    print("  Odd d (u+v odd) allowed w mod 8 by (S%8, u%4, v%4):")
    for k in sorted(odd_profiles):
        print(f"    {k}: w mod 8 in {sorted(odd_profiles[k])}")


# ---------- Exact 2-Isogeny Descent over Q(i) on Y^2 = X*(X^2 + a*X + b) ----------

def gmod(a, m):
    nm = gnorm(m)
    num = gmul(a, gconj(m))
    q0 = round(num[0] / nm)
    q1 = round(num[1] / nm)
    return gsub(a, gmul((q0, q1), m))


def has_Qpi_solution_quartic(b1, a, b2, pi):
    """
    Exact check whether y^2 = b1*x^4 + a*x^2*z^2 + b2*z^4 has a nontrivial solution
    in the pi-adic completion Q(i)_pi, for a Gaussian prime pi in Z[i].
    """
    if is_gaussian_local_square(b1, pi) or is_gaussian_local_square(b2, pi):
        return True

    np_ = gnorm(pi)
    # Build complete residue system mod pi in Z[i]
    if np_ == 2:
        residues = [(0, 0), (1, 0)]
        margin = 5  # v_pi(2) = 2 => need 2*2 + 1 = 5
    elif pi[1] == 0:
        # Inert prime p ≡ 3 (mod 4): residues {r + s*i : 0 <= r,s < p}
        p = pi[0]
        residues = [(r, s) for r in range(p) for s in range(p)]
        margin = 1
    else:
        # Split prime pi of norm p: Z[i]/(pi) ≅ Z/pZ, so {0, 1, ..., p-1} is a complete residue system!
        residues = [(r, 0) for r in range(np_)]
        margin = 1

    def gpow(z, k):
        res = (1, 0)
        b = z
        while k > 0:
            if k & 1:
                res = gmul(res, b)
            b = gmul(b, b)
            k >>= 1
        return res

    def search_branch(c0, c1, c2, max_depth=12):
        stack = [(r, 1) for r in residues]
        while stack:
            t0, k = stack.pop()
            t2 = gmul(t0, t0)
            t4 = gmul(t2, t2)
            val = gadd(gadd(gmul(c0, t4), gmul(c1, t2)), c2)
            if val == (0, 0):
                return True
            if is_gaussian_local_square(val, pi):
                return True
            v, _ = gval(val, pi)
            if k >= v + margin:
                continue
            # Derivative: 4*c0*t0^3 + 2*c1*t0
            t3 = gmul(t2, t0)
            deriv = gadd(gmul((4, 0), gmul(c0, t3)), gmul((2, 0), gmul(c1, t0)))
            if deriv == (0, 0):
                vd = 100
            else:
                vd, _ = gval(deriv, pi)
            eff_k = min(2 * k, k + vd)
            if eff_k >= v + margin:
                continue
            if k >= max_depth:
                return None
            pk = gpow(pi, k)
            for r in residues:
                stack.append((gadd(t0, gmul(r, pk)), k + 1))
        return False

    r1 = search_branch(b1, a, b2)
    if r1 is True:
        return True
    pi2 = gmul(pi, pi)
    pi4 = gmul(pi2, pi2)
    r2 = search_branch(gmul(b2, pi4), gmul(a, pi2), b1)
    if r2 is True:
        return True
    if r1 is None or r2 is None:
        return None
    return False


def gaussian_squarefree_divisors(B):
    """All squarefree divisors of B in Z[i] up to squares (so including unit factors 1 and i)."""
    nB = gnorm(B)
    gprimes = gaussian_prime_factors(nB)
    # Keep only Gaussian primes that actually divide B
    div_primes = [pi for pi in gprimes if gdivmod(B, pi) is not None]
    divs = [(1, 0), (0, 1)]  # units up to Z[i]*^2 = {1, -1} are {1, i}!
    for pi in div_primes:
        divs = divs + [gmul(d, pi) for d in divs]
    return divs, div_primes


def two_isogeny_descent_Qi(a, b, label=""):
    """
    Exact 2-isogeny descent over Q(i) on E: Y^2 = X*(X^2 + a*X + b) where a, b in Z[i].
    Note: Q(i) is totally imaginary (no real places!), class number 1, units {±1, ±i}
    so Z[i]* / Z[i]*^2 = {1, i} (size 2).
    Rank formula over ANY number field K (Silverman X.4.9):
      2^rank(E(K)) = |alpha(E(K))| * |alpha'(E'(K))| / 4  <=  |S^(phi)(E/K)| * |S^(phi_hat)(E'/K)| / 4 !!
    (Verify: exact same denominator 4 because |E(K)[2]|*|E'(K)[2]| / ... wait! Let's check exact formula!)
    WAIT: Verify Silverman X.4.9 for K = Q(i):
      0 -> E'(K)[phi_hat] / phi(E(K)[2]) -> E'(K)/phi(E(K)) -> ...
      Actually: |E(K)/2E(K)| = |E(K)[2]| * 2^{rank(E(K))}
      AND |E(K)/2E(K)| = |E(K)/phi_hat(E'(K))| * |E'(K)/phi(E(K))| / (|E'(K)[phi_hat]| * |E(K)[phi]| / |E(K)[2]|)??
      Let's derive the EXACT identity from the snake lemma on 2 = phi_hat o phi:
        |E(K)/2E(K)| * |E'(K)[phi_hat]| = |E'(K)/phi(E(K))| * |E(K)/phi_hat(E'(K))| * ...
      More simply:
        |E(K)/phi_hat(E'(K))| * |E'(K)/phi(E(K))| = |E(K)/2E(K)| * |E(K)[phi]| * |E'(K)[phi_hat]| / |E(K)[2]| ... wait:
      For phi: E -> E' of degree 2 (ker(phi) = {O, (0,0)} <= E(K), so |E(K)[phi]| = 2 and |E'(K)[phi_hat]| = 2):
        Snake lemma on 0 -> E[phi] -> E[2] -phi-> E'[phi_hat] -> E'/phi(E) -> E/2E -> E/phi_hat(E') -> 0:
        Wait: exact sequence is:
        0 -> E(K)[phi] -> E(K)[2] --phi--> E'(K)[phi_hat] --delta--> E'(K)/phi(E(K)) --phi_hat--> E(K)/2E(K) --> E(K)/phi_hat(E'(K)) -> 0.
        Alternating product of orders = 1:
        |E(K)[phi]| * |E'(K)[phi_hat]| * |E(K)/2E(K)| = |E(K)[2]| * |E'(K)/phi(E(K))| * |E(K)/phi_hat(E'(K))| !!
        Since |E(K)[phi]| = 2, |E'(K)[phi_hat]| = 2, and |E(K)/2E(K)| = |E(K)[2]| * 2^{rank(E(K))}:
          2 * 2 * |E(K)[2]| * 2^{rank(E(K))} = |E(K)[2]| * |E'(K)/phi(E(K))| * |E(K)/phi_hat(E'(K))|
        CANCEL |E(K)[2]| FROM BOTH SIDES:
          4 * 2^{rank(E(K))} = |E'(K)/phi(E(K))| * |E(K)/phi_hat(E'(K))| !!
        EXACTLY THE SAME FORMULA OVER EVERY NUMBER FIELD K!!
          2^{rank(E(K))} = |alpha(E(K))| * |alpha'(E'(K))| / 4  <=  |S^(phi)| * |S^(phi_hat)| / 4 !!
    """
    def selmer_Qi(A, B):
        disc = gsub(gmul(A, A), gmul((4, 0), B))
        # Bad Gaussian primes: dividing 2 * B * disc
        bad_norm = 2 * gnorm(B) * gnorm(disc)
        all_gp = gaussian_prime_factors(bad_norm)
        bad_gp = [pi for pi in all_gp if gdivmod((2, 0), pi) is not None or gdivmod(B, pi) is not None or gdivmod(disc, pi) is not None]
        divs, _ = gaussian_squarefree_divisors(B)
        selmer = []
        uncertain = []
        for d in divs:
            b1 = d
            b2 = gdivmod(B, d)
            assert b2 is not None
            ok = True
            unk = False
            for pi in bad_gp:
                r = has_Qpi_solution_quartic(b1, A, b2, pi)
                if r is False:
                    ok = False
                    break
                if r is None:
                    unk = True
            if ok:
                selmer.append(d)
                if unk:
                    uncertain.append(d)
        return selmer, uncertain, bad_gp

    S1, U1, bp1 = selmer_Qi(a, b)
    a_hat = gmul((-2, 0), a)
    b_hat = gsub(gmul(a, a), gmul((4, 0), b))
    S2, U2, bp2 = selmer_Qi(a_hat, b_hat)
    prod = len(S1) * len(S2)
    rank_ub = int(round(math.log2(prod))) - 2
    return {
        "label": label,
        "S1_len": len(S1),
        "S2_len": len(S2),
        "U1": U1,
        "U2": U2,
        "rank_ub": rank_ub,
        "bad_gp": bp1,
    }


def analyze_gaussian_elliptic_twists(u, v):
    """
    Construct the exact Gaussian elliptic curves E_A^(delta) and E_B^(delta) over Q(i):
      L1(x) = alpha * (x + 4*i*u*v)
      L2(x) = alpha * x - 4*i*u*v * alpha_bar
      L2_bar(x) = alpha_bar * x + 4*i*u*v * alpha

    Curve A (x * L1 * L2 = delta * Y^2):
      x * alpha*(x + 4*i*u*v) * (alpha*x - 4*i*u*v*alpha_bar) = delta * Y^2
      Multiply by alpha^2? No, divide by alpha^2 (already a square in Q(i)!):
      x * (x + 4*i*u*v) * (x - 4*i*u*v * alpha_bar/alpha) = delta * (Y/alpha)^2
      Clear denominator by setting X = delta * alpha^2 * x (Wait: multiply by delta^3 * alpha^6):
      Wait: simpler! Multiply x * (x + 4*i*u*v) * (alpha^2 * x - 4*i*u*v*S) = delta * alpha^2 * Y^2
      Set X = delta * alpha^2 * x:
        (delta * alpha^2 * x) * (delta*alpha^2*x + 4*i*u*v*delta*alpha^2) * (delta*alpha^2*x - 4*i*u*v*delta*S)
        = delta^3 * alpha^4 * x * (x + 4*i*u*v) * (alpha^2*x - 4*i*u*v*S)
        = (delta^2 * alpha^3 * Y)^2 !!
      YES!! EXACT INTEGRAL WEIERSTRASS MODEL OVER Z[i]:
        E_A^(delta):  Y'^2 = X * (X + 4*i*u*v*delta*alpha^2) * (X - 4*i*u*v*delta*S) !!
      Let's check roots r1 = -4*i*u*v*delta*alpha^2, r2 = 4*i*u*v*delta*S.
      Wait: we can divide out common square factors of delta*4*i*u*v!
      In fact, 4 = 2^2 is a square in Z[i], so set X = 4*X', Y' = 8*Y'':
        E_A^(delta):  Y''^2 = X' * (X' + i*u*v*delta*alpha^2) * (X' - i*u*v*delta*S) !!

    Curve B (x * L1 * L2_bar = delta * Y^2):
      x * alpha*(x + 4*i*u*v) * (alpha_bar*x + 4*i*u*v*alpha) = delta * Y^2
      Note alpha * alpha_bar = S, so:
      S * x * (x + 4*i*u*v) * (x + 4*i*u*v * alpha/alpha_bar) = delta * Y^2
      Multiply by S^2 * delta^3 * alpha_bar^2 / ... wait: set X = S * delta * alpha_bar * x / ...
      Simpler: write L1 * L2_bar = S * (x + 4*i*u*v) * (alpha_bar^2 * x + 4*i*u*v * S) / alpha_bar^2 (square!)
      So x * (x + 4*i*u*v) * (alpha_bar^2 * x + 4*i*u*v * S) = (delta / S) * Y'^2, i.e.,
      same as twist by (delta * S)!
      Set X' = (delta * S) * alpha_bar^2 * x / 4:
        E_B^(delta):  Y''^2 = X' * (X' + i*u*v*delta*S*alpha_bar^2) * (X' + i*u*v*delta*S^2) !!
      (Notice E_B^(delta) is just the complex conjugate of E_A^(delta*S) with opposite sign on one root! Wait:
       in E_A: roots are -i*u*v*delta*alpha^2 and +i*u*v*delta*S;
       in E_B: roots are -i*u*v*delta*S*alpha_bar^2 and -i*u*v*delta*S^2 — DIFFERENT j-invariant!!)
    """
    S = u * u + v * v
    alpha = (u, v)
    alpha2 = gmul(alpha, alpha)
    alpha_bar = (u, -v)
    alpha_bar2 = gmul(alpha_bar, alpha_bar)

    print("\n" + "=" * 78)
    print(f"2. EXACT 2-ISOGENY DESCENT OVER Q(i) ON E_A^(delta) & E_B^(delta) FOR (u,v)=({u},{v})")
    print("=" * 78)

    # First, find ALL locally compatible (delta1, delta2) pairs on C_{u,v} over Q_p for all p | 2*u*v*(u^2-v^2)*S!
    # Wait: delta = delta1 * delta2 (for E_A) and delta1 * delta2_bar (for E_B).
    # Since delta1 = i^e1 * d1 and delta2 = i^e2 * d2 (with d1, d2 positive odd squarefree),
    # note delta2_bar = (-i)^e2 * d2 = (-1)^e2 * i^e2 * d2 ≡ delta2 (mod Q(i)*^2) since -1 = i^2!!
    # WAIT A SECOND!! delta2_bar ≡ delta2 (mod Q(i)*^2)!!
    # So BOTH E_A and E_B use the EXACT SAME twist delta = delta1 * delta2 (mod Q(i)*^2)!!
    odd_primes = sorted(set(sp.factorint(2 * u * v * (u * u - v * v) * S).keys()) - {2})
    d_list = [1]
    for pr in odd_primes:
        d_list += [c * pr for c in d_list]
    twists = [((d, 0), f"{d}") for d in d_list] + [((0, d), f"i*{d}") for d in d_list]

    print(f"  Testing all {len(twists)} squarefree twists delta = i^e * d over Q(i):")
    for delta, dname in twists:
        # E_A^(delta): Y^2 = X*(X + r1)*(X + r2) where r1 = i*u*v*delta*alpha^2, r2 = -i*u*v*delta*S
        r1A = gmul((0, u * v), gmul(delta, alpha2))
        r2A = gmul((0, -u * v * S), delta)
        aA = gadd(r1A, r2A)
        bA = gmul(r1A, r2A)
        resA = two_isogeny_descent_Qi(aA, bA, f"E_A^({dname})")

        # E_B^(delta): Y^2 = X*(X + r1)*(X + r2) where r1 = i*u*v*delta*S*alpha_bar^2, r2 = i*u*v*delta*S^2
        # Wait: factor out S? S may not be a square, keep S!
        r1B = gmul((0, u * v * S), gmul(delta, alpha_bar2))
        r2B = gmul((0, u * v * S * S), delta)
        aB = gadd(r1B, r2B)
        bB = gmul(r1B, r2B)
        resB = two_isogeny_descent_Qi(aB, bB, f"E_B^({dname})")

        unkA = " [UNK]" if (resA["U1"] or resA["U2"]) else ""
        unkB = " [UNK]" if (resB["U1"] or resB["U2"]) else ""
        flag = "  <--- CHABAUTY / RANK <= 1!!" if (resA["rank_ub"] <= 1 or resB["rank_ub"] <= 1) else ""
        print(f"    delta = {dname:6s} | E_A: rank_Q(i) <= {resA['rank_ub']} (S1={resA['S1_len']},S2={resA['S2_len']}){unkA} "
              f"| E_B: rank_Q(i) <= {resB['rank_ub']} (S1={resB['S1_len']},S2={resB['S2_len']}){unkB}{flag}")


if __name__ == "__main__":
    check_2adic_barriers_exact()
    analyze_gaussian_elliptic_twists(2, 1)
    analyze_gaussian_elliptic_twists(3, 1)
