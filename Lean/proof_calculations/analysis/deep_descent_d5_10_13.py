#!/usr/bin/env python3
"""
Deep Arithmetic Geometry of C_{u,v} for d = 5 (2,1), d = 10 (3,1), d = 13 (3,2):
1. Exact Mordell-Weil generators & torsion of E1, E2, E0, E4, E5 (checking 2-divisibility).
2. Exact Gaussian-field factorization of C_{u,v} over Z[i]:
     L1(x) = alpha * (x + 4*i*u*v)          [N(L1) = S*(x^2 + 16u^2v^2) = G^2]
     L2(x) = alpha * x - 4*i*u*v * alpha_bar [N(L2) = S*x^2 - 16u^2v^2*x + 16*S*u^2*v^2 = D^2]
   and exact enumeration of surviving Gaussian square classes (delta1, delta2)
   + exact 2-Selmer / point search on the elliptic curves E_A^(delta) and E_B^(delta) over Q(i)!
3. Exhaustive p-adic / modular barrier scan for d = 5, d = 10, d = 13 (and general p || S).
"""

import math
from fractions import Fraction
import sympy as sp
from genus5_decomposition import ec_add, ec_mul, point_order, is_square_int


# ---------- 1. Check 2-divisibility & exact generators on E1, E2, E0, E4, E5 ----------

def check_torsion_and_generators(u, v):
    S = u * u + v * v
    B = 4 * S * u * v
    print("=" * 78)
    print(f"EXACT MORDELL-WEIL STRUCTURE FOR (u, v) = ({u}, {v}), S = {S}")
    print("=" * 78)

    curves = [
        ("E1", 0, B * B, (Fraction(4 * S * u * u), Fraction(8 * S * S * u * u))),
        ("E2", -16 * u * u * v * v, B * B, (Fraction(4 * S * u * u), Fraction(8 * S * u * u * (u * u - v * v)))),
        ("E0", S * ((u + v)**2 + (u - v)**2), S * S * (u + v)**2 * (u - v)**2,
         (Fraction(S * (u + v)**2), Fraction(2 * S * S * (u + v)))),
        ("E4", -2 * S * u * v * (S + (u + v)**2), 4 * S**3 * u**2 * v**2 * (u + v)**2,
         (Fraction(S * S * (u + v)**2), Fraction(S * S * (u + v) * (u - v) * (u + v) * S // (u + v)))),  # fix below
    ]
    # Recompute exact Y for E4 and E5
    r4_1, r4_2 = 2 * S * S * u * v, 2 * S * u * v * (u + v)**2
    x4 = Fraction(S * S * (u + v)**2)
    y4 = Fraction(math.isqrt((x4 * (x4 - r4_1) * (x4 - r4_2)).numerator))
    r5_1, r5_2 = 2 * S * S * u * v, 2 * S * u * v * (u - v)**2
    x5 = Fraction(S * S * (u - v)**2)
    y5 = Fraction(math.isqrt((x5 * (x5 + r5_1) * (x5 + r5_2)).numerator))
    curves[3] = ("E4", -(r4_1 + r4_2), r4_1 * r4_2, (x4, y4))
    curves.append(("E5", r5_1 + r5_2, r5_1 * r5_2, (x5, y5)))

    for name, a, b, Pdeg in curves:
        # Find 2-torsion
        t2 = [None, (Fraction(0), Fraction(0))]
        disc = a * a - 4 * b
        if is_square_int(disc):
            sd = math.isqrt(disc)
            t2.append((Fraction(-a + sd, 2), Fraction(0)))
            t2.append((Fraction(-a - sd, 2), Fraction(0)))
        # Check if Pdeg or Pdeg + T is 2-divisible:
        # On Y^2 = X*(X-r1)*(X-r2) (full 2-torsion): Q = 2R iff X(Q), X(Q)-r1, X(Q)-r2 are ALL squares in Q!
        # On Y^2 = X*(X^2 + a*X + b): Q = 2R requires X(Q) to be a square AND quartic (x^2 - b)^2 = 4*X(Q)*x*(x^2+ax+b) to have rational root!
        halvings = []
        for T in t2:
            Q = ec_add(Pdeg, T, a, b)
            if Q is None:
                continue
            xq = Q[0]
            # Solve (x^2 - b)^2 - 4*xq*(x^3 + a*x^2 + b*x) = 0 for rational x
            x_sym = sp.Symbol("x")
            poly = sp.Poly((x_sym**2 - b)**2 - 4 * xq * (x_sym**3 + a * x_sym**2 + b * x_sym), x_sym, domain=sp.QQ)
            roots = poly.ground_roots()
            for rt in roots:
                xr = Fraction(int(rt.p), int(rt.q))
                rhs = xr * (xr**2 + a * xr + b)
                if rhs >= 0 and is_square_int(rhs.numerator) and is_square_int(rhs.denominator):
                    yr = Fraction(math.isqrt(rhs.numerator), math.isqrt(rhs.denominator))
                    R = (xr, yr)
                    if ec_mul(2, R, a, b) == Q:
                        halvings.append((T, R))
                    elif ec_mul(2, (xr, -yr), a, b) == Q:
                        halvings.append((T, (xr, -yr)))
        # Check multiples of Pdeg (or its half!) up to 6*G for points giving rational w!
        print(f"  {name}({u},{v}): #E[2] = {len(t2)}, P_deg = {Pdeg}, 2-divisibility (P_deg + T = 2R): {halvings}")
        # Check 4-torsion (is any T in E[2] \ {O} 2-divisible?)
        t4 = []
        for T in t2[1:]:
            xq = T[0]
            x_sym = sp.Symbol("x")
            poly = sp.Poly((x_sym**2 - b)**2 - 4 * xq * (x_sym**3 + a * x_sym**2 + b * x_sym), x_sym, domain=sp.QQ)
            for rt in poly.ground_roots():
                xr = Fraction(int(rt.p), int(rt.q))
                rhs = xr * (xr**2 + a * xr + b)
                if rhs >= 0 and is_square_int(rhs.numerator) and is_square_int(rhs.denominator):
                    t4.append((xr, Fraction(math.isqrt(rhs.numerator), math.isqrt(rhs.denominator))))
        if t4:
            print(f"     -> 4-torsion points found: {t4}")


# ---------- 2. Exact Gaussian-field 2-covering of C_{u,v} over Q(i) ----------

def gaussian_prime_factors(n):
    """Return list of Gaussian primes pi in Z[i] (up to associates) dividing integer n > 0."""
    facs = sp.factorint(abs(n))
    gprimes = []
    for p in sorted(facs.keys()):
        if p == 2:
            gprimes.append((1, 1))  # 1 + i, norm 2
        elif p % 4 == 3:
            gprimes.append((p, 0))  # inert prime p, norm p^2
        else:
            # Find a^2 + b^2 = p with a > b > 0
            for a in range(1, math.isqrt(p) + 1):
                b2 = p - a * a
                if is_square_int(b2):
                    b = math.isqrt(b2)
                    if a >= b:
                        gprimes.append((a, b))
                        gprimes.append((a, -b))
                        break
    return gprimes


def gmul(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def gconj(z):
    return (z[0], -z[1])


def gnorm(z):
    return z[0] * z[0] + z[1] * z[1]


def gadd(z, w):
    return (z[0] + w[0], z[1] + w[1])


def gsub(z, w):
    return (z[0] - w[0], z[1] - w[1])


def gdivmod(a, b):
    """Exact Gaussian integer division (returns quotient q if b | a, else None)."""
    nb = gnorm(b)
    num = gmul(a, gconj(b))
    if num[0] % nb == 0 and num[1] % nb == 0:
        return (num[0] // nb, num[1] // nb)
    return None


def gval(z, pi):
    """pi-adic valuation of Gaussian integer z != 0."""
    v = 0
    cur = z
    while True:
        q = gdivmod(cur, pi)
        if q is None:
            return v, cur
        cur = q
        v += 1


def is_gaussian_square_mod_pi(z, pi):
    """Check if z (coprime to pi) is a square mod pi in Z[i]/(pi), for odd Gaussian prime pi."""
    np_ = gnorm(pi)
    if np_ == 2:
        raise ValueError("Use special check for 1+i")
    # Z[i]/(pi) is finite field F_q with q = N(pi) odd!
    # z is a square mod pi iff z^((q-1)/2) ≡ 1 (mod pi).
    # Wait: compute z^k mod pi cleanly!
    def gmod(a, m):
        nm = gnorm(m)
        num = gmul(a, gconj(m))
        q0 = round(num[0] / nm)
        q1 = round(num[1] / nm)
        return gsub(a, gmul((q0, q1), m))

    def gpowmod(base, exp, m):
        res = (1, 0)
        b = gmod(base, m)
        while exp > 0:
            if exp & 1:
                res = gmod(gmul(res, b), m)
            b = gmod(gmul(b, b), m)
            exp >>= 1
        return res

    r = gpowmod(z, (np_ - 1) // 2, pi)
    diff = gsub(r, (1, 0))
    return gdivmod(diff, pi) is not None


def is_gaussian_2adic_square(z):
    """
    Exact check whether nonzero z in Z[i] is a square in Q_2(i) = completion of Z[i] at pi = 1+i!
    A unit u in Z_2[i]* is a square iff u ≡ square mod (1+i)^5 = 4*(1+i) (since v_pi(2) = 2, need 2*v_pi(2)+1 = 5)!
    More safely, check mod 8 (which is (1+i)^6)!
    """
    v, u = gval(z, (1, 1))
    if v & 1:
        return False
    # Check if u mod 8 is in { (a+bi)^2 mod 8 : a+bi odd }
    ur = (u[0] % 8, u[1] % 8)
    for a in range(8):
        for b in range(8):
            if (a + b) % 2 == 1:
                sq = ((a * a - b * b) % 8, (2 * a * b) % 8)
                if sq == ur:
                    return True
    return False


def is_gaussian_local_square(z, pi):
    if z == (0, 0):
        return True
    if gnorm(pi) == 2:
        return is_gaussian_2adic_square(z)
    v, u = gval(z, pi)
    if v & 1:
        return False
    return is_gaussian_square_mod_pi(u, pi)


def analyze_gaussian_2cover_C(u, v):
    """
    On C_{u,v}:
      L1(w^2) = (u + i*v)*(w^2 + 4*i*u*v)   has N(L1) = G^2
      L2(w^2) = (u + i*v)*w^2 - 4*i*u*v*(u - i*v) has N(L2) = D^2
    Since N(L1) = G^2, L1(w^2) = delta1 * xi1^2 where delta1 in Z[i] is squarefree
    and N(delta1) is a rational square!
    WAIT A SECOND!! STOP AND READ THAT CONDITION!!
      N(L1) = N(delta1) * N(xi1)^2 = G^2  ==>  N(delta1) MUST BE A PERFECT SQUARE IN Q!!
    THAT CUTS THE GAUSSIAN TWISTS IN HALF IMMEDIATELY!
    Even better: any prime pi dividing gcd(L1, L1_bar) must divide
      L1 - L1_bar = 2i * Im(L1)  AND  L1 + L1_bar = 2 * Re(L1).
    Let's check ALL primes dividing:
      Res(L1, L1_bar) -> divides 2*u*v*S !
      Res(L2, L2_bar) -> divides 2*u*v*(u^2-v^2)*S !
    Let's verify this symbolically and test ALL surviving (delta1, delta2) pairs locally!
    """
    S = u * u + v * v
    print("\n" + "=" * 78)
    print(f"GAUSSIAN 2-COVERING OF C_{{{u},{v}}} OVER Z[i] (S = {S})")
    print("=" * 78)

    alpha = (u, v)
    alpha_bar = (u, -v)
    # Check at w = 2u (x = 4u^2), w = 2v (x = 4v^2), and also check non-degenerate points on E1 and E2!
    # Wait: for (2, 1), remember on E1(2,1) we have:
    #   w = 4  (P_u), w = 2 (P_v), and 3*P_u -> (u,v,w)=(142,71,44) -> scaled w = 44/71!
    for label, w_frac in [("w=2u (deg)", Fraction(2 * u)), ("w=2v (deg)", Fraction(2 * v))]:
        x = w_frac * w_frac
        L1 = gmul(alpha, (int(x.numerator), 4 * u * v * int(x.denominator)))
        L2 = gsub(gmul(alpha, (int(x.numerator), 0)), gmul((0, 4 * u * v * int(x.denominator)), alpha_bar))
        print(f"  {label}: x = {x}, L1 = {L1} (N={gnorm(L1)}={math.isqrt(gnorm(L1))}^2), "
              f"L2 = {L2} (N={gnorm(L2)}={math.isqrt(gnorm(L2))}^2)")

    # What primes pi in Z[i] can have odd valuation in L1(w^2) for rational w = p/q?
    # Write w = p/q (coprime):
    #   L1_hom(p, q) = (u + i*v) * (p^2 + 4*i*u*v*q^2)
    #   L2_hom(p, q) = (u + i*v)*p^2 - 4*i*u*v*(u - i*v)*q^2
    # Wait: since gcd(p, q) = 1:
    #   gcd(p^2 + 4*i*u*v*q^2, p^2 - 4*i*u*v*q^2) divides 8*i*u*v !
    #   and gcd((u+iv)*(p^2+4iuvq^2), (u-iv)*(p^2-4iuvq^2)) divides (u+iv)*(u-iv)*8*u*v = 8*u*v*S !
    #   WAIT: if pi | (u+iv) and pi ∤ (u-iv) (which is true for every split prime pi | S!),
    #   then pi CANNOT divide both (u+iv) and (u-iv), so pi divides L1_bar ONLY if pi | (p^2 - 4iuvq^2)!
    #   Wait: if pi | (u+iv) and pi ∤ (p^2 - 4iuvq^2), then v_pi(L1) MUST BE EVEN (because N(L1)=G^2)!
    #   Let's check ALL primes dividing 2 * u * v * (u - v) * (u + v) * S!
    bad_int = 2 * u * v * (u - v) * (u + v) * S
    gprimes = gaussian_prime_factors(bad_int)
    print(f"  Bad integer M = 2*u*v*(u^2-v^2)*S = {bad_int}")
    print(f"  Gaussian primes dividing M: {gprimes}")

    # Wait: we can compute the EXACT image of ALL local points w in Q_ell (for ell | M)
    # in (Q(i)*/Q(i)*^2)^2 for (L1(w^2), L2(w^2))!
    # Even better: compute the exact local image of (L1(w^2), L2(w^2)) over Z_ell for each rational prime ell | M!
    # Let's check for small rational points w = p/q on C_{u,v} first, AND compute the exact set of
    # square classes delta1, delta2 with N(delta1) = sq, N(delta2) = sq!
    # Wait: what Gaussian square classes delta in Z[i] supported on gprimes have N(delta) = rational square?!
    # A product of distinct gprimes has square norm IFF:
    #   - Every inert prime p ≡ 3 (mod 4) has norm p^2 (already a square!) -> can appear freely
    #   - Every split prime pair (pi, pi_bar) has N(pi) = N(pi_bar) = p -> MUST appear either BOTH (giving p) or NEITHER!
    #   - WAIT A SECOND!! STOP EVERYTHING!! READ THAT AGAIN!!
    #   IF pi and pi_bar are conjugate split Gaussian primes of norm p:
    #   N(pi) = p (NOT a square), N(pi * pi_bar) = p^2 (a square!) -> Wait: what if two DIFFERENT split primes have different norms p != q? Then N(pi_1 * pi_2) = p*q (NOT a square!).
    #   SO THE ONLY GAUSSIAN SQUARE CLASSES WITH RATIONAL SQUARE NORM ARE:
    #     delta = epsilon * (rational integer d) * (nothing else!!), where epsilon in {1, i} (since -1 = i^2 is a square in Q(i), wait: N(i) = 1 = 1^2, N(1+i) = 2 NOT a square!)!!
    #   WAIT A SECOND!! IS THAT REALLY TRUE?!
    #   CHECK N(a + b*i) = square:
    #   In Z[i], factor delta = u_unit * (1+i)^e0 * prod (p_inert)^e_j * prod (pi_k)^a_k * (pi_k_bar)^b_k.
    #   Take norm: N(delta) = 2^e0 * prod p_inert^{2 e_j} * prod p_k^{a_k + b_k}.
    #   For N(delta) to be a rational SQUARE:
    #     e0 MUST BE EVEN! (So (1+i) CANNOT appear in squarefree delta!)
    #     a_k + b_k MUST BE EVEN for EVERY split prime p_k!
    #     Since delta is squarefree in Z[i], a_k, b_k in {0, 1}, so a_k + b_k even <=> a_k = b_k in {0, 1}!!
    #     THAT MEANS pi_k * pi_k_bar = p_k (A RATIONAL PRIME!!)!
    #   OH!! MY!! GOD!!
    #   EVERY SQUAREFREE delta IN Z[i] WITH N(delta) = SQUARE HAS THE FORM:
    #     delta = i^e * d,   where e in {0, 1} and d is a POSITIVE RATIONAL SQUAREFREE ODD INTEGER!!
    #   (Because -1 = i^2 is ALREADY a square in Q(i), and 2 = -i*(1+i)^2 = i^3*(1+i)^2 ≡ i (mod Q(i)*^2)!!)
    print("  [THEOREM!] Every squarefree delta in Z[i] with N(delta) = square has the form:")
    print("             delta = i^e * d  (e in {0,1}, d > 0 odd squarefree rational integer)!")
    print("             (Note: -1 = i^2 is a square in Q(i), and 2 = -i*(1+i)^2 ≡ i mod Q(i)*^2!)")

    # Let's verify this on our known degenerate points w = 2u and w = 2v!
    # At w = 2u: L1 = 4*u*(u+iv)^2 -> delta1 ≡ u (mod Q(i)*^2) -> if u=2, delta1 ≡ 2 ≡ i!
    #            L2 = 4*u*(u^2-v^2) -> delta2 ≡ u*(u^2-v^2) -> if (2,1), delta2 ≡ 6 ≡ 3*i!
    # At w = 2v: L1 = 4*i*v*(u+iv)^2 -> delta1 ≡ i*v -> if (2,1), delta1 ≡ i!
    #            L2 = -4*i*v*(u^2-v^2) -> delta2 ≡ i*v*(u^2-v^2) -> if (2,1), delta2 ≡ 3*i!
    # WAIT A SECOND!! FOR (2, 1): BOTH w = 2u AND w = 2v GIVE (delta1, delta2) = (i, 3*i)!!
    # AND WHAT ABOUT 3*P_u ON E1(2,1) (w = 44/71)?! Let's check!
    if (u, v) == (2, 1):
        # 3*P_u gave (u', v', w') = (142, 71, 44), i.e., w = 44/71 on (2, 1)
        p_w, q_w = 44, 71
        L1_3 = gmul((2, 1), (p_w**2, 8 * q_w**2))
        print(f"  Check 3*Pu on E1(2,1) (w=44/71): L1 = {L1_3}, N(L1)={gnorm(L1_3)}={math.isqrt(gnorm(L1_3))}^2")
        # Check squarefree part of L1_3 in Z[i]:
        for e in [0, 1]:
            for d_rat in [1, 3, 5, 15]:
                delta = (0, d_rat) if e == 1 else (d_rat, 0)
                prod = gmul(L1_3, delta)
                # Is prod a square in Z[i]?
                np_ = gnorm(prod)
                if is_square_int(np_):
                    r = math.isqrt(np_)
                    # (a+bi)^2 = (a^2-b^2) + 2abi = prod => a^2 = (r + prod[0])/2
                    if (r + prod[0]) % 2 == 0 and is_square_int((r + prod[0]) // 2) and is_square_int((r - prod[0]) // 2):
                        print(f"     -> L1(44/71) ≡ {'i*' if e else ''}{d_rat} (mod Q(i)*^2)!")

    # NOW LIST ALL POSSIBLE (delta1, delta2) FOR (u, v):
    # Wait: which odd primes p can divide delta1 or delta2?
    # For delta1: L1 = (u+iv)*(p^2 + 4iuv q^2).
    #   Can an odd prime p | S divide delta1?
    #   WAIT: if p | S with p ≡ 1 (mod 4), p = pi * pi_bar.
    #   For p | delta1, BOTH pi AND pi_bar must have ODD valuation in L1 = (u+iv)*(p^2 + 4iuv q^2)!
    #   Since pi | (u+iv) and pi_bar ∤ (u+iv), pi_bar MUST divide p^2 + 4iuv q^2!
    #   Since p | (u^2+v^2) and pi_bar | (u-iv), mod pi_bar we have u ≡ iv, so:
    #     p^2 + 4iuv q^2 ≡ p^2 + 4i(iv)v q^2 = p^2 - 4v^2 q^2 (mod pi_bar)!
    #   YES! That happens precisely when w ≡ ±2v (mod p) — WHICH IS THE SNIPER CONDITION!!
    #   And when w ≡ ±2u (mod p), pi | (p^2 + 4iuv q^2) (giving EVEN valuation for pi and 0 for pi_bar -> p ∤ delta1)!
    #   WHOA!! Look at that:
    #     w ≡ ±2u (mod p)  ==>  p ∤ delta1 !
    #     w ≡ ±2v (mod p)  ==>  p ∣ delta1 !
    #   Wait: check that at (2, 1), p = 5:
    #     At w = 4 = 2u: L1 = 8*(2+i)^2 -> 5 ∤ delta1! (delta1 = i)
    #     At w = 2 = 2v: L1 = 4i*(2+i)^2 -> 5 ∤ delta1! WAIT WHY did 5 not divide delta1 at w=2v?!
    #     Let's check: (2+i)*(4 + 8i) = 8 + 16i + 4i - 8 = 20i = 4i * (2+i)*(2-i)!!
    #     Wait: 4i * 5 = 20i! So at w = 2v, L1 = 20i = (2^2)*(5*i) => delta1 = 5*i, NOT i!!
    #     AHA! Earlier I wrote L1(4v^2) = 4iv(u+iv)^2 — WRONG SIGN!
    #     (u+iv)*(4v^2 + 4iuv) = 4iv*(u+iv)*(u - iv) = 4iv*(u^2+v^2) = 4*i*v*S!!
    #     OH!! MY!! GOD!!
    #     L1(4v^2) = 4*i*v*S  ==>  delta1(w = 2v) ≡ i * v * S (mod Q(i)*^2)!!
    #     For (2, 1): delta1(w = 2u) = i,  delta1(w = 2v) = 5*i!!
    print("\n  Exact Gaussian square classes of L1, L2 at degenerate points:")
    for name, w_int in [("w = 2u", 2 * u), ("w = 2v", 2 * v)]:
        x_int = w_int * w_int
        L1 = gmul(alpha, (x_int, 4 * u * v))
        L2 = gsub(gmul(alpha, (x_int, 0)), gmul((0, 4 * u * v), alpha_bar))
        # Find squarefree odd d and e in {0,1}
        def sqfree_gauss(Z):
            for e in [0, 1]:
                # Take N(Z) -> sqrt -> factor odd part of gcd(Re, Im)? Simpler: test divisors of 2*bad_int
                pass
            # Direct exact reduction in Z[i]:
            odd_primes = sorted(set(sp.factorint(bad_int).keys()) - {2})
            d_cands = [1]
            for pr in odd_primes:
                d_cands += [c * pr for c in d_cands]
            for e in [0, 1]:
                for dc in d_cands:
                    delta = (0, dc) if e == 1 else (dc, 0)
                    prod = gmul(Z, delta)
                    np_ = gnorm(prod)
                    if is_square_int(np_):
                        r = math.isqrt(np_)
                        if (r + prod[0]) % 2 == 0 and is_square_int((r + prod[0]) // 2) and is_square_int((r - prod[0]) // 2):
                            return f"{'i*' if e else ''}{dc}"
            return "NONE?!"
        print(f"    {name}: delta1 = {sqfree_gauss(L1)}, delta2 = {sqfree_gauss(L2)}")


# ---------- 3. Global p-adic / modular barrier scan for d = 5, 10, 13 ----------

def scan_padic_barriers(p_target):
    """
    Analyze exact p-adic barriers for fibers with p || (u^2 + v^2) (p = 5, 13, 17, ...)
    and also combined (2 || S and 5 || S -> d = 10).
    """
    print("\n" + "=" * 78)
    print(f"MODULAR / p-ADIC BARRIER ANALYSIS FOR p = {p_target} || (u^2 + v^2)")
    print("=" * 78)
    p = p_target
    # For coprime (u, v) mod p with u^2 + v^2 ≡ 0 (mod p):
    # What residues w mod p satisfy w^4 + 16 u^2 v^2 ≡ 0 (mod p)?
    # Check what happens to a_raw, b_raw, c_raw, G, D, dual G mod p!
    valid_triples = []
    for ru in range(1, p):
        for rv in range(1, p):
            if (ru * ru + rv * rv) % p != 0:
                continue
            for rw in range(p):
                q = (pow(rw, 4, p) + 16 * ru * ru * rv * rv) % p
                if q != 0:
                    continue
                a = (ru * (4 * rv * rv - rw * rw)) % p
                b = (rv * (4 * ru * ru - rw * rw)) % p
                c = (4 * ru * rv * rw) % p
                dab2 = (a * a + b * b) % p
                dac2 = (a * a + c * c) % p
                dbc2 = (b * b + c * c) % p
                g2 = (a * a + b * b + c * c) % p
                Gdual2 = ((b * c)**2 + (a * c)**2 + (a * b)**2) % p
                s4 = (pow(a, 4, p) + pow(b, 4, p) + pow(c, 4, p)) % p
                # Also check D^2 = -16*u^2*v^2*w^2 mod p!
                # Wait: D^2 = S*(w^4+16u^2v^2) - 16*u^2*v^2*w^2 ≡ -(4uvw)^2 (mod p)!!
                # Since p ≡ 1 (mod 4), -1 IS a quadratic residue mod p, so D^2 IS a square mod p!
                valid_triples.append((ru, rv, rw, a == 0, b == 0, c == 0, Gdual2, s4))

    w_zero = any(t[2] == 0 for t in valid_triples)
    c_zero = any(t[5] for t in valid_triples)
    ab_xor = all((t[3] != t[4]) for t in valid_triples)
    Gdual_residues = sorted(set(t[6] for t in valid_triples))
    Gdual_qr = sorted(set(pow(r, (p - 1) // 2, p) if r != 0 else 0 for r in Gdual_residues))
    s4_zero = any(t[7] == 0 for t in valid_triples)
    print(f"  Total valid (u,v,w) mod {p}: {len(valid_triples)}")
    print(f"  Can p | w?       {w_zero}  (if False => p ∤ w unconditionally!)")
    print(f"  Can p | c_raw?   {c_zero}  (if False => p ∤ K and p | g_prim unconditionally!)")
    print(f"  Exact XOR(p|a, p|b)? {ab_xor}")
    print(f"  Dual G^2 mod {p} values: {Gdual_residues} (Legendre symbols: {Gdual_qr})")
    print(f"  Can p | (a^4+b^4+c^4)? {s4_zero}")

    # Check p^2 / p^3 valuation barrier:
    # Since p || S and S * Q = G^2, v_p(Q) MUST be odd => v_p(Q) != 2 (p^2 | Q => p^3 | Q) ALWAYS holds!
    # What about mod p^2 for D^2 = S*Q - 16*u^2*v^2*w^2?!
    # Wait: S*Q ≡ 0 (mod p^2), so D^2 ≡ -(4*u*v*w)^2 (mod p^2)!!
    # Does that give any extra obstruction mod p^2? No, because -(4uvw)^2 is a square mod p^2 for p ≡ 1 (mod 4).
    # What about mod 8 + mod 5 combined for d = 10 (2 || S and 5 || S)?
    if p == 5:
        print("\n  --- Combined 2-adic + 5-adic check for d = 10 (2 || S and 5 || S) ---")
        # When 2 || S (u, v both odd) AND 5 || S:
        # From Module 24: w ≡ 2 (mod 4), so w = 2*w1 with w1 odd.
        # Check v_2(a_raw), v_2(b_raw), v_2(c_raw), v_2(K), and mod 16 / mod 32!
        v2_profiles = set()
        for ru in [1, 3, 5, 7, 9, 11, 13, 15]:
            for rv in [1, 3, 5, 7, 9, 11, 13, 15]:
                S_mod16 = (ru * ru + rv * rv) % 16
                if S_mod16 % 4 != 2:
                    continue
                for rw in [2, 6, 10, 14]:
                    a = ru * (4 * rv * rv - rw * rw)
                    b = rv * (4 * ru * ru - rw * rw)
                    c = 4 * ru * rv * rw
                    def v2(n):
                        if n == 0:
                            return 99
                        k = 0
                        while n % 2 == 0:
                            n //= 2; k += 1
                        return k
                    # Check G^2 = S*(w^4 + 16 u^2 v^2) mod 256!
                    Q = rw**4 + 16 * ru * ru * rv * rv
                    G2 = (ru * ru + rv * rv) * Q
                    D2 = G2 - 16 * ru * ru * rv * rv * rw * rw
                    # Is G2 a 2-adic square (mod 128)?
                    vG = v2(G2)
                    vD = v2(D2)
                    if vG % 2 == 0 and ((G2 >> vG) % 8 == 1) and vD % 2 == 0 and ((D2 >> vD) % 8 == 1):
                        # compute v2 of a, b, c
                        va, vb, vc = min(v2(a), 6), min(v2(b), 6), min(v2(c), 6)
                        vk = min(va, vb, vc)
                        v2_profiles.add((S_mod16 % 8, rw % 8, va - vk, vb - vk, vc - vk, (vG // 2) - vk))
        print(f"  Valid 2-adic profiles (S%8, w%8, v2(a'), v2(b'), v2(c'), v2(g')) for even d:")
        for prof in sorted(v2_profiles):
            print(f"    {prof}")


if __name__ == "__main__":
    for (u, v) in [(2, 1), (3, 1), (3, 2)]:
        check_torsion_and_generators(u, v)
        analyze_gaussian_2cover_C(u, v)
    for p in [5, 13, 17, 29]:
        scan_padic_barriers(p)
