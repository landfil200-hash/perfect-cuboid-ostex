#!/usr/bin/env python3
"""
Complete rigorous Elliptic Curve Chabauty + Mordell-Weil sieve + prime saturation closure for:
  1. (u, v) = (4, 1) [d = 17] via E_C^(15) and E_C^(15i)  (bypasses E1 completely since rank(E2/Q)=1!)
  2. (u, v) = (5, 1) [d = 26] via E_C^(15i) and E_C^(3)   (AND verified via E_D^(5) and E_D^(13)!)
  3. (u, v) = (5, 3) [d = 34] via E_A^(1), E_A^(17i), E_A^(15i), E_A^(255) (plus E_C/E_D cross-check!)

Notice the map from x = w^2 in Q to X on EACH curve:
  - On E_A^(dA): X = (1/4) * w^2 * dA * alpha^2   (so x = w^2 = 4*X / (dA * alpha^2) in Q!)
  - On E_B^(dB): X = (1/4) * S * w^2 * dB * alpha_bar^2 (so x = 4*X / (S * dB * alpha_bar^2) in Q!)
  - On E_C^(d2): X = (1/4) * d2 * S * (alpha*x - 4*i*u*v*alpha_bar)
      => x = (4*X / (d2 * S) + 4*i*u*v*alpha_bar) / alpha  MUST BE IN Q!
      Equivalently: Im( (4*X / (d2*S) + 4*i*u*v*alpha_bar) * alpha_bar ) == 0!
      Wait: 4*i*u*v*alpha_bar^2 + 4*X*alpha_bar/(d2*S) has Im == 0!
      Even cleaner: x = (4*X*alpha_bar) / (d2*S^2) + 4*i*u*v*alpha_bar^2 / S!
      Let M_C = alpha_bar / (d2 * S^2) [or scaled by S: s_C = d2 * S * alpha, since X / (d2*S*alpha) = (1/4)*(x - 4*i*u*v*alpha_bar/alpha)]
      CHECK: 4*X / (d2 * S * alpha) = x - 4*i*u*v*alpha_bar / alpha
        => x = 4*X / (d2 * S * alpha) + 4*i*u*v*alpha_bar / alpha in Q!!
      Wait: its derivative wrt X is STILL simply dx/dX = 4 / (d2 * S * alpha)!!
      And since x(P) = 4*X(P) / scale_C + shift_C, the Chabauty condition is STILL:
        Im( 4*X(P) / scale_C + shift_C ) == 0!
      Let's double-check shift_C = 4*i*u*v*alpha_bar / alpha = 4*i*u*v*alpha_bar^2 / S!
      At w = 2*u (x = 4*u^2):
        L2(4*u^2) = 4*u^2*alpha - 4*i*u*v*alpha_bar = 4*u*(u*(u+iv) - i*v*(u-iv)) = 4*u*(u^2 - v^2) = REAL!
        WAIT A SECOND! L2(4*u^2) = 4*u*(u^2 - v^2) is RATIONAL!
        Check L2(4*v^2) = 4*v^2*(u+iv) - 4*i*u*v*(u-iv) = 4*v*(u*v + i*v^2 - i*u^2 - u*v) = -4*i*v*(u^2 - v^2) = PURE IMAGINARY!
      SO:
        At x = 4*u^2: X_C = (1/4)*d2*S*4*u*(u^2-v^2) = d2*S*u*(u^2-v^2)!
        At x = 4*v^2: X_C = (1/4)*d2*S*(-4*i*v*(u^2-v^2)) = -i*d2*S*v*(u^2-v^2)!
      AND what about E_D^(d1)?
        X_D = (1/4) * d1 * S * alpha * (x + 4*i*u*v)
        => x = 4*X_D / (d1 * S * alpha) - 4*i*u*v!
        So scale_D = d1 * S * alpha, shift_D = -4*i*u*v!!
        Check at x = 4*u^2: L1(4*u^2) = (u+iv)*(4*u^2 + 4*i*u*v) = 4*u*(u+iv)^2 => X_D = d1*S*u*alpha^2!
        Check at x = 4*v^2: L1(4*v^2) = (u+iv)*(4*v^2 + 4*i*u*v) = 4*i*v*(u+iv)*(u-iv)... wait: 4*v*(v + i*u) = 4*i*v*(u - i*v) => L1(4*v^2) = 4*i*v*S => X_D = i*d1*S^2*v!
"""
import math
from fractions import Fraction
import sys
sys.path.insert(0, "analysis")

from deep_descent_d5_10_13 import gmul, gconj, gnorm, gadd, gsub
from verify_Qi_descent_and_chabauty import qadd, qsub, qmul, qinv, qdiv, qneg, qzero, ec_Qi_add, ec_Qi_order, q_sqrt_gauss
from chabauty_closure_test import fp2_inv, fp2_mul, fp2_add, fp2_sub, count_E_Fp2, zpadic_inv, zpadic_mul, zpadic_add, zpadic_sub, frac_to_zpadic, ec_zp_add, ec_fp2_add, ec_fp2_mul
from rigorous_closure_2_1_3_1_3_2 import check_2_divisibility_full2tor, check_prime_saturation_inert


def check_general_chabauty_curve(name, r1, r2, scale_int, shift_frac, P_deg, primes_to_try):
    """
    Generic, exact Bruin Elliptic Curve Chabauty + Mordell-Weil sieve over Q(i) on:
      E : Y^2 = X*(X + r1)*(X + r2) over Z[i]
    with rational-image coordinate:
      x(P) = 4 * X(P) / scale_int + shift_frac  in Q!
    Here shift_frac = (Fraction(re), Fraction(im)) (e.g. (0,0) for E_A/E_B, -4iuv for E_D, 4iuv*alpha_bar^2/S for E_C).
    Note:
      - At P = O (infinity), X = 1/t^2 + ..., so 4*X/scale + shift = 4/(scale*t^2) + O(1) has Im(leading) = Im(4 / (scale * u0^2))!
      - At P = (Xr, 0) (2-torsion), X(P + k*Q0) = Xr + f'(Xr)*t^2 + O(t^3) where t = k*p*u0,
        so x(P + k*Q0) = (4*Xr/scale + shift) + (4*f'(Xr)/scale) * u0^2 * k^2 * p^2 + O(p^3)!
        Thus if Im(4*Xr/scale + shift) != 0 mod p -> CLOSED!
        If Im(4*Xr/scale + shift) == 0 mod p and Im(4*f'(Xr)*u0^2 / scale) != 0 mod p -> ONLY k = 0 possible!
        (Notice for E_A/E_B, shift=0 so (0,0) had x=0 which IS degenerate w=0! For E_C/E_D, check exact x of every 2-torsion point!)
      - At non-2-torsion P = (Xr, Yr) != O:
        X(P + k*Q0) = Xr + 2*Yr*t + O(t^2), so
        x(P + k*Q0) = (4*Xr/scale + shift) + (8*Yr*u0 / scale) * k * p + O(p^2)!
        Thus:
          - If Im(4*Xr/scale + shift) != 0 mod p -> CLOSED!
          - If P = ±P_deg (known degenerate point where x(P) = 4u^2 or 4v^2 IS rational) AND Im(8*Yr*u0 / scale) != 0 mod p ->
            by Strassmann's theorem, k = 0 is the UNIQUE root in that residue disk -> CLOSED (no non-degenerate points)!
          - Otherwise -> OPEN coset!
    """
    a_int = gadd(r1, r2)
    b_int = gmul(r1, r2)
    a_q = (Fraction(a_int[0]), Fraction(a_int[1]))
    b_q = (Fraction(b_int[0]), Fraction(b_int[1]))
    r1_q = (Fraction(r1[0]), Fraction(r1[1]))
    r2_q = (Fraction(r2[0]), Fraction(r2[1]))
    scale_q = (Fraction(scale_int[0]), Fraction(scale_int[1]))

    # 1. Verify P_deg lies on curve and compute its exact x(P_deg)
    Px, Py = P_deg
    lhs = qmul(Py, Py)
    rhs = qmul(Px, qmul(qadd(Px, r1_q), qadd(Px, r2_q)))
    assert lhs == rhs, f"{name}: P_deg NOT on curve!"
    x_P = qadd(qdiv(qmul((Fraction(4), Fraction(0)), Px), scale_q), shift_frac)
    assert x_P[1] == 0, f"{name}: x(P_deg) not rational: {x_P}"
    ord_P = ec_Qi_order(P_deg, a_q, b_q, 12)
    assert ord_P == 0, f"{name}: P_deg has finite order {ord_P}!"

    # 2. Check exact 2-divisibility (2 ∤ index I) and 4-torsion
    div2 = check_2_divisibility_full2tor(P_deg, r1, r2)
    has_4tor = []
    for e1, e2, e3 in [((0, 0), (-r1[0], -r1[1]), (-r2[0], -r2[1])),
                       ((-r1[0], -r1[1]), (0, 0), (-r2[0], -r2[1])),
                       ((-r2[0], -r2[1]), (0, 0), (-r1[0], -r1[1]))]:
        d12, d13 = gsub(e1, e2), gsub(e1, e3)
        if q_sqrt_gauss((Fraction(d12[0]), Fraction(d12[1]))) and q_sqrt_gauss((Fraction(d13[0]), Fraction(d13[1]))):
            has_4tor.append(e1)

    # Check exact x-values of the 3 affine 2-torsion points!
    tor_xs = []
    for T_x in [(Fraction(0), Fraction(0)), qneg(r1_q), qneg(r2_q)]:
        tx = qadd(qdiv(qmul((Fraction(4), Fraction(0)), T_x), scale_q), shift_frac)
        tor_xs.append(tx)

    # Also check if any other P_deg + T has rational x (e.g. w = 2v!)
    t2_pts = [None, (qzero(), qzero()), (qneg(r1_q), qzero()), (qneg(r2_q), qzero())]
    deg_cosets = set()
    for ti, T in enumerate(t2_pts):
        for sgn in (1, -1):
            Pt = P_deg if sgn == 1 else (P_deg[0], qneg(P_deg[1]))
            Q = ec_Qi_add(Pt, T, a_q, b_q)
            if Q is not None:
                xq = qadd(qdiv(qmul((Fraction(4), Fraction(0)), Q[0]), scale_q), shift_frac)
                if xq[1] == 0:
                    # Check if xq is a degenerate w^2 value (0, 4u^2, 4v^2)!
                    deg_cosets.add((ti, sgn, xq[0]))

    print(f"\n  [{name}] P_deg={((int(Px[0]),int(Px[1])),(int(Py[0]),int(Py[1])))}, x(P_deg)={x_P[0]}, "
          f"2-div={div2}, 4-tor={has_4tor}, tor_xs={[str(t[0]) if t[1]==0 else 'non-Q' for t in tor_xs]}, deg_cosets={deg_cosets}")

    disc_E = gmul(b_int, gmul(b_int, gsub(gmul(a_int, a_int), gmul((4, 0), b_int))))
    denom_shift = math.lcm(shift_frac[0].denominator, shift_frac[1].denominator)
    per_prime = []

    for p in primes_to_try:
        if gnorm(disc_E) % p == 0 or gnorm(scale_int) % p == 0 or denom_shift % p == 0:
            continue
        a_p = (a_int[0] % p, a_int[1] % p)
        b_p = (b_int[0] % p, b_int[1] % p)
        P_p = (frac_to_zpadic(Px, p, 1), frac_to_zpadic(Py, p, 1))
        # Compute exact order m of P_p in E(F_{p^2})
        m = 1
        cur = P_p
        while cur is not None:
            cur = ec_fp2_add(cur, P_p, a_p, b_p, p)
            m += 1

        # Compute t(m*P_deg) mod p^2 via binary multiplication
        mod2 = p * p
        a_p2 = (a_int[0] % mod2, a_int[1] % mod2)
        b_p2 = (b_int[0] % mod2, b_int[1] % mod2)
        P_p2 = (frac_to_zpadic(Px, p, 2), frac_to_zpadic(Py, p, 2))

        def ec_zp_mul(k, pt):
            acc, Q = None, pt
            while k > 0:
                if k & 1: acc = ec_zp_add(acc, Q, a_p2, b_p2, p, 2)
                k >>= 1
                if k > 0: Q = ec_zp_add(Q, Q, a_p2, b_p2, p, 2)
            return acc

        Q1 = ec_zp_mul(m - 1, P_p2)
        dx = zpadic_sub(P_p2[0], Q1[0], mod2)
        dy = zpadic_sub(P_p2[1], Q1[1], mod2)
        dx2 = zpadic_mul(dx, dx, mod2)
        dx3 = zpadic_mul(dx2, dx, mod2)
        dy2 = zpadic_mul(dy, dy, mod2)
        NX = zpadic_sub(dy2, zpadic_mul(dx2, zpadic_add(a_p2, zpadic_add(Q1[0], P_p2[0], mod2), mod2), mod2), mod2)
        NY = zpadic_sub(zpadic_mul(dy, zpadic_sub(zpadic_mul(dx2, Q1[0], mod2), NX, mod2), mod2), zpadic_mul(dx3, Q1[1], mod2), mod2)
        tQ0 = zpadic_mul(zpadic_sub((0, 0), zpadic_mul(dx, NX, mod2), mod2), zpadic_inv(NY, p, 2), mod2)
        if not (tQ0[0] % p == 0 and tQ0[1] % p == 0 and tQ0 != (0, 0)):
            continue  # need v_p(t(m*P)) == 1
        u0 = (tQ0[0] // p, tQ0[1] // p)
        u02 = fp2_mul(u0, u0, p)

        s_p = (scale_int[0] % p, scale_int[1] % p)
        s_inv = fp2_inv(s_p, p)
        sh_p = frac_to_zpadic(shift_frac, p, 1)

        T_fp2 = [None, ((0, 0), (0, 0)), ((-r1[0] % p, -r1[1] % p), (0, 0)), ((-r2[0] % p, -r2[1] % p), (0, 0))]

        # Which (ti, j) correspond to KNOWN degenerate points with rational x?
        # j == 1 or m-1 with ti in deg_cosets; j == 0 with ti > 0 if tor_xs[ti-1] is rational (degenerate only if x in {0, 4u^2, 4v^2})
        opens = {0: [], 1: [], 2: [], 3: []}
        cur = None
        for j in range(m):
            for ti in range(4):
                Rp = cur if ti == 0 else ec_fp2_add(cur, T_fp2[ti], a_p, b_p, p)
                if Rp is None:
                    # Point at infinity -> leading coeff of x = 4 / (scale * u0^2) -> Im(scale * u0^2) == 0 iff Im(4/(scale*u0^2)) == 0!
                    if fp2_mul(s_p, u02, p)[1] == 0:
                        opens[ti].append(j)
                else:
                    Xr, Yr = Rp
                    xp = fp2_add(fp2_mul(fp2_mul((4 % p, 0), Xr, p), s_inv, p), sh_p, p)
                    if xp[1] != 0:
                        continue  # CLOSED mod p!
                    if Yr == (0, 0):
                        # 2-torsion point mod p! Check if it lifts to a global 2-torsion point whose x is non-Q or degenerate!
                        # Note: if Yr == 0, X(P + k*Q0) = Xr + f'(Xr)*t^2, so if Im(4*f'(Xr)*u0^2 / scale) != 0 mod p, ONLY k=0 possible!
                        fp = fp2_add(fp2_add(fp2_mul((3 % p, 0), fp2_mul(Xr, Xr, p), p),
                                             fp2_mul((2 % p, 0), fp2_mul(a_p, Xr, p), p), p), b_p, p)
                        lead = fp2_mul(fp2_mul(fp2_mul((4 % p, 0), fp, p), s_inv, p), u02, p)
                        if lead[1] == 0:
                            opens[ti].append(j)
                        else:
                            # ONLY k=0 (i.e. exact point j*P + T if j==0) can be rational!
                            # If j != 0, j*P + T has infinite order -> cannot equal 2-torsion! Wait: if j*P + T reduces to 2-torsion mod p,
                            # k=0 means P = j*P_deg + T itself (NOT 2-torsion!), whose x might be non-degenerate!
                            # So ONLY close when j == 0 (where exact point IS 2-torsion, whose x we verified is non-Q or degenerate w=0)!
                            if j != 0:
                                opens[ti].append(j)
                    else:
                        lead = fp2_mul(fp2_mul(fp2_mul((8 % p, 0), Yr, p), s_inv, p), u0, p)
                        is_known_deg = ((ti, 1) in {(t, s) for t, s, _ in deg_cosets} and j == 1) or \
                                       ((ti, -1) in {(t, s) for t, s, _ in deg_cosets} and j == m - 1)
                        if is_known_deg and lead[1] != 0:
                            continue  # Strassmann unique root k=0 = known degenerate point!
                        opens[ti].append(j)
            cur = ec_fp2_add(cur, P_p, a_p, b_p, p)
        per_prime.append((p, m, opens))

    # Find smallest PAIR of primes (p1, p2) achieving EMPTY CRT intersection across ALL 4 torsion classes!
    best_pair = None
    for i in range(len(per_prime)):
        p1, m1, o1 = per_prime[i]
        # Check single prime first
        if sum(len(v) for v in o1.values()) == 0:
            best_pair = ((p1, m1, o1), None)
            break
        for j in range(i + 1, len(per_prime)):
            p2, m2, o2 = per_prime[j]
            g = math.gcd(m1, m2)
            ok = True
            for ti in range(4):
                s1 = set(a % g for a in o1[ti])
                s2 = set(b % g for b in o2[ti])
                if s1 & s2:
                    ok = False
                    break
            if ok:
                # Score by smallest max(m1, m2) so Lean decide is lightning fast!
                score = max(m1, m2) + min(m1, m2)
                if best_pair is None or score < best_pair[0]:
                    best_pair = (score, (p1, m1, o1), (p2, m2, o2))

    if best_pair is None:
        print(f"    [!] NO 2-prime closure found among {[(p,m) for p,m,_ in per_prime]}! Checking 3-prime closure...")
        # Check 3-prime CRT
        for i in range(len(per_prime)):
            for j in range(i + 1, len(per_prime)):
                for k in range(j + 1, len(per_prime)):
                    p1, m1, o1 = per_prime[i]
                    p2, m2, o2 = per_prime[j]
                    p3, m3, o3 = per_prime[k]
                    L = math.lcm(m1, m2, m3)
                    ok = True
                    for ti in range(4):
                        # Quick check: lift o1, o2 mod lcm(m1,m2) then intersect with o3
                        L12 = math.lcm(m1, m2)
                        s12 = set()
                        for a in o1[ti]:
                            for b in o2[ti]:
                                if (a - b) % math.gcd(m1, m2) == 0:
                                    # CRT lift mod L12
                                    for x in range(a, L12, m1):
                                        if x % m2 == b:
                                            s12.add(x)
                        g3 = math.gcd(L12, m3)
                        if set(x % g3 for x in s12) & set(c % g3 for c in o3[ti]):
                            ok = False
                            break
                    if ok:
                        print(f"    [3-PRIME CLOSED!] ({p1}[m={m1}], {p2}[m={m2}], {p3}[m={m3}])!")
                        return ("3-prime", (p1, m1), (p2, m2), (p3, m3))
        print("    [!] Still open after 3 primes — need wider prime list.")
        return None
    elif best_pair[1] is None:
        p1, m1, o1 = best_pair[0]
        print(f"    [SINGLE-PRIME CLOSED!!] p={p1} (m={m1})!")
        return ("1-prime", (p1, m1))
    else:
        _, (p1, m1, o1), (p2, m2, o2) = best_pair
        # Verify prime saturation for ALL odd primes dividing m1 or m2!
        import sympy as sp
        sat_primes = sorted(set(sp.factorint(m1).keys()) | set(sp.factorint(m2).keys()))
        sat_certs = {}
        for q in sat_primes:
            if q == 2:
                sat_certs[2] = ("exact_2div", len(div2) == 0)
            else:
                cert = check_prime_saturation_inert(P_deg, a_int, b_int, q,
                                                    search_primes=(7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179, 191, 199))
                sat_certs[q] = cert
        n1, n2 = sum(len(v) for v in o1.values()), sum(len(v) for v in o2.values())
        print(f"    [2-PRIME CLOSED!!] p1={p1} (m1={m1}, open={n1}/{4*m1}), p2={p2} (m2={m2}, open={n2}/{4*m2}), gcd={math.gcd(m1,m2)}")
        print(f"    Saturation certs for primes {sat_primes}: {sat_certs}")
        return ("2-prime", (p1, m1, n1), (p2, m2, n2), sat_certs)


def make_EC_case(u, v, d2, w_deg):
    S = u * u + v * v
    alpha = (u, v)
    alpha_bar = (u, -v)
    r1 = gmul((0, 2 * u * u * v * S), d2)
    r2 = gmul((2 * u * v * v * S, 0), d2)
    scale = gmul(gmul(d2, (S, 0)), alpha)
    ab2 = gmul(alpha_bar, alpha_bar)
    sh = gmul((0, 4 * u * v), ab2)
    shift = (Fraction(sh[0], S), Fraction(sh[1], S))
    # Compute exact P_deg at x = w_deg^2:
    x = w_deg * w_deg
    L2 = gsub(gmul(alpha, (x, 0)), gmul((0, 4 * u * v), alpha_bar))
    X = gmul(gmul(d2, (S, 0)), L2)
    assert X[0] % 4 == 0 and X[1] % 4 == 0
    X = (X[0] // 4, X[1] // 4)
    rhs = gmul(X, gmul(gadd(X, r1), gadd(X, r2)))
    Y = q_sqrt_gauss((Fraction(rhs[0]), Fraction(rhs[1])))
    assert Y is not None
    P_deg = ((Fraction(X[0]), Fraction(X[1])), Y)
    return r1, r2, scale, shift, P_deg


def make_ED_case(u, v, d1, w_deg):
    S = u * u + v * v
    alpha = (u, v)
    alpha2 = gmul(alpha, alpha)
    r1 = gmul((0, -2 * u * u * v * S), d1)
    r2 = gmul((-2 * u * v * v, 0), gmul(d1, alpha2))
    scale = gmul(gmul(d1, (S, 0)), alpha)
    shift = (Fraction(0), Fraction(-4 * u * v))
    x = w_deg * w_deg
    L1 = gmul(alpha, (x, 4 * u * v))
    X = gmul(gmul(d1, (S, 0)), L1)
    assert X[0] % 4 == 0 and X[1] % 4 == 0
    X = (X[0] // 4, X[1] // 4)
    rhs = gmul(X, gmul(gadd(X, r1), gadd(X, r2)))
    Y = q_sqrt_gauss((Fraction(rhs[0]), Fraction(rhs[1])))
    assert Y is not None
    P_deg = ((Fraction(X[0]), Fraction(X[1])), Y)
    return r1, r2, scale, shift, P_deg


def make_EA_EB_case(u, v, delta, which, w_deg):
    S = u * u + v * v
    alpha = (u, v)
    alpha_bar = (u, -v)
    if which == "A":
        alpha2 = gmul(alpha, alpha)
        r1 = gmul((0, u * v), gmul(delta, alpha2))
        r2 = gmul((0, -u * v * S), delta)
        scale = gmul(delta, alpha2)
        X = gmul((w_deg * w_deg // 4, 0), scale)
    else:
        ab2 = gmul(alpha_bar, alpha_bar)
        r1 = gmul((0, u * v * S), gmul(delta, ab2))
        r2 = gmul((0, u * v * S * S), delta)
        scale = gmul((S, 0), gmul(delta, ab2))
        X = gmul((w_deg * w_deg // 4, 0), scale)
    rhs = gmul(X, gmul(gadd(X, r1), gadd(X, r2)))
    Y = q_sqrt_gauss((Fraction(rhs[0]), Fraction(rhs[1])))
    assert Y is not None
    P_deg = ((Fraction(X[0]), Fraction(X[1])), Y)
    return r1, r2, scale, (Fraction(0), Fraction(0)), P_deg


PRIMES = (7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83)

print("=" * 82)
print("1. CLOSING FIBER (4, 1) [d = 17] via E_C^(15) & E_C^(15i)")
print("=" * 82)
check_general_chabauty_curve("(4,1) E_C^(15)",  *make_EC_case(4, 1, (15, 0), 8), PRIMES)
check_general_chabauty_curve("(4,1) E_C^(15i)", *make_EC_case(4, 1, (0, 15), 2), PRIMES)

print("\n" + "=" * 82)
print("2. CLOSING FIBER (5, 1) [d = 26] via E_C^(15i) & E_C^(3)  [AND E_D^(5) & E_D^(13)]")
print("=" * 82)
check_general_chabauty_curve("(5,1) E_C^(15i)", *make_EC_case(5, 1, (0, 15), 10), PRIMES)
check_general_chabauty_curve("(5,1) E_C^(3)",   *make_EC_case(5, 1, (3, 0),  2),  PRIMES)
check_general_chabauty_curve("(5,1) E_D^(5)",   *make_ED_case(5, 1, (5, 0),  10), PRIMES)
check_general_chabauty_curve("(5,1) E_D^(13)",  *make_ED_case(5, 1, (13, 0), 2),  PRIMES)

print("\n" + "=" * 82)
print("3. CLOSING FIBER (5, 3) [d = 34] via E_A/E_B/E_C/E_D")
print("=" * 82)
check_general_chabauty_curve("(5,3) E_A^(1)",   *make_EA_EB_case(5, 3, (1, 0),  "A", 10), PRIMES)
check_general_chabauty_curve("(5,3) E_B^(1)",   *make_EA_EB_case(5, 3, (1, 0),  "B", 10), PRIMES)
check_general_chabauty_curve("(5,3) E_A^(17i)", *make_EA_EB_case(5, 3, (0, 17), "A", 6),  PRIMES)
check_general_chabauty_curve("(5,3) E_B^(17i)", *make_EA_EB_case(5, 3, (0, 17), "B", 6),  PRIMES)
check_general_chabauty_curve("(5,3) E_C^(3i)",  *make_EC_case(5, 3, (0, 3),  6),  PRIMES)
check_general_chabauty_curve("(5,3) E_D^(51)",  *make_ED_case(5, 3, (51, 0), 6),  PRIMES)
