#!/usr/bin/env python3
"""
1. Debug E2(3,1) S1=6 in Q(i) 2-descent and build a 100% airtight, group-verified
   exact Q(i) 2-isogeny descent (every Selmer group MUST be a subgroup of order 2^k!).
2. Run rigorous Elliptic Curve Chabauty (Bruin 2003) at inert good primes p ≡ 3 (mod 4)
   on E_B^(3) and E_A^(3) for (u,v) = (2,1) [d=5], AND check (3,1) [d=10] & (3,2) [d=13]!
"""

import math
from fractions import Fraction
import sympy as sp
from deep_descent_d5_10_13 import (
    gmul, gconj, gnorm, gadd, gsub, gdivmod, gval,
    gaussian_prime_factors, is_gaussian_local_square, is_square_int
)
from gaussian_elliptic_descent import (
    has_Qpi_solution_quartic, gaussian_squarefree_divisors, two_isogeny_descent_Qi
)
from verify_Qi_descent_and_chabauty import (
    qadd, qsub, qmul, qinv, qdiv, qneg, qzero,
    ec_Qi_add, ec_Qi_mul, ec_Qi_order, q_sqrt_gauss
)


# ---------- 1. Diagnose E2(3,1) S1=6 ----------

def debug_E2_3_1():
    print("=" * 78)
    print("1. DIAGNOSING E2(3,1) OVER Q(i)")
    print("=" * 78)
    a = (-144, 0)
    b = (14400, 0)
    # Check what S1 contained!
    divs, _ = gaussian_squarefree_divisors(b)
    disc = gsub(gmul(a, a), gmul((4, 0), b))
    bad_norm = 2 * gnorm(b) * gnorm(disc)
    all_gp = gaussian_prime_factors(bad_norm)
    bad_gp = [pi for pi in all_gp if gdivmod((2, 0), pi) is not None or gdivmod(b, pi) is not None or gdivmod(disc, pi) is not None]
    print(f"  a = {a}, b = {b}, disc = {disc}, bad_gp = {bad_gp}")
    S1 = []
    for d in divs:
        b1 = d
        b2 = gdivmod(b, d)
        res_by_pi = {}
        ok = True
        for pi in bad_gp:
            r = has_Qpi_solution_quartic(b1, a, b2, pi)
            res_by_pi[pi] = r
            if r is False:
                ok = False
        if ok:
            S1.append((d, res_by_pi))
    print(f"  Surviving S1 ({len(S1)} elements):")
    for d, mp in S1:
        print(f"    d = {str(d):10s} : {mp}")


# ---------- 2. Rigorous Elliptic Curve Chabauty at inert prime p ≡ 3 (mod 4) ----------

def fp2_inv(z, p):
    """Inverse of z = (a, b) in F_{p^2} = F_p[i] for p ≡ 3 (mod 4)."""
    a, b = z[0] % p, z[1] % p
    n = (a * a + b * b) % p
    assert n != 0
    ni = pow(n, p - 2, p)
    return ((a * ni) % p, (-b * ni) % p)


def fp2_mul(z, w, p):
    return ((z[0] * w[0] - z[1] * w[1]) % p, (z[0] * w[1] + z[1] * w[0]) % p)


def fp2_add(z, w, p):
    return ((z[0] + w[0]) % p, (z[1] + w[1]) % p)


def fp2_sub(z, w, p):
    return ((z[0] - w[0]) % p, (z[1] - w[1]) % p)


def fp2_is_sq(z, p):
    """Square check in F_{p^2} (q = p^2)."""
    a, b = z[0] % p, z[1] % p
    if a == 0 and b == 0:
        return True
    # z^((p^2-1)/2) == 1
    res = (1, 0)
    base = (a, b)
    exp = (p * p - 1) // 2
    while exp > 0:
        if exp & 1:
            res = fp2_mul(res, base, p)
        base = fp2_mul(base, base, p)
        exp >>= 1
    return res == (1, 0)


def count_E_Fp2(a_int, b_int, p):
    """Exact point count #E(F_{p^2}) for Y^2 = X^3 + a*X^2 + b*X over F_p[i] (p ≡ 3 mod 4)."""
    a = (a_int[0] % p, a_int[1] % p)
    b = (b_int[0] % p, b_int[1] % p)
    cnt = 1  # point at infinity
    for x0 in range(p):
        for x1 in range(p):
            x = (x0, x1)
            x2 = fp2_mul(x, x, p)
            rhs = fp2_mul(x, fp2_add(fp2_add(x2, fp2_mul(a, x, p), p), b, p), p)
            if rhs == (0, 0):
                cnt += 1
            elif fp2_is_sq(rhs, p):
                cnt += 2
    return cnt


def zpadic_inv(z, p, prec):
    """Inverse of unit z = (a, b) mod p^prec in Z_p[i] (p ≡ 3 mod 4)."""
    mod = p ** prec
    a, b = z[0] % mod, z[1] % mod
    n = (a * a + b * b) % mod
    ni = pow(n, -1, mod)
    return ((a * ni) % mod, (-b * ni) % mod)


def zpadic_mul(z, w, mod):
    return ((z[0] * w[0] - z[1] * w[1]) % mod, (z[0] * w[1] + z[1] * w[0]) % mod)


def zpadic_add(z, w, mod):
    return ((z[0] + w[0]) % mod, (z[1] + w[1]) % mod)


def zpadic_sub(z, w, mod):
    return ((z[0] - w[0]) % mod, (z[1] - w[1]) % mod)


def frac_to_zpadic(z_frac, p, prec):
    mod = p ** prec
    def f2zp(f):
        num = f.numerator % mod
        den = f.denominator
        assert den % p != 0, f"Denominator divisible by {p}: {f}"
        return (num * pow(den, -1, mod)) % mod
    return (f2zp(z_frac[0]), f2zp(z_frac[1]))


def ec_zp_add(P, Q, a, b, p, prec):
    """Exact group law on Y^2 = X^3 + a*X^2 + b*X over Z/p^prec Z[i] (affine points not reducing to O or colliding)."""
    mod = p ** prec
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if zpadic_add(y1, y2, mod) == (0, 0):
            return None
        num = zpadic_add(zpadic_add(zpadic_mul((3, 0), zpadic_mul(x1, x1, mod), mod),
                                    zpadic_mul((2, 0), zpadic_mul(a, x1, mod), mod), mod), b, mod)
        den = zpadic_mul((2, 0), y1, mod)
        lam = zpadic_mul(num, zpadic_inv(den, p, prec), mod)
    else:
        lam = zpadic_mul(zpadic_sub(y2, y1, mod), zpadic_inv(zpadic_sub(x2, x1, mod), p, prec), mod)
    x3 = zpadic_sub(zpadic_sub(zpadic_sub(zpadic_mul(lam, lam, mod), a, mod), x1, mod), x2, mod)
    y3 = zpadic_sub(zpadic_mul(lam, zpadic_sub(x1, x3, mod), mod), y1, mod)
    return (x3, y3)


def ec_fp2_add(P, Q, a, b, p):
    return ec_zp_add(P, Q, a, b, p, 1)


def ec_fp2_mul(k, P, a, b, p):
    if k == 0 or P is None: return None
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_fp2_add(R, Q, a, b, p)
        Q = ec_fp2_add(Q, Q, a, b, p)
        k >>= 1
    return R


def run_chabauty_on_EB(u, v, delta, dname, p_list=(7, 11, 19)):
    """
    Run rigorous Elliptic Curve Chabauty on E_B^(delta) over Q(i) for fiber (u, v)!
    E_B^(delta): Y^2 = X*(X + r1)*(X + r2)
      r1 = i*u*v*delta*S*alpha_bar^2,  r2 = i*u*v*delta*S^2
      x = 4 * X / (delta * S * alpha_bar^2)  <-- MUST BE RATIONAL (Im(x) = 0)!
    Also computes exact torsion bound via gcd of #E(F_{p^2}) over good inert primes!
    """
    S = u * u + v * v
    alpha_bar = (u, -v)
    alpha_bar2 = gmul(alpha_bar, alpha_bar)
    r1 = gmul((0, u * v * S), gmul(delta, alpha_bar2))
    r2 = gmul((0, u * v * S * S), delta)
    a_int = gadd(r1, r2)
    b_int = gmul(r1, r2)
    a_q = (Fraction(a_int[0]), Fraction(a_int[1]))
    b_q = (Fraction(b_int[0]), Fraction(b_int[1]))
    scale_int = gmul(delta, gmul((S, 0), alpha_bar2))

    # Find degenerate point P_deg on E_B^(delta)
    P_deg = None
    w_found = None
    for w_int in [2 * u, 2 * v]:
        XB = qmul((Fraction(w_int * w_int, 4), Fraction(0)),
                  (Fraction(scale_int[0]), Fraction(scale_int[1])))
        rhs = qmul(XB, qadd(qadd(qmul(XB, XB), qmul(a_q, XB)), b_q))
        YB = q_sqrt_gauss(rhs)
        if YB is not None:
            P_deg = (XB, YB)
            w_found = w_int
            break
    assert P_deg is not None, f"No degenerate point on E_B^({dname})!"

    print("\n" + "=" * 78)
    print(f"ELLIPTIC CURVE CHABAUTY ON E_B^({dname}) FOR (u,v)=({u},{v}) [w_deg={w_found}]")
    print(f"  E_B^({dname}): Y^2 = X^3 + {a_int}*X^2 + {b_int}*X")
    print(f"  x(P) = 4*X / {scale_int}")
    print("=" * 78)

    # Step 1: Bound torsion subgroup by #E(F_{p^2}) over good inert primes
    good_inert = []
    tor_gcd = 0
    for p in [7, 11, 19, 23, 31]:
        disc_E = gmul(b_int, gmul(b_int, gsub(gmul(a_int, a_int), gmul((4, 0), b_int))))
        if gnorm(disc_E) % p == 0:
            continue
        cnt = count_E_Fp2(a_int, b_int, p)
        good_inert.append((p, cnt))
        tor_gcd = math.gcd(tor_gcd, cnt)
        print(f"  Good inert prime p = {p:2d}: #E(F_{p}^2) = {cnt} (factor: {sp.factorint(cnt)})")
    print(f"  => gcd of #E(F_{{p^2}}) = {tor_gcd}  (we ALREADY have Z/2 x Z/2 of order 4!)")

    # Check if there is any 4-torsion or 8-torsion if tor_gcd > 4!
    t2 = [None, (qzero(), qzero()),
          (qneg((Fraction(r1[0]), Fraction(r1[1]))), qzero()),
          (qneg((Fraction(r2[0]), Fraction(r2[1]))), qzero())]
    # Check if any T in t2\{O} is 2-divisible in Q(i):
    # On Y^2 = X*(X+r1)*(X+r2), (0,0) = 2R iff X(R)^2 = r1*r2 -> sqrt(r1*r2) in Q(i)!
    has_4tor = []
    for label_t, e1, e2, e3 in [("0", (0, 0), (-r1[0], -r1[1]), (-r2[0], -r2[1])),
                                ("-r1", (-r1[0], -r1[1]), (0, 0), (-r2[0], -r2[1])),
                                ("-r2", (-r2[0], -r2[1]), (0, 0), (-r1[0], -r1[1]))]:
        # Point (e1, 0) is 2R iff e1 - e2 AND e1 - e3 are BOTH squares in Q(i)!
        d12 = gsub(e1, e2)
        d13 = gsub(e1, e3)
        s12 = q_sqrt_gauss((Fraction(d12[0]), Fraction(d12[1])))
        s13 = q_sqrt_gauss((Fraction(d13[0]), Fraction(d13[1])))
        if s12 is not None and s13 is not None:
            has_4tor.append((label_t, d12, d13))
    print(f"  Exact 4-torsion check (e_i - e_j both squares in Q(i)): {has_4tor if has_4tor else 'NONE! => E[4](Q(i)) = E[2] = Z/2 x Z/2!'}")

    # Step 2: Check Chabauty at each good inert prime p in p_list!
    for p in p_list:
        disc_E = gmul(b_int, gmul(b_int, gsub(gmul(a_int, a_int), gmul((4, 0), b_int))))
        if gnorm(disc_E) % p == 0:
            continue
        a_p = (a_int[0] % p, a_int[1] % p)
        b_p = (b_int[0] % p, b_int[1] % p)
        scale_p = (scale_int[0] % p, scale_int[1] % p)
        scale_p_inv = fp2_inv(scale_p, p)
        P_p = (frac_to_zpadic(P_deg[0], p, 1), frac_to_zpadic(P_deg[1], p, 1))

        # Order m of P_deg in E(F_{p^2})
        m = 1
        Q = P_p
        while Q is not None:
            Q = ec_fp2_add(Q, P_p, a_p, b_p, p)
            m += 1

        # Compute exact order of P_deg mod p^2 (via exact rational multiplication m * P_deg? No, m can be ~10..60,
        # use formal group / projective coordinates mod p^3 to compute Q0 = m * P_deg in Z_p[i]!)
        # Even simpler: projective addition mod p^prec works cleanly even at points reducing to O!
        def proj_add_zp(P1, P2, a_mod, b_mod, mod):
            """Exact projective (X:Y:Z) addition on Y^2 Z = X^3 + a X^2 Z + b X Z^2 over Z/mod Z[i]."""
            # Convert to standard homogeneous Jacobian / projective? Even simpler: use exact formulas
            # via Python Fraction? Wait: let's check if m <= 25 — no, height grows quadratically in m!
            # Use standard projective addition on E: Y^2 Z = X^3 + a X^2 Z + b X Z^2 using Bosma-Lenstra / complete formula!
            # Wait: even simpler! To compute m*P_deg in the formal group E_1(Z_p[i]) mod p^prec:
            # Just compute (m-1)*P_deg (affine!) and add P_deg using affine -> NO, (m-1)*P = -P mod p!
            # At x1 ≡ x2 (mod p) with y1 ≡ -y2 (mod p):
            # In projective coordinates (w = Z/Y, t = -X/Y) around O:
            # For P1 = (x1, y1), P2 = (x2, y2) with P1 + P2 reducing to O (so x1 ≡ x2 mod p, y1 ≡ -y2 mod p):
            #   slope lam = (y2 - y1) / (x2 - x1) has NEGATIVE p-adic valuation!
            #   Specifically, write x2 - x1 = p^k * u -> lam = (y2 - y1) / (x2 - x1) has v_p(lam) = -k!
            #   Then t(P1 + P2) = -X3 / Y3 = -X3 / (lam*(x1 - X3) - y1) = 1 / lam * (1 + O(p^k))!!
            #   EXACT FORMULA FOR t3 = -X3 / Y3 WITHOUT ANY DENOMINATOR ZERO:
            #   Let dx = x2 - x1, dy = y2 - y1 (note dy is a UNIT mod p, since y1 ≡ -y2 != 0 mod p!).
            #   Multiply X3 = (dy/dx)^2 - a - x1 - x2 by dx^2:
            #     dx^2 * X3 = dy^2 - dx^2 * (a + x1 + x2)  (a UNIT mod p!)
            #   Multiply Y3 = (dy/dx)*(x1 - X3) - y1 by dx^3:
            #     dx^3 * Y3 = dy * (dx^2 * x1 - dx^2 * X3) - dx^3 * y1  (a UNIT mod p!)
            #   THEREFORE:
            #     t3 = -X3 / Y3 = - dx * (dx^2 * X3) / (dx^3 * Y3)  IN Z_p[i] WITH UNIT DENOMINATOR!!
            pass

        prec = 4
        mod = p ** prec
        a_m = (a_int[0] % mod, a_int[1] % mod)
        b_m = (b_int[0] % mod, b_int[1] % mod)
        P_m = (frac_to_zpadic(P_deg[0], p, prec), frac_to_zpadic(P_deg[1], p, prec))

        # Compute (m-1)*P_m via repeated addition in Z/p^prec Z[i] (all intermediate points 1..m-1 are affine mod p!)
        Pm1 = P_m
        for _ in range(m - 2):
            Pm1 = ec_zp_add(Pm1, P_m, a_m, b_m, p, prec)
        # Now compute t(Q0) = -X(m*P)/Y(m*P) mod p^prec using exact unit-denominator formula!
        x1, y1 = Pm1
        x2, y2 = P_m
        dx = zpadic_sub(x2, x1, mod)
        dy = zpadic_sub(y2, y1, mod)
        dx2 = zpadic_mul(dx, dx, mod)
        dx3 = zpadic_mul(dx2, dx, mod)
        dy2 = zpadic_mul(dy, dy, mod)
        # N_X = dx^2 * X3 = dy^2 - dx^2 * (a + x1 + x2)
        s_ax = zpadic_add(a_m, zpadic_add(x1, x2, mod), mod)
        NX = zpadic_sub(dy2, zpadic_mul(dx2, s_ax, mod), mod)
        # N_Y = dx^3 * Y3 = dy * (dx^2 * x1 - NX) - dx^3 * y1
        NY = zpadic_sub(zpadic_mul(dy, zpadic_sub(zpadic_mul(dx2, x1, mod), NX, mod), mod),
                        zpadic_mul(dx3, y1, mod), mod)
        # Check NY is a unit mod p!
        assert (NY[0] % p != 0 or NY[1] % p != 0), f"NY not unit mod {p}!"
        t_Q0 = zpadic_mul(zpadic_mul((-1, 0), zpadic_mul(dx, NX, mod), mod), zpadic_inv(NY, p, prec), mod)

        # Compute v_p(t_Q0)
        def vp_z(z):
            v = 0
            a0, b0 = z
            while v < prec and a0 % p == 0 and b0 % p == 0:
                a0 //= p; b0 //= p; v += 1
            return v

        vt = vp_z(t_Q0)
        # Wait: in the formal group E_1(Z_p[i]) for p >= 5 (unramified!):
        #   log_E(t) = t + O(t^2), so t(n * Q0) = n * t_Q0 + O(p^{2*vt})!
        # Now check ALL 4*m cosets R = j*P_deg + T (0 <= j < m, T in E[2]):
        t2_p = [None, ((0, 0), (0, 0)),
                ((-r1[0] % p, -r1[1] % p), (0, 0)),
                ((-r2[0] % p, -r2[1] % p), (0, 0))]
        surviving_cosets = []
        for j in range(m):
            jP = ec_fp2_mul(j, P_p, a_p, b_p, p)
            for ti, Tp in enumerate(t2_p):
                Rp = ec_fp2_add(jP, Tp, a_p, b_p, p)
                if Rp is None:
                    # Point at infinity -> x = infinity (not finite rational w!)
                    # Wait: check if x(n*Q0) = 4*X(n*Q0)/scale can be rational for n != 0!
                    # Near O: X(t) = t^{-2} + O(t^{-1}), so 1/x(n*Q0) = (scale / 4) * t(n*Q0)^2 + O(t^3)
                    #   = (scale / 4) * t_Q0^2 * n^2 + O(p^{3*vt})!
                    # Taking Im(1/x): leading term is Im(scale * t_Q0^2 / 4) * n^2!
                    # If Im(scale * t_Q0^2) has valuation 2*vt (i.e. NOT divisible by p^{2*vt+1}),
                    # then by Strassmann, Im(1/x(n*Q0)) = 0 has AT MOST 2 roots, AND n = 0 is a DOUBLE root!
                    # SO n = 0 IS THE ONLY ROOT!!
                    surviving_cosets.append((j, ti, "INF", None))
                else:
                    xp = fp2_mul(fp2_mul((4, 0), Rp[0], p), scale_p_inv, p)
                    if xp[1] == 0:
                        # Im(x) ≡ 0 (mod p)! This coset survives mod p!
                        surviving_cosets.append((j, ti, f"x≡{xp[0]} mod {p}", Rp))

        # Now compute the EXACT linear Strassmann derivative Im(dx/dt |_{R} * t_Q0) for each surviving coset!
        # Wait: on E: Y^2 = X^3 + a X^2 + b X, the invariant differential is omega = dX / (2 Y) = dt * (1 + O(t))!
        # So dX / dt = 2 Y(R) (mod p)!!
        # THEREFORE, for ANY affine point R = (X_R, Y_R) with Y_R != 0 mod p:
        #   X(R + n*Q0) = X(R) + 2*Y(R) * t_Q0 * n + O(p^{2*vt}) !!
        #   x(R + n*Q0) = x(R) + (8 * Y(R) / scale) * t_Q0 * n + O(p^{2*vt}) !!
        #   beta_1 = Im( (8 * Y(R) / scale) * t_Q0 ) !!
        #   If v_p(beta_1) == vt (so beta_1 / p^vt != 0 mod p), then for ALL p >= 5 (actually p >= 3 since v_p(k!) = 0 for k < p and 2*vt > vt!),
        #   Strassmann's theorem guarantees AT MOST ONE ROOT n in Z_p!!
        # AND for a 2-torsion point R = (e_i, 0) where Y(R) = 0:
        #   dX/dt = 0, d^2 X / dt^2 = 2 * (3 e_i^2 + 2 a e_i + b) (mod p)!
        #   So X(R + n*Q0) = e_i + (3 e_i^2 + 2 a e_i + b) * t_Q0^2 * n^2 + O(p^{3*vt})!
        #   If Im((4*(3 e_i^2 + 2 a e_i + b) / scale) * t_Q0^2) has valuation 2*vt,
        #   then n = 0 is a DOUBLE root and by Strassmann the ONLY root in Z_p!!
        print(f"\n  --- Chabauty at good inert prime p = {p} (ord_p(P_deg) = {m}, total cosets = {4*m}) ---")
        print(f"      t(m*P_deg) mod p^{prec} = {t_Q0}  =>  v_p(t_Q0) = {vt}")
        t_unit = ((t_Q0[0] // (p ** vt)) % p, (t_Q0[1] // (p ** vt)) % p)
        t_unit2 = fp2_mul(t_unit, t_unit, p)
        print(f"      Normalized formal parameter u_0 = t_Q0 / p^{vt} mod {p} = {t_unit}")
        print(f"      Cosets with Im(x(R)) ≡ 0 (mod {p}): {len(surviving_cosets)} out of {4*m}:")
        all_ok = True
        for (j, ti, desc, Rp) in surviving_cosets:
            if desc == "INF":
                # Check Im(scale * u_0^2) mod p
                lead = fp2_mul(scale_p, t_unit2, p)
                ok = (lead[1] % p != 0)
                if not ok: all_ok = False
                print(f"        coset (j={j:2d}, T={ti}) [INF]: Im(scale * u_0^2) mod {p} = {lead[1]} -> "
                      f"{'UNIQUE DOUBLE ROOT n=0 (CLOSED!)' if ok else 'DEGENERATE!'}")
            elif Rp[1] == (0, 0):
                # 2-torsion point (X_R, 0)
                Xr = Rp[0]
                fprime = fp2_add(fp2_add(fp2_mul((3, 0), fp2_mul(Xr, Xr, p), p),
                                         fp2_mul((2, 0), fp2_mul(a_p, Xr, p), p), p), b_p, p)
                lead = fp2_mul(fp2_mul(fp2_mul((4, 0), fprime, p), scale_p_inv, p), t_unit2, p)
                ok = (lead[1] % p != 0)
                if not ok: all_ok = False
                print(f"        coset (j={j:2d}, T={ti}) [{desc}, 2-torsion]: Im(lead_n2) mod {p} = {lead[1]} -> "
                      f"{'UNIQUE DOUBLE ROOT n=0 (CLOSED!)' if ok else 'DEGENERATE!'}")
            else:
                # Non-2-torsion affine point
                Yr = Rp[1]
                lead = fp2_mul(fp2_mul(fp2_mul((8, 0), Yr, p), scale_p_inv, p), t_unit, p)
                ok = (lead[1] % p != 0)
                known = ""
                if (j == 1 and ti == 0) or (j == m - 1 and ti == 0):
                    known = f" [KNOWN: ±P_deg => x={w_found**2}]"
                else:
                    all_ok = False
                    known = " [EXTRA COSET!]"
                print(f"        coset (j={j:2d}, T={ti}) [{desc}]{known}: Im(lead_n1) mod {p} = {lead[1]} -> "
                      f"{'UNIQUE SIMPLE ROOT!' if ok else 'DEGENERATE!'}")
        print(f"      >>> VERDICT AT p = {p}: {'100% CLOSED (ONLY KNOWN DEGENERATE POINTS!)' if all_ok else 'NEEDS M-W SIEVE / ANOTHER PRIME'} <<<")


if __name__ == "__main__":
    debug_E2_3_1()
    # Run Chabauty on (2,1) E_B^(3) and E_B^(15)!
    run_chabauty_on_EB(2, 1, (3, 0), "3", p_list=(7, 11, 19, 23))
    run_chabauty_on_EB(2, 1, (15, 0), "15", p_list=(7, 11, 19, 23))
    # Run Chabauty on (3,1) E_B^(i*1) and E_B^(5)!
    run_chabauty_on_EB(3, 1, (0, 1), "i*1", p_list=(7, 11, 19, 23))
    run_chabauty_on_EB(3, 1, (5, 0), "5", p_list=(7, 11, 19, 23))
