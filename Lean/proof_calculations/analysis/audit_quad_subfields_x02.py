#!/usr/bin/env python3
"""
Exact 2-isogeny descent audit over ALL quadratic UFD subfields of L = Q(i, sqrt(q))
for the 4 open S <= 200 frontier fibers on X_{E0, E2}:
  - (10, 1) [S=101, q=5 ]: E5=C12 rank 1 -> pins alpha1 in Q(i), alpha2 in Q(sqrt(5)) [UFD]
  - (11, 8) [S=185, q=11]: E4=C13 rank 1 -> pins alpha1 in Q(i), alpha3 in Q(sqrt(-11)) [UFD]
  - (14, 1) [S=197, q=7 ]: E0=C23 rank 1 -> pins alpha2 in Q(sqrt(7)) [UFD], alpha3 in Q(sqrt(-7)) [UFD]
  - (13, 4) [S=185, q=26]: E2 rank 1 (diagnostic check)

Tests BOTH:
  - Degree-2 K-rank upper bounds (Elliptic Chabauty over K if K-rank <= 1!)
  - Degree-4 biquadratic L-rank upper bounds = K-rank(E) + K-rank(E^(-1)) (Biquadratic Chabauty over L if L-rank <= 3!)
"""
import math
from fractions import Fraction
import sympy as sp


class QuadUFD:
    """Exact arithmetic + 2-isogeny Selmer descent for any class-number-1 quadratic field Q(sqrt(D)).
    Supports both D = 1 mod 4 (theta = (1+sqrt(D))/2) and D = 2,3 mod 4 (theta = sqrt(D)),
    both real (D > 0) and imaginary (D < 0).
    """
    def __init__(self, D: int):
        self.D = D
        self.mod4 = D % 4 == 1
        # theta^2 - tr_th * theta + n_th = 0
        if self.mod4:
            self.tr_th = 1
            self.n_th = (1 - D) // 4
            self.disc = D
        else:
            self.tr_th = 0
            self.n_th = -D
            self.disc = 4 * D
        self.zero = (0, 0)
        self.one = (1, 0)
        self.neg_one = (-1, 0)
        self.theta = (0, 1)
        # Unit generators mod squares:
        if D > 0:
            self.fund_unit = self._find_fundamental_unit()
            self.unit_gens = [(-1, 0), self.fund_unit]
        elif D == -1:
            self.fund_unit = None
            self.unit_gens = [(0, 1)]  # i generates mu_4; -1 = i^2 is a square!
        elif D == -3:
            self.fund_unit = None
            self.unit_gens = [(-1, 0)]  # omega = (1+sqrt(-3))/2 is cube, -1 is non-square!
        else:
            self.fund_unit = None
            self.unit_gens = [(-1, 0)]  # mu_2 = {+-1}
        self._prime_cache = {}
        self._prime_elem_cache = {}

    def _find_fundamental_unit(self):
        # Solve x^2 - D*y^2 = +-4 (if mod4) or +-1 (if not mod4) via CF of sqrt(D)
        D = self.D
        a0 = math.isqrt(D)
        m, d, a = 0, 1, a0
        p_prev, p_curr = 1, a0
        q_prev, q_curr = 0, 1
        best = None
        for _ in range(10000):
            val = p_curr * p_curr - D * q_curr * q_curr
            if self.mod4:
                if abs(val) == 4 and (p_curr - q_curr) % 2 == 0:
                    u = ((p_curr - q_curr) // 2, q_curr)
                    if abs(self.norm(u)) == 1 and u != (1, 0) and u != (-1, 0):
                        best = u
                        break
                elif abs(val) == 1:
                    u = (p_curr, 2 * q_curr)  # Wait: p + q*sqrt(D) = (p-q) + 2*q*theta!
                    u = (p_curr - q_curr, 2 * q_curr)
                    if abs(self.norm(u)) == 1:
                        best = u
                        break
            else:
                if abs(val) == 1:
                    best = (p_curr, q_curr)
                    break
            m = d * a - m
            d = (D - m * m) // d
            a = (a0 + m) // d
            p_prev, p_curr = p_curr, a * p_curr + p_prev
            q_prev, q_curr = q_curr, a * q_curr + q_prev
        assert best is not None and abs(self.norm(best)) == 1
        # Check if best = w^2 for smaller unit (only possible if mod4 and we hit val=1 before val=4)
        if self.mod4:
            # Check small b >= 1 for a + b*theta with norm +-1
            for b in range(1, min(abs(best[1]), 500) + 1):
                # (2a + b)^2 - D*b^2 = +-4
                for rhs in (-4, 4):
                    t2 = D * b * b + rhs
                    if t2 > 0:
                        t = math.isqrt(t2)
                        if t * t == t2 and (t - b) % 2 == 0:
                            cand = ((t - b) // 2, b)
                            if abs(self.norm(cand)) == 1 and cand != (1, 0):
                                best = cand
                                break
                else:
                    continue
                break
        return best

    def from_int(self, n: int):
        return (int(n), 0)

    def from_ab_sqrtD(self, a: int, b: int):
        """Convert a + b*sqrt(D) to O_K basis (x + y*theta)."""
        if self.mod4:
            # sqrt(D) = 2*theta - 1 => a + b*sqrt(D) = (a - b) + 2*b*theta
            return (int(a - b), int(2 * b))
        return (int(a), int(b))

    def to_ab_sqrtD_2(self, z):
        """Return (A, B) such that 2*z = A + B*sqrt(D) (or exact (a,b) if not mod4)."""
        x, y = z
        if self.mod4:
            return (2 * x + y, y)
        return (2 * x, 2 * y)

    def add(self, z1, z2):
        return (z1[0] + z2[0], z1[1] + z2[1])

    def sub(self, z1, z2):
        return (z1[0] - z2[0], z1[1] - z2[1])

    def neg(self, z):
        return (-z[0], -z[1])

    def mul(self, z1, z2):
        a, b = z1
        c, d = z2
        bd = b * d
        return (a * c - self.n_th * bd, a * d + b * c + self.tr_th * bd)

    def conj(self, z):
        a, b = z
        return (a + self.tr_th * b, -b)

    def norm(self, z):
        a, b = z
        return a * a + self.tr_th * a * b + self.n_th * b * b

    def div_exact(self, z1, z2):
        n2 = self.norm(z2)
        if n2 == 0:
            return None
        num = self.mul(z1, self.conj(z2))
        if num[0] % n2 == 0 and num[1] % n2 == 0:
            return (num[0] // n2, num[1] // n2)
        return None

    def pow(self, z, e: int):
        res = (1, 0)
        base = z
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def real_emb(self, z):
        """Return (emb+, emb-) for D > 0."""
        assert self.D > 0
        sq = math.sqrt(self.D)
        x, y = z
        if self.mod4:
            return (x + y * (1.0 + sq) * 0.5, x + y * (1.0 - sq) * 0.5)
        return (x + y * sq, x - y * sq)

    def _find_norm_element(self, p: int):
        """Find pi in O_K with |N(pi)| = p (for split/ramified rational prime p in a UFD)."""
        if p in self._prime_elem_cache:
            return self._prime_elem_cache[p]
        D = self.D
        if D < 0:
            # Cornacchia / exact bound: for D<0, norm is positive definite!
            # Check small y or use Cornacchia on X^2 + |D| Y^2 = 4*p (mod4) or p (not mod4)
            target = 4 * p if self.mod4 else p
            absD = -D
            # Find r with r^2 = D (mod target)
            if p == 2:
                for y in range(0, 5):
                    for x in range(-5, 6):
                        if abs(self.norm((x, y))) == 2:
                            self._prime_elem_cache[p] = (x, y)
                            return (x, y)
            if p == absD:
                el = (-1, 2) if self.mod4 else (0, 1)
                assert abs(self.norm(el)) == p
                self._prime_elem_cache[p] = el
                return el
            # Tonelli-Shanks / sympy sqrt_mod
            r = sp.sqrt_mod(D % p, p)
            assert r is not None
            if self.mod4:
                # Need r^2 = D (mod 4p) with r odd if D odd
                if r % 2 == 0:
                    r = p - r
                # Cornacchia on X^2 + |D| Y^2 = 4p starting from (2p, r)
                a_c, b_c = 2 * p, r
                lim = math.isqrt(4 * p)
                while b_c > lim:
                    a_c, b_c = b_c, a_c % b_c
                rem = 4 * p - b_c * b_c
                assert rem % absD == 0
                y2 = rem // absD
                y = math.isqrt(y2)
                assert y * y == y2 and (b_c - y) % 2 == 0
                el = ((b_c - y) // 2, y)
                assert abs(self.norm(el)) == p
                self._prime_elem_cache[p] = el
                return el
            else:
                a_c, b_c = p, r
                lim = math.isqrt(p)
                while b_c > lim:
                    a_c, b_c = b_c, a_c % b_c
                rem = p - b_c * b_c
                assert rem % absD == 0
                y2 = rem // absD
                y = math.isqrt(y2)
                assert y * y == y2
                el = (b_c, y)
                assert abs(self.norm(el)) == p
                self._prime_elem_cache[p] = el
                return el
        else:
            # Real UFD (D > 0): reduce binary quadratic form (p, B, C) of disc = self.disc to principal form!
            # Form Q(x, y) = a x^2 + b x y + c y^2 with b^2 - 4ac = disc!
            disc = self.disc
            if p == 2:
                # Search directly
                for y in range(0, 20):
                    for x in range(-40, 41):
                        if abs(self.norm((x, y))) == 2:
                            self._prime_elem_cache[p] = (x, y)
                            return (x, y)
            if disc % p == 0:
                if p == D:
                    el = (-1, 2) if self.mod4 else (0, 1)
                    if abs(self.norm(el)) == p:
                        self._prime_elem_cache[p] = el
                        return el
            # General principal-form reduction using Gauss/Lagrange reduction with 2x2 matrix tracking!
            # Start with (a, b, c) where a = p, b^2 = disc (mod 4p), c = (b^2 - disc)/(4p)
            r = sp.sqrt_mod(disc % p, p) if p > 2 else (1 if disc % 8 == 1 else (0 if disc % 4 == 0 else None))
            assert r is not None
            b0 = r
            if (b0 - disc) % 2 != 0:
                b0 = p - b0
            if (b0 * b0 - disc) % (4 * p) != 0:
                b0 += p
            if (b0 * b0 - disc) % (4 * p) != 0:
                b0 = 2 * p - b0
            assert (b0 * b0 - disc) % (4 * p) == 0, f"bad b0 for p={p}, D={D}"
            a, b, c = p, b0, (b0 * b0 - disc) // (4 * p)
            # Track M such that Q_curr(X, Y) = Q_orig(M00 X + M01 Y, M10 X + M11 Y)
            m00, m01, m10, m11 = 1, 0, 0, 1
            sqD = math.isqrt(disc)
            for _ in range(100000):
                if abs(a) == 1:
                    # Principal value achieved at (X, Y) = (1, 0) => (x0, y0) = (m00, m10) gives Q_orig(x0, y0) = +-1!
                    # Wait: Q_orig represents p at (1, 0), and Q_curr(X, Y) = a X^2 + ... with |a| = 1 means
                    # M^{-1} * (1, 0) = (m11, -m10) (up to sign det(M)=+-1) represents p on principal form Q_curr!!
                    # Convert (X, Y) = (m11, -m10) on a X^2 + b X Y + c Y^2 (|a|=1) to O_K element!
                    # Note Q_curr(X, Y) = a * N(X + ((b - sqrt(disc))/(2a)) Y):
                    X, Y = m11, -m10
                    # Check exact norm of X + ((b - tr_th)/(2a))*Y + ...
                    if a == -1:
                        a, b, c = -a, -b, -c
                    # Now a = 1, b^2 - 4c = disc => (b - tr_th)/2 is integer (if mod4) or b/2 is integer (if not mod4)!
                    if self.mod4:
                        k = (b - 1) // 2
                        # X + (k + theta) Y or X + (k + 1 - theta) Y
                        cand = (X + k * Y, Y)
                        if abs(self.norm(cand)) == p:
                            self._prime_elem_cache[p] = cand
                            return cand
                        cand2 = (X + (k + 1) * Y, -Y)
                        if abs(self.norm(cand2)) == p:
                            self._prime_elem_cache[p] = cand2
                            return cand2
                    else:
                        k = b // 2
                        cand = (X + k * Y, Y)
                        if abs(self.norm(cand)) == p:
                            self._prime_elem_cache[p] = cand
                            return cand
                        cand2 = (X + k * Y, -Y)
                        if abs(self.norm(cand2)) == p:
                            self._prime_elem_cache[p] = cand2
                            return cand2
                    raise RuntimeError(f"Failed principal conversion for p={p}, D={D}")
                # Reduction step: (a, b, c) -> (c, -b + 2*k*c, ...)
                # Choose k = round((sqD + b)/(2*c)) with sign of c
                if c > 0:
                    k = (sqD + b) // (2 * c)
                else:
                    # Want -b + 2*k*c in (sqD - 2|c|, sqD]
                    k = -((sqD - b) // (2 * (-c)))
                    if -b + 2 * k * c <= sqD - 2 * (-c):
                        k -= 1
                nb = -b + 2 * k * c
                nc = a - b * k + c * k * k
                a, b, c = c, nb, nc
                # (X, Y) -> (Y, -X + k*Y) => M_new = M * [[0, -1], [1, k]]
                m00, m01, m10, m11 = m01, -m00 + k * m01, m11, -m10 + k * m11
            raise RuntimeError(f"Reduction did not hit |a|=1 for p={p}, D={D}")

    def primes_above(self, p: int):
        if p in self._prime_cache:
            return self._prime_cache[p]
        D = self.D
        if p == 2:
            if self.mod4:
                rem = D % 8
                if rem == 1:
                    pi = self._find_norm_element(2)
                    res = [(pi, 2), (self.conj(pi), 2)]
                else:  # rem == 5: inert
                    res = [((2, 0), 4)]
            else:
                pi = self._find_norm_element(2)
                res = [(pi, 2)]  # ramified
        else:
            leg = pow(D % p, (p - 1) // 2, p)
            if leg == 0:
                pi = self._find_norm_element(p)
                res = [(pi, p)]
            elif leg == 1:
                pi = self._find_norm_element(p)
                res = [(pi, p), (self.conj(pi), p)]
            else:
                res = [((p, 0), p * p)]
        self._prime_cache[p] = res
        return res

    def factor(self, z):
        """Return dict {pi_rep: exponent} and remaining unit."""
        n = abs(self.norm(z))
        assert n > 0
        facs = {}
        cur = z
        for p in sorted(sp.factorint(n).keys()):
            for pi, _ in self.primes_above(p):
                cnt = 0
                while True:
                    q = self.div_exact(cur, pi)
                    if q is None:
                        break
                    cur = q
                    cnt += 1
                if cnt > 0:
                    facs[pi] = cnt
        assert abs(self.norm(cur)) == 1
        return facs, cur

    def val(self, z, pi):
        if z == (0, 0):
            return 10**9
        cnt = 0
        cur = z
        while True:
            q = self.div_exact(cur, pi)
            if q is None:
                break
            cur = q
            cnt += 1
        return cnt

    def sqfree(self, z):
        facs, u = self.factor(z)
        res = (1, 0)
        for pi, e in facs.items():
            if e & 1:
                res = self.mul(res, pi)
        # Reduce unit u mod squares:
        if self.D > 0:
            # Determine sign at emb+ and emb- AND log parity wrt fund_unit!
            ep, em = self.real_emb(u)
            fp, fm = self.real_emb(self.fund_unit)
            k = round(math.log(abs(ep)) / math.log(abs(fp)))
            # Verify u = +- fund_unit^k
            fk = self.pow(self.fund_unit, abs(k))
            if k < 0:
                fk = self.div_exact((1, 0), fk)
            sgn_el = self.div_exact(u, fk)
            assert sgn_el in ((1, 0), (-1, 0))
            if k & 1:
                res = self.mul(res, self.fund_unit)
            if sgn_el == (-1, 0):
                res = self.neg(res)
        elif self.D == -1:
            if u in ((0, 1), (0, -1)):
                res = self.mul(res, (0, 1))
        else:
            if u == (-1, 0):
                res = self.neg(res)
        return res

    def minimize_ab(self, a, b):
        """Scale X -> pi^2 X' when pi^2 | a and pi^4 | b."""
        g = math.gcd(abs(self.norm(a)), abs(self.norm(b)))
        if g == 0:
            return a, b
        for p in sorted(sp.factorint(g).keys()):
            for pi, _ in self.primes_above(p):
                pi2 = self.mul(pi, pi)
                pi4 = self.mul(pi2, pi2)
                while True:
                    qa = self.div_exact(a, pi2)
                    qb = self.div_exact(b, pi4)
                    if qa is None or qb is None:
                        break
                    a, b = qa, qb
        return a, b

    def _local_solvable_odd(self, b1, a, b2, pi, q_norm):
        """Exact fast local solvability of w^2 = b1*u^4 + a*u^2*v^2 + b2*v^4 at odd prime pi."""
        p_rat = next(iter(sp.factorint(q_norm).keys()))
        is_inert = (q_norm == p_rat * p_rat)
        px, py = pi

        def mod_pi(z):
            if is_inert:
                return (z[0] % p_rat, z[1] % p_rat)
            t_mod = (-px * pow(py, -1, p_rat)) % p_rat
            return (z[0] + z[1] * t_mod) % p_rat

        def is_sq_mod_pi(z):
            r = mod_pi(z)
            if (is_inert and r == (0, 0)) or (not is_inert and r == 0):
                return False
            if not is_inert:
                return pow(r, (p_rat - 1) // 2, p_rat) == 1
            e = (p_rat * p_rat - 1) // 2
            res = (1, 0)
            base = r
            while e > 0:
                if e & 1:
                    m = self.mul(res, base)
                    res = (m[0] % p_rat, m[1] % p_rat)
                m = self.mul(base, base)
                base = (m[0] % p_rat, m[1] % p_rat)
                e >>= 1
            return res == (1, 0)

        def is_local_square(val):
            if val == (0, 0):
                return True
            vv = self.val(val, pi)
            if vv & 1:
                return False
            unit_part = self.div_exact(val, self.pow(pi, vv))
            return is_sq_mod_pi(unit_part)

        if is_local_square(b1) or is_local_square(b2):
            return True

        # Check if good prime (v(b1)=v(b2)=v(a^2-4b1b2)=0): Hasse-Weil guarantees a point!
        disc_q = self.sub(self.mul(a, a), self.mul((4, 0), self.mul(b1, b2)))
        vb1, vb2 = self.val(b1, pi), self.val(b2, pi)
        vd_disc = self.val(disc_q, pi) if disc_q != (0, 0) else 0
        if vb1 == 0 and vb2 == 0 and vd_disc == 0:
            return True

        reps = [(x, y) for x in range(p_rat) for y in range(p_rat)] if is_inert else [(x, 0) for x in range(p_rat)]
        max_depth = max(12, vd_disc + vb1 + vb2 + 6)
        pi_pows = [self.pow(pi, k) for k in range(max_depth + 2)]

        def search_branch(c0, c1, c2):
            stack = [(r, 1) for r in reps]
            while stack:
                t0, k = stack.pop()
                t2 = self.mul(t0, t0)
                t4 = self.mul(t2, t2)
                val = self.add(self.add(self.mul(c0, t4), self.mul(c1, t2)), c2)
                if val == (0, 0) or is_local_square(val):
                    return True
                v = self.val(val, pi)
                if k >= v + 1:
                    continue
                t3 = self.mul(t2, t0)
                deriv = self.add(self.mul((4, 0), self.mul(c0, t3)), self.mul((2, 0), self.mul(c1, t0)))
                vd = 1000 if deriv == (0, 0) else self.val(deriv, pi)
                if v > 2 * vd:
                    return True
                eff_k = min(2 * k, k + vd)
                if eff_k >= v + 1:
                    continue
                if k >= max_depth:
                    raise RuntimeError(f"Odd local solver hit max_depth at pi={pi}")
                pk = pi_pows[k]
                for r in reps:
                    stack.append((self.add(t0, self.mul(r, pk)), k + 1))
            return False

        if search_branch(b1, a, b2):
            return True
        pi2 = self.mul(pi, pi)
        pi4 = self.mul(pi2, pi2)
        return search_branch(self.mul(b2, pi4), self.mul(a, pi2), b1)

    def real_sign(self, z, idx: int) -> int:
        """Exact sign (+1, 0, -1) of z under real embedding idx in {0 (+sqrtD), 1 (-sqrtD)}."""
        assert self.D > 0
        # 2*z = A + B*sqrt(D)
        A, B = self.to_ab_sqrtD_2(z)
        if idx == 1:
            B = -B
        if A == 0 and B == 0:
            return 0
        if A >= 0 and B >= 0:
            return 1
        if A <= 0 and B <= 0:
            return -1
        # Opposite signs: compare A^2 vs D * B^2 exactly!
        diff = A * A - self.D * B * B
        if diff == 0:
            return 0
        if A > 0:
            return 1 if diff > 0 else -1
        else:
            return -1 if diff > 0 else 1

    def _local_solvable_2_and_real(self, b1, a, b2):
        """Exact solvability of w^2 = b1*u^4 + a*u^2*v^2 + b2*v^4 at real places and primes above 2."""
        if self.D > 0:
            disc_q = self.sub(self.mul(a, a), self.mul((4, 0), self.mul(b1, b2)))
            for idx in (0, 1):
                sb1 = self.real_sign(b1, idx)
                sb2 = self.real_sign(b2, idx)
                if sb1 > 0 or sb2 > 0:
                    continue
                # Both b1 < 0 and b2 < 0: solvable over R iff a > 0 and a^2 - 4*b1*b2 >= 0!
                if not (self.real_sign(a, idx) > 0 and self.real_sign(disc_q, idx) >= 0):
                    return False
        for pi, qn in self.primes_above(2):
            if not self._local_solvable_prime2(b1, a, b2, pi, qn):
                return False
        return True

    def _local_solvable_prime2(self, b1, a, b2, pi, qn):
        """Exact local solvability of w^2 = b1*u^4 + a*u^2*v^2 + b2*v^4 at a prime pi | 2."""
        e2 = 1 if self.mod4 else 2
        is_inert = (qn == 4)
        sq_prec = 2 * e2 + 1
        pi_sq = self.pow(pi, sq_prec)
        reps = [(0, 0), (1, 0), (0, 1), (1, 1)] if is_inert else [(0, 0), (1, 0)]

        def lattice_hnf(pk):
            a1, b1v = pk
            a2, b2v = self.mul(self.theta, pk)
            while b2v != 0:
                q = b1v // b2v
                a1, b1v, a2, b2v = a2, b2v, a1 - q * a2, b1v - q * b2v
            if b1v < 0:
                a1, b1v = -a1, -b1v
            H11 = b1v
            H00 = abs(a2)
            H01 = a1 % H00
            assert H00 * H11 == abs(self.norm(pk))
            return H00, H01, H11

        hnf_sq = lattice_hnf(pi_sq)
        H00, H01, H11 = hnf_sq
        def canon(z):
            q1, r1 = divmod(z[1], H11)
            r0 = (z[0] - q1 * H01) % H00
            return (r0, r1)

        unit_squares = set()
        for r1 in range(H11):
            for r0 in range(H00):
                el = (r0, r1)
                if self.val(el, pi) == 0:
                    unit_squares.add(canon(self.mul(el, el)))

        def is_local_square_2(val):
            if val == (0, 0):
                return True
            vv = self.val(val, pi)
            if vv & 1:
                return False
            u_part = self.div_exact(val, self.pow(pi, vv))
            return canon(u_part) in unit_squares

        if is_local_square_2(b1) or is_local_square_2(b2):
            return True

        disc_q = self.sub(self.mul(a, a), self.mul((4, 0), self.mul(b1, b2)))
        vb1, vb2 = self.val(b1, pi), self.val(b2, pi)
        vd_disc = self.val(disc_q, pi) if disc_q != (0, 0) else 0
        max_depth = max(14, vd_disc + vb1 + vb2 + sq_prec + 6) if not is_inert else max(10, vd_disc + vb1 + vb2 + sq_prec + 4)
        pi_pows = [self.pow(pi, k) for k in range(max_depth + 2)]

        def search_branch(c0, c1, c2):
            stack = [(r, 1) for r in reps]
            while stack:
                t0, k = stack.pop()
                t2 = self.mul(t0, t0)
                t4 = self.mul(t2, t2)
                val = self.add(self.add(self.mul(c0, t4), self.mul(c1, t2)), c2)
                if val == (0, 0) or is_local_square_2(val):
                    return True
                v = self.val(val, pi)
                if k >= v + sq_prec:
                    continue
                t3 = self.mul(t2, t0)
                deriv = self.add(self.mul((4, 0), self.mul(c0, t3)), self.mul((2, 0), self.mul(c1, t0)))
                vd = 1000 if deriv == (0, 0) else self.val(deriv, pi)
                if v > 2 * vd:
                    return True
                eff_k = min(2 * k, k + vd)
                if eff_k >= v + sq_prec:
                    continue
                if k >= max_depth:
                    raise RuntimeError(f"Prime-2 local solver hit max_depth={max_depth} at pi={pi}, b1={b1}, a={a}, b2={b2}")
                pk = pi_pows[k]
                for r in reps:
                    stack.append((self.add(t0, self.mul(r, pk)), k + 1))
            return False

        if search_branch(b1, a, b2):
            return True
        pi2 = self.mul(pi, pi)
        pi4 = self.mul(pi2, pi2)
        return search_branch(self.mul(b2, pi4), self.mul(a, pi2), b1)

    def two_isogeny_rank_ub(self, a, b, label=""):
        """Exact 2-isogeny descent rank upper bound for E: Y^2 = X*(X^2 + a*X + b) over Q(sqrt(D))."""
        a, b = self.minimize_ab(a, b)
        a_hat = self.mul((-2, 0), a)
        b_hat = self.sub(self.mul(a, a), self.mul((4, 0), b))
        a_hat, b_hat = self.minimize_ab(a_hat, b_hat)

        def selmer_size(aa, bb):
            facs_b, _ = self.factor(bb)
            support = list(facs_b.keys())
            gens = list(self.unit_gens) + support
            disc_q = self.sub(self.mul(aa, aa), self.mul((4, 0), bb))
            bad_norm = abs(self.norm(bb)) * abs(self.norm(disc_q))
            odd_primes = []
            for p in sorted(sp.factorint(bad_norm).keys()):
                if p == 2:
                    continue
                for pi, qn in self.primes_above(p):
                    if self.val(bb, pi) > 0 or self.val(disc_q, pi) > 0:
                        odd_primes.append((pi, qn))
            solvable = []
            n_g = len(gens)
            for mask in range(1 << n_g):
                d = (1, 0)
                for bit in range(n_g):
                    if (mask >> bit) & 1:
                        d = self.mul(d, gens[bit])
                b1 = d
                b2 = self.div_exact(bb, d)
                assert b2 is not None, f"b not divisible by d={d}"
                if not self._local_solvable_2_and_real(b1, aa, b2):
                    continue
                ok = True
                for pi, qn in odd_primes:
                    if not self._local_solvable_odd(b1, aa, b2, pi, qn):
                        ok = False
                        break
                if ok:
                    solvable.append(d)
            n = len(solvable)
            assert n > 0 and (n & (n - 1)) == 0, f"Selmer size {n} not a power of 2 for {label}!"
            return n, solvable

        s1, list1 = selmer_size(a, b)
        s2, list2 = selmer_size(a_hat, b_hat)
        ub = int(round(math.log2(s1) + math.log2(s2))) - 2
        return ub, s1, s2


# === QUICK SANITY CHECK AGAINST KNOWN Q(i) VALUES ON (10, 1) ===
if __name__ == "__main__":
    print("=== SANITY CHECK: QuadUFD(-1) vs known two_isogeny_descent_Qi_exact ===", flush=True)
    Qi = QuadUFD(-1)
    # Test Orb3 on (10,1) at g_deg = (55, -550): earlier gave Qi=2, Qi_q=2!
    u, v = 10, 1; S = 101
    umiv2 = Qi.mul((u, -v), (u, -v))
    base_a = Qi.mul((0, -4*u*v), umiv2)
    base_b = (-4*u*u*v*v*S*S, 0)
    for g_val in [(55, -550), (55*5, -550*5), (55, 550), (55*5, 550*5)]:
        aa = Qi.mul(g_val, base_a)
        bb = Qi.mul(Qi.mul(g_val, g_val), base_b)
        print(f"  Qi({g_val}): {Qi.two_isogeny_rank_ub(aa, bb)}", flush=True)

    # === NOW TEST ALL DEGREE-2 CUBIC COVERS H21, H23 OVER REAL UFDs Q(sqrt(q))
    #     AND J31, J32 OVER IMAGINARY UFDs Q(sqrt(-q)) ON THE 3 UFD OPEN FIBERS ===
    # Recall:
    #   H21^(alpha2) / Q(sqrt(q)): y^2 = alpha2 * (x - r3) * (x^2 + A^2)
    #     Shift X = alpha2 * (x - r3):
    #     Y^2 = X * (X^2 + 2*alpha2*r3*X + alpha2^2*(r3^2 + A^2))
    #     Note r3^2 + A^2 = 2*A*(u-v)^2 + A^2 = 2*A*S!
    #   H23^(alpha2) / Q(sqrt(q)): y^2 = alpha2 * S * (x - r3) * (x^2 + 2*A*(u+v)^2)
    #     Shift X = alpha2*S*(x - r3):
    #     Y^2 = X * (X^2 + 2*alpha2*S*r3*X + alpha2^2*S^2*(r3^2 + 2*A*(u+v)^2))
    #     Note r3^2 + 2*A*(u+v)^2 = 2*A*(u-v)^2 + 2*A*(u+v)^2 = 4*A*S!
    #
    #   J31^(alpha3) / Q(sqrt(-q)): y^2 = alpha3 * (x - r5) * (x^2 + A^2)
    #     Shift X = alpha3 * (x - r5):
    #     Y^2 = X * (X^2 + 2*alpha3*r5*X + alpha3^2*(r5^2 + A^2))
    #     Note r5^2 + A^2 = -2*A*(u+v)^2 + A^2 = -2*A*S!
    #   J32^(alpha3) / Q(sqrt(-q)): y^2 = alpha3 * S * (x - r5) * (x^2 - 2*A*(u-v)^2)
    #     Shift X = alpha3*S*(x - r5):
    #     Y^2 = X * (X^2 + 2*alpha3*S*r5*X + alpha3^2*S^2*(-4*A*S))
    #
    # Degenerate square classes at x_deg = 2*(u^2 - v^2):
    #   alpha2_deg = sqfree_{Q(sqrt(q))}( 2*(u-v) * ((u+v) - sqrt(2uv)) )   (and also +sqrt(2uv) from -x_deg!)
    #   alpha3_deg = sqfree_{Q(sqrt(-q))}( 2*(u+v) * ((u-v) - sqrt(-2uv)) )

    print("\n=== DEGREE-2 CUBIC COVERS H21, H23 OVER REAL UFDs Q(sqrt(q)) ===", flush=True)
    for u, v, q, m in [(10, 1, 5, 2), (14, 1, 7, 2), (11, 8, 11, 4)]:
        S = u*u + v*v; A = 4*u*v
        K = QuadUFD(q)
        r3 = K.from_ab_sqrtD(0, 2 * (u - v) * m)
        x_deg = K.from_int(2 * (u*u - v*v))
        al2_p = K.sqfree(K.sub(x_deg, r3))          # x_deg - r3
        al2_m = K.sqfree(K.sub(K.neg(x_deg), r3))   # -x_deg - r3
        print(f"\n--- ({u}, {v}) [S={S}, K=Q(sqrt({q})), eps={K.fund_unit}] | al2(+)={al2_p}, al2(-)={al2_m} ---", flush=True)
        for tag, al in [("al2(+)", al2_p), ("al2(-)", al2_m)]:
            # H21: a = 2*al*r3, b = al^2 * 2*A*S
            a21 = K.mul(K.from_int(2), K.mul(al, r3))
            b21 = K.mul(K.mul(al, al), K.from_int(2 * A * S))
            ub_k, s1, s2 = K.two_isogeny_rank_ub(a21, b21)
            # Twist by -1 for L = Q(i, sqrt(q)) rank!
            ub_tw, s1t, s2t = K.two_isogeny_rank_ub(K.neg(a21), b21)
            f1 = "  <=== K-CHABAUTY (<=1)!!" if ub_k <= 1 else ("  <=== L-CHABAUTY (<=3)!!" if ub_k + ub_tw <= 3 else "")
            print(f"  H21 {tag}: K_ub={ub_k} ({s1},{s2}) | K(-1)_ub={ub_tw} ({s1t},{s2t}) => L_ub={ub_k+ub_tw}{f1}", flush=True)

            # H23: a = 2*al*S*r3, b = al^2 * 4*A*S^3
            a23 = K.mul(K.from_int(2 * S), K.mul(al, r3))
            b23 = K.mul(K.mul(al, al), K.from_int(4 * A * S**3))
            ub_k, s1, s2 = K.two_isogeny_rank_ub(a23, b23)
            ub_tw, s1t, s2t = K.two_isogeny_rank_ub(K.neg(a23), b23)
            f2 = "  <=== K-CHABAUTY (<=1)!!" if ub_k <= 1 else ("  <=== L-CHABAUTY (<=3)!!" if ub_k + ub_tw <= 3 else "")
            print(f"  H23 {tag}: K_ub={ub_k} ({s1},{s2}) | K(-1)_ub={ub_tw} ({s1t},{s2t}) => L_ub={ub_k+ub_tw}{f2}", flush=True)

    print("\n=== DEGREE-2 CUBIC COVERS J31, J32 OVER IMAGINARY UFDs Q(sqrt(-q)) ===", flush=True)
    for u, v, q, m in [(14, 1, 7, 2), (11, 8, 11, 4)]:
        S = u*u + v*v; A = 4*u*v
        K = QuadUFD(-q)
        r5 = K.from_ab_sqrtD(0, 2 * (u + v) * m)
        x_deg = K.from_int(2 * (u*u - v*v))
        al3_p = K.sqfree(K.sub(x_deg, r5))
        al3_m = K.sqfree(K.sub(K.neg(x_deg), r5))
        print(f"\n--- ({u}, {v}) [S={S}, K=Q(sqrt(-{q}))] | al3(+)={al3_p}, al3(-)={al3_m} ---", flush=True)
        for tag, al in [("al3(+)", al3_p), ("al3(-)", al3_m)]:
            # J31: a = 2*al*r5, b = al^2 * (-2*A*S)
            a31 = K.mul(K.from_int(2), K.mul(al, r5))
            b31 = K.mul(K.mul(al, al), K.from_int(-2 * A * S))
            ub_k, s1, s2 = K.two_isogeny_rank_ub(a31, b31)
            ub_tw, s1t, s2t = K.two_isogeny_rank_ub(K.neg(a31), b31)
            f1 = "  <=== K-CHABAUTY (<=1)!!" if ub_k <= 1 else ("  <=== L-CHABAUTY (<=3)!!" if ub_k + ub_tw <= 3 else "")
            print(f"  J31 {tag}: K_ub={ub_k} ({s1},{s2}) | K(-1)_ub={ub_tw} ({s1t},{s2t}) => L_ub={ub_k+ub_tw}{f1}", flush=True)

            # J32: a = 2*al*S*r5, b = al^2 * (-4*A*S^3)
            a32 = K.mul(K.from_int(2 * S), K.mul(al, r5))
            b32 = K.mul(K.mul(al, al), K.from_int(-4 * A * S**3))
            ub_k, s1, s2 = K.two_isogeny_rank_ub(a32, b32)
            ub_tw, s1t, s2t = K.two_isogeny_rank_ub(K.neg(a32), b32)
            f2 = "  <=== K-CHABAUTY (<=1)!!" if ub_k <= 1 else ("  <=== L-CHABAUTY (<=3)!!" if ub_k + ub_tw <= 3 else "")
            print(f"  J32 {tag}: K_ub={ub_k} ({s1},{s2}) | K(-1)_ub={ub_tw} ({s1t},{s2t}) => L_ub={ub_k+ub_tw}{f2}", flush=True)
