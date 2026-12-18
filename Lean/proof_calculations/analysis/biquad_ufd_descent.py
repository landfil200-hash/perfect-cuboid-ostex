#!/usr/bin/env python3
"""
Exact 3-Center 2-Isogeny Selmer Descent Engine over Class-Number-1 Biquadratic UFDs
L = Q(i, sqrt(q)) for q in {5, 7, 11}!

Maximal order O_L = O_{K0}[i] = Z + Z*theta + Z*i + Z*theta*i (EXACT disc = 16*q^2!):
  - q = 5  (D0 =  5): theta = (1 + sqrt(5))/2,   theta^2 = theta + 1,  eta_L = theta
  - q = 7  (D0 = -7): theta = (1 + sqrt(-7))/2,  theta^2 = theta - 2,  eta_L = (1+2i) + (1-i)*theta
  - q = 11 (D0 =-11): theta = (1 + sqrt(-11))/2, theta^2 = theta - 3,  eta_L = (2-i) + (-1-i)*theta

All three have h(L) = 1 (UFD!), totally complex (r1=0, r2=2 -> ZERO real places!),
and O_L* / (O_L*)^2 = <i, eta_L> (order 4)!

Computes exact 3-center 2-isogeny L-rank upper bounds for Orb1, Orb2, Orb3 of X_{E0, E2}
on the open frontier fibers:
  - (10, 1) [S=101, q=5 ]: C12=E5 has Q-rank 1 -> pins Orb1 completely!
  - (11, 8) [S=185, q=11]: C13=E4 has Q-rank 1 -> pins Orb2 completely!
  - (14, 1) [S=197, q=7 ]: C23=E0 has Q-rank 1 -> pins Orb3 completely!
"""
import math, sys, time
import sympy as sp
from audit_quad_subfields_x02 import QuadUFD


class BiquadUFD:
    def __init__(self, q: int):
        assert q in (5, 7, 11), f"Only class-number-1 biquadratic UFDs q in (5,7,11) supported, got {q}"
        self.q = q
        self.D0 = 5 if q == 5 else -q
        self.K0 = QuadUFD(self.D0)
        self.tr_th = 1
        self.n_th = (1 - self.D0) // 4  # -1 for q=5; 2 for q=7; 3 for q=11
        # Representation: tuple (a, b, c, d) = (a + b*theta) + (c + d*theta)*i
        self.zero = (0, 0, 0, 0)
        self.one = (1, 0, 0, 0)
        self.I = (0, 0, 1, 0)
        self.theta = (0, 1, 0, 0)
        # Express sqrt(q) in basis (1, theta, i, i*theta):
        #   q = 5:  sqrt(5)  = 2*theta - 1          -> (-1, 2, 0, 0)
        #   q = 7:  sqrt(-7) = 2*theta - 1 => sqrt(7) = -i*(2*theta - 1) = (0, 0, 1, -2)
        #   q = 11: sqrt(-11)= 2*theta - 1 => sqrt(11)= -i*(2*theta - 1) = (0, 0, 1, -2)
        if q == 5:
            self.sqrt_q = (-1, 2, 0, 0)
            self.eta = (0, 1, 0, 0)        # phi = (1+sqrt(5))/2
        elif q == 7:
            self.sqrt_q = (0, 0, 1, -2)
            self.eta = (1, 1, 2, -1)       # (1+theta) + (2-theta)*i = (1+i)(3+sqrt(7))/2
        else:  # q == 11
            self.sqrt_q = (0, 0, 1, -2)
            self.eta = (2, -1, -1, -1)     # (2-theta) + (-1-theta)*i = (1-i)(3+sqrt(11))/2
        assert self.mul(self.sqrt_q, self.sqrt_q) == (q, 0, 0, 0)
        assert self.norm(self.eta) == 1
        # Verify eta is NOT a square or i*square in O_L (check emb):
        self.unit_gens = [self.I, self.eta]
        self._prime_cache = {}
        self._hnf_cache = {}

    def from_int(self, n: int):
        return (int(n), 0, 0, 0)

    def from_Qi(self, re: int, im: int):
        return (int(re), 0, int(im), 0)

    def from_K0(self, z0, z1=(0, 0)):
        return (int(z0[0]), int(z0[1]), int(z1[0]), int(z1[1]))

    def add(self, x, y):
        return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])

    def sub(self, x, y):
        return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])

    def neg(self, x):
        return (-x[0], -x[1], -x[2], -x[3])

    def _mul_k0(self, a, b, c, d):
        bd = b * d
        return (a * c - self.n_th * bd, a * d + b * c + bd)

    def mul(self, x, y):
        # (x0 + x1*i)(y0 + y1*i) = (x0*y0 - x1*y1) + (x0*y1 + x1*y0)*i
        p0 = self._mul_k0(x[0], x[1], y[0], y[1])
        p1 = self._mul_k0(x[2], x[3], y[2], y[3])
        q0 = self._mul_k0(x[0], x[1], y[2], y[3])
        q1 = self._mul_k0(x[2], x[3], y[0], y[1])
        return (p0[0] - p1[0], p0[1] - p1[1], q0[0] + q1[0], q0[1] + q1[1])

    def pow(self, x, e: int):
        res = self.one
        b = x
        while e > 0:
            if e & 1: res = self.mul(res, b)
            b = self.mul(b, b)
            e >>= 1
        return res

    def conj_i(self, x):
        """sigma: i -> -i, theta -> theta (fixes K0)."""
        return (x[0], x[1], -x[2], -x[3])

    def conj_th(self, x):
        """theta -> 1 - theta, i -> i (fixes Q(i))."""
        return (x[0] + x[1], -x[1], x[2] + x[3], -x[3])

    def norm_to_K0(self, x):
        # x * conj_i(x) = x0^2 + x1^2 in O_{K0}
        a0, b0 = self._mul_k0(x[0], x[1], x[0], x[1])
        a1, b1 = self._mul_k0(x[2], x[3], x[2], x[3])
        return (a0 + a1, b0 + b1)

    def norm(self, x) -> int:
        nk = self.norm_to_K0(x)
        return self.K0.norm(nk)  # Always >= 0!

    def div_exact(self, x, y):
        ny = self.norm(y)
        if ny == 0:
            return None
        # Cofactor = conj_i(y) * conj_th(y) * conj_th(conj_i(y))
        yi = self.conj_i(y)
        yt = self.conj_th(y)
        yit = self.conj_i(yt)
        cof = self.mul(yi, self.mul(yt, yit))
        num = self.mul(x, cof)
        if num[0] % ny == 0 and num[1] % ny == 0 and num[2] % ny == 0 and num[3] % ny == 0:
            return (num[0] // ny, num[1] // ny, num[2] // ny, num[3] // ny)
        return None

    def val(self, x, pi) -> int:
        if x == self.zero:
            return 10**9
        c = 0
        cur = x
        while True:
            q = self.div_exact(cur, pi)
            if q is None:
                break
            cur = q
            c += 1
        return c

    def _embeddings(self, x):
        """Return (z1, z2) in C^2 where T2(x) = 2*(|z1|^2 + |z2|^2)."""
        if self.D0 > 0:
            sq = math.sqrt(self.D0)
            th1 = (1.0 + sq) * 0.5
            th2 = (1.0 - sq) * 0.5
            z1 = complex(x[0] + x[1] * th1, x[2] + x[3] * th1)
            z2 = complex(x[0] + x[1] * th2, x[2] + x[3] * th2)
        else:
            sq = math.sqrt(-self.D0)
            th1 = complex(0.5,  0.5 * sq)
            th2 = complex(0.5, -0.5 * sq)
            z1 = (x[0] + x[1] * th1) + 1j * (x[2] + x[3] * th1)
            z2 = (x[0] + x[1] * th2) + 1j * (x[2] + x[3] * th2)
        return z1, z2

    def _embed_r4(self, x):
        z1, z2 = self._embeddings(x)
        return [z1.real, z1.imag, z2.real, z2.imag]

    def _lll_find_generator(self, basis4, target_norm: int):
        """Run 4D LLL in Minkowski embedding on integer basis4 of ideal I to find generator with N(Pi) == target_norm."""
        # Basis rows B[0..3] are 4-tuples in O_L; embed into R^4 for exact positive-definite Gram matrix!
        B = [list(v) for v in basis4]

        def dot_r4(u, v):
            eu, ev = self._embed_r4(u), self._embed_r4(v)
            return eu[0]*ev[0] + eu[1]*ev[1] + eu[2]*ev[2] + eu[3]*ev[3]

        def gs(mat):
            ortho = []
            mu = [[0.0]*4 for _ in range(4)]
            Bnorm = [0.0]*4
            embs = [self._embed_r4(v) for v in mat]
            for i in range(4):
                w = list(embs[i])
                for j in range(i):
                    d_ij = sum(embs[i][k]*ortho[j][k] for k in range(4))
                    mu[i][j] = d_ij / Bnorm[j]
                    for k in range(4):
                        w[k] -= mu[i][j] * ortho[j][k]
                ortho.append(w)
                Bnorm[i] = sum(c*c for c in w)
            return mu, Bnorm

        k = 1
        while k < 4:
            mu, Bnorm = gs(B)
            for j in range(k - 1, -1, -1):
                if abs(mu[k][j]) > 0.5:
                    q_r = int(round(mu[k][j]))
                    if q_r != 0:
                        B[k] = [B[k][t] - q_r * B[j][t] for t in range(4)]
                        mu, Bnorm = gs(B)
            if Bnorm[k] >= (0.75 - mu[k][k-1]**2) * Bnorm[k-1]:
                k += 1
            else:
                B[k], B[k-1] = B[k-1], B[k]
                k = max(k - 1, 1)

        # Check basis vectors and small combinations c in {-2..2}^4!
        for v in B:
            t = tuple(v)
            if self.norm(t) == target_norm:
                return t
        for c0 in range(-2, 3):
            for c1 in range(-2, 3):
                for c2 in range(-2, 3):
                    for c3 in range(-2, 3):
                        if c0 == c1 == c2 == c3 == 0: continue
                        t = tuple(c0*B[0][j] + c1*B[1][j] + c2*B[2][j] + c3*B[3][j] for j in range(4))
                        if self.norm(t) == target_norm:
                            return t
        raise RuntimeError(f"LLL failed to find generator of norm {target_norm} in BiquadUFD({self.q})! norms={[self.norm(tuple(v)) for v in B]}")

    def _find_sqrt_minus1_mod_pi(self, pi_k0, q0: int):
        """Find r in O_{K0} with r^2 == -1 (mod pi_k0) for odd prime pi_k0 of norm q0 = p or p^2."""
        p_rat = next(iter(sp.factorint(q0).keys()))
        if q0 == p_rat:
            # Residue field is F_p!
            if p_rat % 4 != 1:
                return None
            r = sp.sqrt_mod(p_rat - 1, p_rat)
            return (int(r), 0)
        else:
            # Inert prime pi_k0 = (p_rat, 0), residue field F_{p^2}!
            # -1 is ALWAYS a square in F_{p^2}!
            if p_rat % 4 == 1:
                return (int(sp.sqrt_mod(p_rat - 1, p_rat)), 0)
            # p_rat = 3 mod 4: solve (a + b*theta)^2 = -1 mod p_rat!
            # Note (2*theta - 1)^2 = D0 (mod p_rat) is a NQR mod p_rat (since pi_k0 is inert)!
            # Since -1 is ALSO a NQR mod p_rat, (-1 / D0) IS a QR mod p_rat!!
            # So (2*theta - 1) * sqrt(-1/D0 mod p) has square = D0 * (-1/D0) = -1 (mod p_rat)!!
            invD = pow(self.D0 % p_rat, -1, p_rat)
            c = sp.sqrt_mod((-invD) % p_rat, p_rat)
            assert c is not None
            # r = c * (2*theta - 1) = (-c mod p, 2*c mod p)!
            r = ((-c) % p_rat, (2 * c) % p_rat)
            sq_r = self.K0.mul(r, r)
            assert (sq_r[0] + 1) % p_rat == 0 and sq_r[1] % p_rat == 0
            return r

    def primes_above(self, p: int):
        """Return list of (Pi, norm_Pi) for all prime elements of O_L above rational prime p."""
        if p in self._prime_cache:
            return self._prime_cache[p]
        res = []
        if p == 2:
            if self.q == 5:
                # 2 is inert in K0=Q(sqrt(5)), ramifies in Q(i) -> unique prime Pi = 1 + i of norm 4!
                res = [((1, 0, 1, 0), 4)]
            else:
                # q in {7, 11}: 2 = w * w_bar splits in Q(sqrt(-7)) (for q=7), inert in Q(sqrt(-11)) (for q=11)!
                for pi0, q0 in self.K0.primes_above(2):
                    if q0 == 4:
                        res.append(((1, 0, 1, 0), 4))
                    else:
                        # Ideal <pi0, 1 + i> of norm 2!
                        b4 = [
                            self.from_K0(pi0),
                            self.from_K0(self.K0.mul(self.K0.theta, pi0)),
                            (1, 0, 1, 0),
                            (0, 1, 0, 1),
                        ]
                        Pi = self._lll_find_generator(b4, 2)
                        res.append((Pi, 2))
        else:
            for pi0, q0 in self.K0.primes_above(p):
                r = self._find_sqrt_minus1_mod_pi(pi0, q0)
                if r is None:
                    # Inert in L/K0: Pi = pi0 has norm q0^2!
                    Pi = self.from_K0(pi0)
                    assert self.norm(Pi) == q0 * q0
                    res.append((Pi, q0 * q0))
                else:
                    # Splits into <pi0, i - r> and <pi0, i + r>, each of norm q0!
                    for sgn in (+1, -1):
                        rs = (sgn * r[0], sgn * r[1])
                        # Element i - rs = (-rs[0], -rs[1], 1, 0)
                        imr = (-rs[0], -rs[1], 1, 0)
                        b4 = [
                            self.from_K0(pi0),
                            self.from_K0(self.K0.mul(self.K0.theta, pi0)),
                            imr,
                            self.mul(self.theta, imr),
                        ]
                        Pi = self._lll_find_generator(b4, q0)
                        # Verify distinct from already-added primes
                        if all(self.div_exact(Pi, old) is None for old, _ in res):
                            res.append((Pi, q0))
        # Verify product of norms (with ramification) equals p^4!
        # Check exact divisibility of p in O_L:
        rem = self.from_int(p)
        for Pi, _ in res:
            while True:
                q_div = self.div_exact(rem, Pi)
                if q_div is None: break
                rem = q_div
        assert self.norm(rem) == 1, f"Primes above {p} failed product check in BiquadUFD({self.q}): rem={rem}"
        self._prime_cache[p] = res
        return res

    def factor(self, x):
        n = self.norm(x)
        assert n > 0
        facs = {}
        cur = x
        for p in sorted(sp.factorint(n).keys()):
            for Pi, _ in self.primes_above(p):
                c = 0
                while True:
                    q_div = self.div_exact(cur, Pi)
                    if q_div is None: break
                    cur = q_div
                    c += 1
                if c > 0:
                    facs[Pi] = c
        assert self.norm(cur) == 1
        return facs, cur

    def minimize_ab(self, a, b):
        g = math.gcd(self.norm(a), self.norm(b))
        if g == 0:
            return a, b
        for p in sorted(sp.factorint(g).keys()):
            for Pi, _ in self.primes_above(p):
                Pi2 = self.mul(Pi, Pi)
                Pi4 = self.mul(Pi2, Pi2)
                while True:
                    qa = self.div_exact(a, Pi2)
                    qb = self.div_exact(b, Pi4)
                    if qa is None or qb is None: break
                    a, b = qa, qb
        return a, b

    def _ideal_hnf(self, g):
        """Exact 4x4 row-HNF of the principal ideal (g) = Z*g + Z*theta*g + Z*i*g + Z*i*theta*g."""
        if g in self._hnf_cache:
            return self._hnf_cache[g]
        M = [
            list(g),
            list(self.mul(self.theta, g)),
            list(self.mul(self.I, g)),
            list(self.mul(self.mul(self.I, self.theta), g)),
        ]
        # Reduce to lower-triangular HNF from col 3 down to col 0 so we can reduce (x0,x1,x2,x3) top-down!
        # Wait: standard upper-triangular HNF from col 0..3 works identically if we reduce col 0..3!
        # Let's do LOWER-triangular HNF (rows r=3,2,1,0 have pivots in cols 3,2,1,0):
        # Row 3 = (h30, h31, h32, h33), Row 2 = (h20, h21, h22, 0), Row 1 = (h10, h11, 0, 0), Row 0 = (h00, 0, 0, 0)!
        # Let's compute exact column-by-column Euclidean reduction for col = 3, 2, 1, 0!
        rows = [list(r) for r in M]
        for col in (3, 2, 1, 0):
            # Eliminate col from rows 0..col-1 using row `col` as pivot!
            # First ensure rows[col][col] > 0 (if 0, swap with any non-zero in 0..col):
            while True:
                nz = [r for r in range(col + 1) if rows[r][col] != 0]
                assert nz, "Degenerate ideal!"
                if len(nz) == 1 and nz[0] == col:
                    break
                # Pick row in nz with smallest |rows[r][col]|
                piv = min(nz, key=lambda r: abs(rows[r][col]))
                if piv != col:
                    rows[col], rows[piv] = rows[piv], rows[col]
                if rows[col][col] < 0:
                    rows[col] = [-c for c in rows[col]]
                pv = rows[col][col]
                for r in range(col):
                    if rows[r][col] != 0:
                        q_d = rows[r][col] // pv
                        rows[r] = [rows[r][j] - q_d * rows[col][j] for j in range(4)]
            if rows[col][col] < 0:
                rows[col] = [-c for c in rows[col]]
            # Reduce rows below (col+1..3) modulo rows[col][col] in column `col`!
            pv = rows[col][col]
            for r in range(col + 1, 4):
                q_d = rows[r][col] // pv
                if q_d != 0:
                    rows[r] = [rows[r][j] - q_d * rows[col][j] for j in range(4)]
        det = rows[0][0] * rows[1][1] * rows[2][2] * rows[3][3]
        assert det == self.norm(g), f"HNF det {det} != norm {self.norm(g)}"
        H = tuple(tuple(r) for r in rows)
        self._hnf_cache[g] = H
        return H

    def mod_hnf(self, x, H):
        """Canonical residue of x in O_L / (g) using lower-triangular HNF H."""
        v = list(x)
        for col in (3, 2, 1, 0):
            q_d = v[col] // H[col][col]
            if q_d != 0:
                row = H[col]
                for j in range(col + 1):
                    v[j] -= q_d * row[j]
        return (v[0], v[1], v[2], v[3])

    def _enumerate_hnf(self, H):
        """Return list of all canonical residues mod H (size = det(H))."""
        h0, h1, h2, h3 = H[0][0], H[1][1], H[2][2], H[3][3]
        return [(a, b, c, d) for d in range(h3) for c in range(h2) for b in range(h1) for a in range(h0)]

    def _local_solvable_prime(self, b1, a, b2, Pi, q_norm: int) -> bool:
        """Exact local solvability of w^2 = b1*u^4 + a*u^2*v^2 + b2*v^4 at prime Pi of norm q_norm in O_L."""
        p_rat = next(iter(sp.factorint(q_norm).keys()))
        is_2 = (p_rat == 2)
        if is_2:
            # Ramification index e_2 of Pi over 2:
            #   q=5:  2 = -i*(1+i)^2 -> e_2 = 2 (norm 4)
            #   q=7:  2 = Pi1^2 * Pi2^2 -> e_2 = 2 (norm 2)
            #   q=11: 2 = -i*(1+i)^2 -> e_2 = 2 (norm 4)
            e2 = 2
            sq_prec = 2 * e2 + 1  # = 5!
        else:
            sq_prec = 1

        H_pi = self._ideal_hnf(Pi)
        reps = self._enumerate_hnf(H_pi)

        if is_2:
            Pi_sq = self.pow(Pi, sq_prec)
            H_sq = self._ideal_hnf(Pi_sq)
            # Precompute ALL unit squares mod Pi^5!
            # Wait: det(H_sq) = q_norm^5 = 32 (for q=7) or 1024 (for q=5, 11) -> TINY!
            unit_squares = set()
            for el in self._enumerate_hnf(H_sq):
                if self.mod_hnf(el, H_pi) != self.zero:
                    unit_squares.add(self.mod_hnf(self.mul(el, el), H_sq))

            def is_loc_sq(val):
                if val == self.zero:
                    return True
                vv = self.val(val, Pi)
                if vv & 1:
                    return False
                u_part = self.div_exact(val, self.pow(Pi, vv))
                return self.mod_hnf(u_part, H_sq) in unit_squares
        else:
            e_leg = (q_norm - 1) // 2

            def is_loc_sq(val):
                if val == self.zero:
                    return True
                vv = self.val(val, Pi)
                if vv & 1:
                    return False
                u_part = self.div_exact(val, self.pow(Pi, vv))
                r = self.mod_hnf(u_part, H_pi)
                if r == self.zero:
                    return False
                # Fast exponentiation r^((q_norm - 1)/2) mod H_pi!
                res = self.one
                base = r
                ee = e_leg
                while ee > 0:
                    if ee & 1:
                        res = self.mod_hnf(self.mul(res, base), H_pi)
                    base = self.mod_hnf(self.mul(base, base), H_pi)
                    ee >>= 1
                return res == self.one

        if is_loc_sq(b1) or is_loc_sq(b2):
            return True

        disc_q = self.sub(self.mul(a, a), self.mul((4, 0, 0, 0), self.mul(b1, b2)))
        vb1, vb2 = self.val(b1, Pi), self.val(b2, Pi)
        vd_disc = self.val(disc_q, Pi) if disc_q != self.zero else 0
        if (not is_2) and vb1 == 0 and vb2 == 0 and vd_disc == 0:
            return True  # Hasse-Weil on smooth genus-1 curve over F_{q_norm}!

        # Fast check if q_norm is large (e.g. inert prime p^2 >= 500):
        # First check if b1*t^4 + a*t^2 + b2 has a smooth point mod Pi (only needed when bad)!
        max_depth = max(12, vd_disc + vb1 + vb2 + sq_prec + 6)
        Pi_pows = [self.pow(Pi, k) for k in range(max_depth + 2)]

        def search_branch(c0, c1, c2):
            stack = [(r, 1) for r in reps]
            while stack:
                t0, k = stack.pop()
                t2 = self.mul(t0, t0)
                t4 = self.mul(t2, t2)
                val = self.add(self.add(self.mul(c0, t4), self.mul(c1, t2)), c2)
                if val == self.zero or is_loc_sq(val):
                    return True
                v = self.val(val, Pi)
                if k >= v + sq_prec:
                    continue
                t3 = self.mul(t2, t0)
                deriv = self.add(self.mul((4, 0, 0, 0), self.mul(c0, t3)), self.mul((2, 0, 0, 0), self.mul(c1, t0)))
                vd = 1000 if deriv == self.zero else self.val(deriv, Pi)
                if v > 2 * vd:
                    return True
                eff_k = min(2 * k, k + vd)
                if eff_k >= v + sq_prec:
                    continue
                if k >= max_depth:
                    raise RuntimeError(f"Biquad local solver hit max_depth at Pi={Pi}, q_norm={q_norm}")
                pk = Pi_pows[k]
                for r in reps:
                    stack.append((self.add(t0, self.mul(r, pk)), k + 1))
            return False

        if search_branch(b1, a, b2):
            return True
        Pi2 = self.mul(Pi, Pi)
        Pi4 = self.mul(Pi2, Pi2)
        return search_branch(self.mul(b2, Pi4), self.mul(a, Pi2), b1)

    def two_isogeny_rank_ub(self, a, b, label=""):
        """Exact 2-isogeny descent L-rank upper bound for Y^2 = X*(X^2 + a*X + b) over L."""
        a, b = self.minimize_ab(a, b)
        a_hat = self.mul((-2, 0, 0, 0), a)
        b_hat = self.sub(self.mul(a, a), self.mul((4, 0, 0, 0), b))
        a_hat, b_hat = self.minimize_ab(a_hat, b_hat)

        def selmer_size(aa, bb):
            facs_b, _ = self.factor(bb)
            support = list(facs_b.keys())
            gens = list(self.unit_gens) + support
            disc_q = self.sub(self.mul(aa, aa), self.mul((4, 0, 0, 0), bb))
            bad_norm = 2 * self.norm(bb) * self.norm(disc_q)
            bad_primes = []
            for p in sorted(sp.factorint(bad_norm).keys()):
                for Pi, qn in self.primes_above(p):
                    if p == 2 or self.val(bb, Pi) > 0 or self.val(disc_q, Pi) > 0:
                        bad_primes.append((Pi, qn))
            # Sort bad_primes: small norm first (and p=2 last if norm 4, or small odd primes first for fast rejection!)
            bad_primes.sort(key=lambda t: (t[1], 1 if t[1] <= 4 else 0))
            solvable = 0
            n_g = len(gens)
            for mask in range(1 << n_g):
                d = self.one
                for bit in range(n_g):
                    if (mask >> bit) & 1:
                        d = self.mul(d, gens[bit])
                b1 = d
                b2 = self.div_exact(bb, d)
                assert b2 is not None
                ok = True
                for Pi, qn in bad_primes:
                    if not self._local_solvable_prime(b1, aa, b2, Pi, qn):
                        ok = False
                        break
                if ok:
                    solvable += 1
            assert solvable > 0 and (solvable & (solvable - 1)) == 0, f"Biquad Selmer {solvable} not power of 2 for {label}!"
            return solvable

        s1 = selmer_size(a, b)
        s2 = selmer_size(a_hat, b_hat)
        ub = int(round(math.log2(s1) + math.log2(s2))) - 2
        return ub, s1, s2

    def three_center_rank_ub(self, R1, R2, label=""):
        """Exact 3-center 2-isogeny L-rank upper bound for Y^2 = X*(X + R1)*(X + R2) over L."""
        # Minimize common square pi^2 dividing both R1 and R2!
        g = math.gcd(self.norm(R1), self.norm(R2))
        for p in sorted(sp.factorint(g).keys()):
            for Pi, _ in self.primes_above(p):
                Pi2 = self.mul(Pi, Pi)
                while True:
                    q1, q2 = self.div_exact(R1, Pi2), self.div_exact(R2, Pi2)
                    if q1 is None or q2 is None: break
                    R1, R2 = q1, q2
        centers = [
            (R1, R2),
            (self.neg(R1), self.sub(R2, R1)),
            (self.neg(R2), self.sub(R1, R2)),
        ]
        res = []
        for idx, (s1, s2) in enumerate(centers):
            aa = self.add(s1, s2)
            bb = self.mul(s1, s2)
            res.append(self.two_isogeny_rank_ub(aa, bb, f"{label}_c{idx}"))
        best = min(r[0] for r in res)
        return best, res


if __name__ == "__main__":
    # === 1. SELF-TEST: BiquadUFD(5, 7, 11) prime factorization & sanity check against Orb3 on (10,1) ===
    print("=== SELF-TEST: BiquadUFD(5, 7, 11) ===", flush=True)
    for q in (5, 7, 11):
        L = BiquadUFD(q)
        for p in (2, 3, 5, 7, 11, 13, 17, 101):
            ps = L.primes_above(p)
        print(f"  BiquadUFD({q}) primes_above(2..101) PASS! eta={L.eta}, norm(eta)={L.norm(L.eta)}", flush=True)

    # === 2. EXACT 3-CENTER BIQUADRATIC L-RANK AUDIT OF ALL 3 ORBITS (Orb1, Orb2, Orb3) ON:
    #        - (10, 1) [S=101, q=5,  m=2]: C12=E5 rank 1 -> pins Orb1! (and C23=E0 rank 2 -> Orb3!)
    #        - (11, 8) [S=185, q=11, m=4]: C13=E4 rank 1 -> pins Orb2! (and C23=E0 rank 2 -> Orb3!)
    #        - (14, 1) [S=197, q=7,  m=2]: C23=E0 rank 1 -> pins Orb3!
    # ===
    for u, v, q, m, pin_orb in [
        (10, 1, 5,  2, "Orb1 (pinned by rank-1 C12=E5!)"),
        (11, 8, 11, 4, "Orb2 (pinned by rank-1 C13=E4!)"),
        (14, 1, 7,  2, "Orb3 (pinned by rank-1 C23=E0!)"),
    ]:
        t0 = time.time()
        S = u*u + v*v; A = 4*u*v
        L = BiquadUFD(q)
        sq = L.mul(L.from_int(m), L.sqrt_q)       # sqrt(2uv) in O_L
        isq = L.mul(L.I, sq)                      # i*sqrt(2uv) in O_L
        r1 = L.from_Qi(0, A)
        r2 = L.from_Qi(0, -A)
        r3 = L.mul(L.from_int(2*(u - v)), sq)
        r4 = L.neg(r3)
        r5 = L.mul(L.from_int(2*(u + v)), isq)
        r6 = L.neg(r5)
        x_deg = L.from_int(2*(u*u - v*v))

        print(f"\n================ ({u}, {v}) [S={S}, L=Q(i,sqrt({q}))] | {pin_orb} ================", flush=True)
        # Compute exact degenerate twists gamma for Orb1, Orb2, Orb3 at BOTH x = +x_deg and x = -x_deg!
        # Orb1: Y^2 = gamma1 * (x-r5)(x-r6)(x-r2)(x-r4)  [drops r1, r3; gamma1 = S*(x_deg - r1)*(x_deg - r3) = S*(x_deg+r2)*(x_deg+r4)?
        #   WAIT: check carefully! On X_{E0,E2}, Y^2 = (x-r1)(x-r2)(x-r3)(x-r4)(x-r5)(x-r6) = (x^2+A^2)*Q2*Q3 = sq * S*sq * S*sq = sq!
        #   So (x-r5)(x-r6)(x-r2)(x-r4) = Y^2 / ((x-r1)(x-r3)) => gamma1 = (x_deg - r1)*(x_deg - r3) (NO extra S needed since Q1*Q2*Q3 = sq!!)!
        #   Wait: double-check! Q1*Q2*Q3 = (G/w)^2 * S*((w^2-A)/w)^2 * S*((w^2+A)/w)^2 = (S*G*(w^4-A^2)/w^3)^2 = PERFECT SQUARE IN Q!!
        #   SO FOR *EVERY* 4-ROOT SUBSET {c1,c2,c3,c4} DROPPING {d1,d2}:
        #     (x-c1)(x-c2)(x-c3)(x-c4) = Y^2 / ((x-d1)(x-d2)) => EXACT TWIST AT x_deg IS LITERALLY gamma = (x_deg - d1)*(x_deg - d2)!!
        for oname, (c1, c2, c3, c4), (d1, d2) in [
            ("Orb1_drop(r1,r3)", (r5, r6, r2, r4), (r1, r3)),
            ("Orb2_drop(r1,r5)", (r3, r4, r2, r6), (r1, r5)),
            ("Orb3_drop(r3,r5)", (r1, r2, r4, r6), (r3, r5)),
        ]:
            # Compute R1 = (c4-c3)*(c2-c1), R2 = (c4-c2)*(c3-c1)
            R1_0 = L.mul(L.sub(c4, c3), L.sub(c2, c1))
            R2_0 = L.mul(L.sub(c4, c2), L.sub(c3, c1))
            # Check BOTH x = +x_deg and x = -x_deg (note: at -x_deg, (-x_deg - d1)(-x_deg - d2) = (x_deg + d1)(x_deg + d2))!
            for tag, xv in [("+x_deg", x_deg), ("-x_deg", L.neg(x_deg))]:
                gam = L.mul(L.sub(xv, d1), L.sub(xv, d2))
                # Reduce gam by removing square factors in O_L (keep exact square class!)
                facs_g, u_g = L.factor(gam)
                gam_sf = u_g
                for Pi, ex in facs_g.items():
                    if ex & 1:
                        gam_sf = L.mul(gam_sf, Pi)
                R1 = L.mul(gam_sf, R1_0)
                R2 = L.mul(gam_sf, R2_0)
                best, details = L.three_center_rank_ub(R1, R2, f"{u}_{v}_{oname}_{tag}")
                flag = "  <=== BIQUADRATIC L-CHABAUTY READY (<= 3)!!" if best <= 3 else ""
                print(f"  {oname:17s} {tag:6s}: 3-center L_ub = {best}  centers={details}{flag}", flush=True)
        print(f"  (fiber elapsed: {time.time()-t0:.1f}s)", flush=True)
