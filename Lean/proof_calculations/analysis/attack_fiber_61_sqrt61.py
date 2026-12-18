#!/usr/bin/env python3
"""
BREAKTHROUGH ATTACK ON FIBER (6, 5) [S = d = 61] (the rank-10 = 2g boundary of v7.0):

Exploits our NEW uniform real-quadratic splitting of the 3rd bielliptic genus-2 quotient
X_{E1, E2}(u, v) over K = Q(sqrt(S)):
  For ANY coprime (u, v) with S = u^2 + v^2, t = G / D in Q satisfies:
    (1) t^2 - 1             = (4*u*v*w / D)^2                   = square in Q
    (2) S - (u - v)^2 * t^2 = 2*u*v*S * ((w^2 - 4*u*v) / D)^2   = 2*u*v * square in K = Q(sqrt(S))
    (3) (u + v)^2 * t^2 - S = 2*u*v*S * ((w^2 + 4*u*v) / D)^2   = 2*u*v * square in K = Q(sqrt(S))

Over K = Q(sqrt(61)) [CLASS NUMBER h_K = 1, UFD O_K = Z[(1+sqrt(61))/2],
fundamental unit eps = (39 + 5*sqrt(61))/2 = 17 + 5*theta, N(eps) = -1]:
  ALL SIX ROOTS of X_{E1, E2}(6, 5) split completely over K:
    t - 1,  t + 1,  sqrt(61) - t,  sqrt(61) + t,  11*t - sqrt(61),  11*t + sqrt(61).

Tests ALL C(6, 3) = 20 elliptic 2-coverings of X_{E1, E2}(6, 5) over K = Q(sqrt(61))
via exact 3-center 2-isogeny descent over O_K!
"""
import math
from itertools import combinations
import sympy as sp
import sys
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))


class QuadField61:
    """
    Exact UFD arithmetic in O_K = Z[theta], theta = (1 + sqrt(61)) / 2,
    minimal polynomial theta^2 - theta - 15 = 0 (disc = 61, h_K = 1).
    Elements represented as (a, b) = a + b * theta.
    sqrt(61) = -1 + 2*theta = (-1, 2).
    Fundamental unit: eps = (39 + 5*sqrt(61)) / 2 = 17 + 5*theta = (17, 5), N(eps) = -1.
    Units modulo squares: {1, -1, eps, -eps} (4 classes).
    """
    def __init__(self):
        self.D = 61
        self.tr_th = 1
        self.nm_th = -15
        self.sqrtD = (-1, 2)
        self.eps = (17, 5)
        assert self.norm(self.eps) == -1
        assert self.mul(self.sqrtD, self.sqrtD) == (61, 0)
        self.units_mod_sq = [(1, 0), (-1, 0), self.eps, (-self.eps[0], -self.eps[1])]
        self.th_p = (1.0 + math.sqrt(61.0)) / 2.0
        self.th_m = (1.0 - math.sqrt(61.0)) / 2.0
        self._prime_cache = {}

    def add(self, x, y): return (x[0] + y[0], x[1] + y[1])
    def sub(self, x, y): return (x[0] - y[0], x[1] - y[1])
    def neg(self, x): return (-x[0], -x[1])
    def mul(self, x, y):
        a, b = x; c, d = y
        return (a * c + 15 * b * d, a * d + b * c + b * d)
    def conj(self, x):
        return (x[0] + x[1], -x[1])
    def norm(self, x):
        return x[0] * x[0] + x[0] * x[1] - 15 * x[1] * x[1]
    def divmod(self, x, y):
        ny = self.norm(y)
        num = self.mul(x, self.conj(y))
        if num[0] % ny == 0 and num[1] % ny == 0:
            return (num[0] // ny, num[1] // ny)
        return None
    def val(self, x, pi):
        if x == (0, 0): return 1000, (0, 0)
        v, cur = 0, x
        while True:
            q = self.divmod(cur, pi)
            if q is None: return v, cur
            cur = q; v += 1
    def real_vals(self, x):
        return (x[0] + x[1] * self.th_p, x[0] + x[1] * self.th_m)

    def find_prime_above(self, p):
        if p in self._prime_cache:
            return self._prime_cache[p]
        if p == 61:
            res = [self.sqrtD]
            self._prime_cache[p] = res
            return res
        if p == 2:
            res = [(2, 0)]
            self._prime_cache[p] = res
            return res
        leg = pow(61 % p, (p - 1) // 2, p)
        if leg == p - 1:
            res = [(p, 0)]
            self._prime_cache[p] = res
            return res
        r = next(x for x in range(p) if (x * x - x - 15) % p == 0)
        B = (2 * r - 1) % (2 * p)
        if B > p: B -= 2 * p
        if (B * B - 61) % (4 * p) != 0:
            B = B + p if B <= 0 else B - p
        assert (B * B - 61) % (4 * p) == 0
        A = p
        C = (B * B - 61) // (4 * p)
        m0 = (B - 1) // 2
        v1 = (p, 0)
        v2 = (m0, 1)
        assert self.norm(v1) == p * A and self.norm(v2) == p * C
        sd = 7
        a_f, b_f, c_f = A, B, C
        e1, e2 = v1, v2
        for _ in range(300):
            if abs(a_f) == 1:
                break
            if abs(c_f) == 1:
                e1, e2 = e2, self.neg(e1)
                a_f, b_f, c_f = c_f, -b_f, a_f
                break
            if c_f > 0:
                if b_f + sd >= 0:
                    k = (b_f + sd) // (2 * c_f)
                else:
                    k = -((-b_f - sd + 2 * c_f - 1) // (2 * c_f))
                if k == 0 and abs(b_f) <= abs(c_f):
                    k = int(round(b_f / (2.0 * c_f)))
            else:
                ac = -c_f
                if b_f + sd >= 0:
                    k = -((b_f + sd) // (2 * ac))
                else:
                    k = ((-b_f - sd + 2 * ac - 1) // (2 * ac))
            if k == 0:
                k = 1 if (b_f * c_f >= 0) else -1
            new_e1 = e2
            new_e2 = self.add(self.neg(e1), (k * e2[0], k * e2[1]))
            new_a = c_f
            new_b = -b_f + 2 * c_f * k
            new_c = a_f - b_f * k + c_f * k * k
            e1, e2 = new_e1, new_e2
            a_f, b_f, c_f = new_a, new_b, new_c
        assert abs(self.norm(e1)) == p, f"Failed to split p={p}: got norm {self.norm(e1)}"
        pi = e1
        pi_c = self.conj(pi)
        assert self.divmod(pi, pi_c) is None
        res = [pi, pi_c]
        self._prime_cache[p] = res
        return res

    def prime_factors(self, N):
        if N == 0: return []
        res = []
        for p in sorted(sp.factorint(abs(N)).keys()):
            res.extend(self.find_prime_above(p))
        return res

    def sqfree(self, x):
        assert x != (0, 0)
        for pi in self.prime_factors(self.norm(x)):
            pi2 = self.mul(pi, pi)
            while True:
                q = self.divmod(x, pi2)
                if q is None: break
                x = q
        eps2 = self.mul(self.eps, self.eps)
        eps2_inv = self.conj(eps2)
        while True:
            c1 = self.mul(x, eps2)
            c2 = self.mul(x, eps2_inv)
            sz = lambda z: z[0]*z[0] + z[1]*z[1]
            if sz(c1) < sz(x): x = c1
            elif sz(c2) < sz(x): x = c2
            else: break
        return x

    def is_local_square(self, x, pi):
        if x == (0, 0): return True
        v, u = self.val(x, pi)
        if v % 2 != 0: return False
        np_ = abs(self.norm(pi))
        if np_ == 4:
            u8 = (u[0] % 8, u[1] % 8)
            for a in range(8):
                for b in range(8):
                    sq = self.mul((a, b), (a, b))
                    if (sq[0] % 8, sq[1] % 8) == u8:
                        return True
            return False
        elif pi[1] == 0:
            p = abs(pi[0])
            res, base, exp = (1, 0), (u[0] % p, u[1] % p), (p * p - 1) // 2
            while exp > 0:
                if exp & 1:
                    t = self.mul(res, base); res = (t[0] % p, t[1] % p)
                t = self.mul(base, base); base = (t[0] % p, t[1] % p)
                exp >>= 1
            return res == (1, 0)
        elif np_ == 61:
            u_mod = (u[0] + 31 * u[1]) % 61
            assert u_mod != 0
            return pow(u_mod, 30, 61) == 1
        else:
            p = np_
            pa, pb = pi
            th_mod = (-pa * pow(pb, -1, p)) % p
            u_mod = (u[0] + u[1] * th_mod) % p
            assert u_mod != 0
            return pow(u_mod, (p - 1) // 2, p) == 1

    def has_real_quartic_sol(self, b1, a, b2):
        for idx in (0, 1):
            rb1 = self.real_vals(b1)[idx]
            ra = self.real_vals(a)[idx]
            rb2 = self.real_vals(b2)[idx]
            if rb1 > 0 or rb2 > 0:
                continue
            if ra > 0 and ra * ra - 4 * rb1 * rb2 >= -1e-9:
                continue
            return False
        return True

    def has_local_quartic_sol(self, b1, a, b2, pi):
        if self.is_local_square(b1, pi) or self.is_local_square(b2, pi):
            return True
        np_ = abs(self.norm(pi))
        if np_ == 4:
            residues = [(r, s) for r in range(2) for s in range(2)]
            margin = 3
        elif pi[1] == 0:
            p = abs(pi[0])
            residues = [(r, s) for r in range(p) for s in range(p)]
            margin = 1
        else:
            residues = [(r, 0) for r in range(np_)]
            margin = 1

        disc = self.sub(self.mul(a, a), self.mul((4, 0), self.mul(b1, b2)))
        vd_disc = 0 if disc == (0, 0) else self.val(disc, pi)[0]
        vb1, vb2 = self.val(b1, pi)[0], self.val(b2, pi)[0]
        max_depth = max(10, vd_disc + vb1 + vb2 + margin + 5)

        def kpow(z, k):
            res, base = (1, 0), z
            while k > 0:
                if k & 1: res = self.mul(res, base)
                base = self.mul(base, base); k >>= 1
            return res

        def branch(c0, c1, c2):
            stack = [(r, 1) for r in residues]
            while stack:
                t0, k = stack.pop()
                t2 = self.mul(t0, t0); t4 = self.mul(t2, t2)
                val = self.add(self.add(self.mul(c0, t4), self.mul(c1, t2)), c2)
                if val == (0, 0) or self.is_local_square(val, pi):
                    return True
                v, _ = self.val(val, pi)
                if k >= v + margin:
                    continue
                t3 = self.mul(t2, t0)
                der = self.add(self.mul((4, 0), self.mul(c0, t3)), self.mul((2, 0), self.mul(c1, t0)))
                vd = 1000 if der == (0, 0) else self.val(der, pi)[0]
                if v > 2 * vd + (2 if np_ == 4 else 0):
                    return True
                if min(2 * k, k + vd) >= v + margin:
                    continue
                if k >= max_depth:
                    return None
                pk = kpow(pi, k)
                for r in residues:
                    stack.append((self.add(t0, self.mul(r, pk)), k + 1))
            return False

        r1 = branch(b1, a, b2)
        if r1 is True: return True
        pi2 = self.mul(pi, pi); pi4 = self.mul(pi2, pi2)
        r2 = branch(self.mul(b2, pi4), self.mul(a, pi2), b1)
        if r2 is True: return True
        assert r1 is False and r2 is False, f"Uncertain quartic at pi={pi}"
        return False

    def two_isog_ub(self, a, b):
        def selmer(A, B):
            disc = self.sub(self.mul(A, A), self.mul((4, 0), B))
            bad_norm = 2 * abs(self.norm(B)) * abs(self.norm(disc))
            all_p = self.prime_factors(bad_norm)
            bad_p = [pi for pi in all_p if self.divmod((2, 0), pi) is not None
                     or self.divmod(B, pi) is not None or self.divmod(disc, pi) is not None]
            div_p = [pi for pi in self.prime_factors(self.norm(B)) if self.divmod(B, pi) is not None]
            divs = list(self.units_mod_sq)
            for pi in div_p:
                divs = divs + [self.sqfree(self.mul(d, pi)) for d in divs]
            uniq = []
            seen = set()
            for d in divs:
                sd = self.sqfree(d)
                if sd not in seen:
                    seen.add(sd)
                    uniq.append(sd)
            sel = []
            for d in uniq:
                b2_q = self.divmod(B, d)
                assert b2_q is not None, f"d={d} does not divide B={B}"
                if not self.has_real_quartic_sol(d, A, b2_q):
                    continue
                if all(self.has_local_quartic_sol(d, A, b2_q, pi) for pi in bad_p):
                    sel.append(d)
            return sel

        S1 = selmer(a, b)
        S2 = selmer(self.mul((-2, 0), a), self.sub(self.mul(a, a), self.mul((4, 0), b)))
        ub = int(round(math.log2(len(S1) * len(S2)))) - 2
        return ub, len(S1), len(S2)

    def three_center_ub(self, r1, r2):
        g_n = math.gcd(abs(self.norm(r1)), abs(self.norm(r2)))
        for pi in self.prime_factors(g_n):
            pi2 = self.mul(pi, pi)
            while True:
                q1, q2 = self.divmod(r1, pi2), self.divmod(r2, pi2)
                if q1 is None or q2 is None: break
                r1, r2 = q1, q2
        centers = [
            (r1, r2),
            (self.neg(r1), self.sub(r2, r1)),
            (self.neg(r2), self.sub(r1, r2)),
        ]
        ubs = [self.two_isog_ub(self.add(s1, s2), self.mul(s1, s2))[0] for s1, s2 in centers]
        return min(ubs), ubs


def run_attack_61():
    K = QuadField61()
    print("=== VERIFYING O_K = Z[(1+sqrt(61))/2] UFD ARITHMETIC ===")
    for p in [2, 3, 5, 7, 11, 13, 19, 61]:
        pis = K.find_prime_above(p)
        print(f"  p={p:2d}: primes = {pis}, norms = {[K.norm(pi) for pi in pis]}")

    sq61 = K.sqrtD
    rt = {
        "p1":  (11, 0),
        "m1":  (-11, 0),
        "ps":  K.mul((11, 0), sq61),
        "ms":  K.mul((-11, 0), sq61),
        "p11": sq61,
        "m11": K.neg(sq61),
    }
    val_at_deg = {k: K.sub((61, 0), v) for k, v in rt.items()}
    print("\n=== TESTING ALL C(6,3) = 20 ELLIPTIC 2-COVERINGS OF X_{E1,E2}(6,5) OVER Q(sqrt(61)) AT t = 61/11 ===")
    names = list(rt.keys())
    for c1, c2, c3 in combinations(names, 3):
        gamma = K.sqfree(K.mul(val_at_deg[c1], K.mul(val_at_deg[c2], val_at_deg[c3])))
        rr1 = K.mul(gamma, K.sub(rt[c1], rt[c2]))
        rr2 = K.mul(gamma, K.sub(rt[c1], rt[c3]))
        mu, ubs = K.three_center_ub(rr1, rr2)
        tag = " <-- RANK <= 1 CANDIDATE!!" if mu <= 1 else ""
        print(f"  ({c1:3s}, {c2:3s}, {c3:3s}) | gamma={str(gamma):14s} (N={K.norm(gamma):6d}) | min_ub = {mu} {ubs}{tag}", flush=True)


if __name__ == "__main__":
    run_attack_61()
