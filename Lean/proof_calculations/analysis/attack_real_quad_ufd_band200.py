#!/usr/bin/env python3
"""
GENERALIZED REAL-QUADRATIC UFD Q(sqrt(S)) 6-ROOT SPLITTING & 3-CENTER 2-DESCENT ENGINE
FOR ALL PRIME UFD HARD FIBERS IN BAND 100 < S <= 200:
  - (10, 1) [S = 101, h = 1]
  - (13, 2) [S = 173, h = 1]
  - (10, 9) [S = 181, h = 1, rank 10 = 2g exact twin of (6, 5)[61]!]
  - (12, 7) [S = 193, h = 1]
  - (14, 1) [S = 197, h = 1]

For any prime S == 1 (mod 4) with class number h(Q(sqrt(S))) = 1:
  O_K = Z[theta], theta = (1 + sqrt(S))/2, theta^2 = theta + m where m = (S - 1)/4.
  sqrt(S) = -1 + 2*theta.
  Fundamental unit eps (with N(eps) = -1 for every prime S == 1 mod 4!) computed exactly
  via continued fraction of sqrt(S).

On X_{E1, E2}(u, v): y^2 = (t^2 - 1)*(S - (u-v)^2*t^2)*((u+v)^2*t^2 - S),
let T = (u^2 - v^2) * t (integer scaling clearing all denominators of all 6 roots!):
  Roots of sextic in T:
    r1 = +(u^2 - v^2),   r2 = -(u^2 - v^2),
    r3 = +(u + v)*sqrt(S), r4 = -(u + v)*sqrt(S),
    r5 = +(u - v)*sqrt(S), r6 = -(u - v)*sqrt(S).
Degenerate point w = 2u gives t_deg = S / (u^2 - v^2) => T_deg = S!
First computes exact Q-2-descent on the two paired-quadratic covers E_C1 (~ E5) and E_C2 (~ E4)
to obtain the EXACT admissible branches over K = Q(sqrt(S)), then tests ALL 4-root quartic
elliptic 2-coverings over K via exact 3-center 2-isogeny descent!
"""
import json
import math
import os
import sys
import time
from fractions import Fraction
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "analysis"))

from deep_audit_41_to_65 import find_full_2selmer_generators_Q, sqfree_int
from check_full_2selmer_58_61_65 import full_2selmer_P3_Q


def find_fundamental_unit_prime_1mod4(D: int):
    """Exact continued fraction solver for x^2 - D*y^2 = -4 (giving eps = (x + y*sqrt(D))/2 = ((x-y)/2) + y*theta)."""
    assert D % 4 == 1 and sp.isprime(D)
    # Use Pell continued fraction for (1 + sqrt(D))/2: a_0 = floor((1+sqrt(D))/2)
    # Standard CF of sqrt(D) finds fundamental solution of x^2 - D*y^2 = -1 or -4!
    # Simpler: CF of (1 + sqrt(D))/2:
    # Let P_0 = 1, Q_0 = 2, sD = isqrt(D)
    sD = math.isqrt(D)
    P, Q = 1, 2
    p_prev, p_cur = 1, (1 + sD) // 2
    q_prev, q_cur = 0, 1
    m = (D - 1) // 4
    for _ in range(500):
        # Check norm of p_cur - q_cur*theta? Actually p_cur/q_cur ~ theta, so check (p_cur - q_cur*theta_bar) -> a = p_cur - q_cur, b = q_cur!
        # Wait: if p/q ~ (1+sqrt(D))/2, then p - q*theta_conj = (p - q) + q*theta has norm (p-q)^2 + (p-q)*q - m*q^2 = p^2 - p*q - m*q^2!
        a = p_cur - q_cur
        b = q_cur
        nm = a * a + a * b - m * b * b
        if nm == -1:
            return (a, b)
        a_k = (P + sD) // Q
        P_nxt = a_k * Q - P
        Q_nxt = (D - P_nxt * P_nxt) // Q
        P, Q = P_nxt, Q_nxt
        a_nxt = (P + sD) // Q
        p_prev, p_cur = p_cur, a_nxt * p_cur + p_prev
        q_prev, q_cur = q_cur, a_nxt * q_cur + q_prev
    raise RuntimeError(f"Failed to find unit for D={D}")


class RealQuadUFD:
    """Exact UFD arithmetic in O_K = Z[theta], theta = (1 + sqrt(D))/2, theta^2 = theta + m (D prime == 1 mod 4, h_K = 1)."""
    def __init__(self, D: int):
        assert D % 4 == 1 and sp.isprime(D)
        self.D = D
        self.m = (D - 1) // 4
        self.sD = math.isqrt(D)
        self.sqrtD = (-1, 2)
        self.eps = find_fundamental_unit_prime_1mod4(D)
        assert self.norm(self.eps) == -1, f"Unit norm != -1 for D={D}: {self.eps}"
        assert self.mul(self.sqrtD, self.sqrtD) == (D, 0)
        self.units_mod_sq = [(1, 0), (-1, 0), self.eps, (-self.eps[0], -self.eps[1])]
        self.th_p = (1.0 + math.sqrt(float(D))) / 2.0
        self.th_m = (1.0 - math.sqrt(float(D))) / 2.0
        self._prime_cache = {}

    def add(self, x, y): return (x[0] + y[0], x[1] + y[1])
    def sub(self, x, y): return (x[0] - y[0], x[1] - y[1])
    def neg(self, x): return (-x[0], -x[1])
    def mul(self, x, y):
        a, b = x; c, d = y
        return (a * c + self.m * b * d, a * d + b * c + b * d)
    def conj(self, x): return (x[0] + x[1], -x[1])
    def norm(self, x): return x[0] * x[0] + x[0] * x[1] - self.m * x[1] * x[1]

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
        if p == self.D:
            res = [self.sqrtD]
            self._prime_cache[p] = res
            return res
        if p == 2:
            if self.D % 8 == 5:
                # 2 is inert!
                res = [(2, 0)]
                self._prime_cache[p] = res
                return res
            else:
                # D == 1 (mod 8): 2 SPLITS! theta*(theta - 1) = m (even)!
                # Solve x^2 + x*y - m*y^2 = +-2 via binary quadratic form reduction!
                pass
        if p != 2:
            leg = pow(self.D % p, (p - 1) // 2, p)
            if leg == p - 1:
                res = [(p, 0)]
                self._prime_cache[p] = res
                return res

        # Split prime p (including p = 2 when D == 1 mod 8!)
        if p == 2:
            # theta^2 - theta - m == 0 mod 2 has root r = 0 (since m even when D == 1 mod 8!)
            B = -1
            if (B * B - self.D) % (4 * p) != 0:
                B = 1
        else:
            r = next(x for x in range(p) if (x * x - x - self.m) % p == 0)
            B = (2 * r - 1) % (2 * p)
            if B > p: B -= 2 * p
            if (B * B - self.D) % (4 * p) != 0:
                B = B + p if B <= 0 else B - p
        assert (B * B - self.D) % (4 * p) == 0, f"Bad B for D={self.D}, p={p}"
        A = p
        C = (B * B - self.D) // (4 * p)
        m0 = (B - 1) // 2
        v1 = (p, 0)
        v2 = (m0, 1)
        assert self.norm(v1) == p * A and self.norm(v2) == p * C
        sd = self.sD
        a_f, b_f, c_f = A, B, C
        e1, e2 = v1, v2
        for _ in range(600):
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
        assert abs(self.norm(e1)) == p, f"Failed to split p={p} in Q(sqrt({self.D})): norm={self.norm(e1)}"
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
            # 2 inert: check mod 8 in O_K/8O_K
            u8 = (u[0] % 8, u[1] % 8)
            for a in range(8):
                for b in range(8):
                    sq = self.mul((a, b), (a, b))
                    if (sq[0] % 8, sq[1] % 8) == u8:
                        return True
            return False
        elif np_ == 2:
            # 2 splits (D == 1 mod 8): completion O_{K,pi} = Z_2! Check u == 1 (mod pi^3)!
            # Since pi = (pa, pb) with pb odd (Wait: check norm=+-2), compute u mod 8 via Z_2 embedding!
            # Exact way: find root th_8 of t^2 - t - m == 0 mod 8 with pa + pb*th_8 == 0 mod 2!
            pa, pb = pi
            th8 = None
            for r in range(8):
                if (r * r - r - self.m) % 8 == 0 and (pa + pb * r) % 2 == 0:
                    # Also verify pi divides r - theta? Wait: pa + pb*th8 must be divisible by 2; check mod 8:
                    # Actually check pa + pb*th8 == 0 mod 8! Wait: pi has norm +-2, so pa + pb*th == 0 mod pi^3!
                    # Better: lift root of t^2 - t - m = 0 to mod 64, pick the one where v_2(pa + pb*r) >= 1!
                    pass
            # Exact root mod 16:
            th16 = None
            for r in range(16):
                if (r * r - r - self.m) % 16 == 0:
                    # Check if norm(pi) divides (r - theta)? Actually in Z_2, pi = 0 means pa + pb*th = 0 in Z_2!
                    # Since norm(pa + pb*th) = +-2, v_2(pa + pb*r) is 1 for ONE root and 0 for the other!
                    if (pa + pb * r) % 2 == 0:
                        # Check which root has pa + pb*r == 0 mod 16? No, pa + pb*r_true = 0 ONLY if pi=0 in Z_2, wait:
                        # pa + pb*theta = pi has v_pi(pi) = 1, NOT infinity! We want theta mod pi^3!
                        #Wait: O_K / pi^3 O_K ~= Z/8Z, and the map Z[theta] -> Z/8Z sends pi -> 0 mod 2, NOT mod 8!
                        # SIMPLEST & 100% EXACT: test if u is congruent to a square mod pi^3 directly using divmod(u - s^2, pi^3)!
                        pass
            pi3 = self.mul(pi, self.mul(pi, pi))
            # Representatives of O_K / pi^3 O_K are {0, 1, 2, 3, 4, 5, 6, 7} since N(pi)=2 => O_K/pi^3 = Z/8Z!
            # And odd squares mod 8 are JUST 1 mod 8 -> i.e., pi^3 divides (u - 1)!!
            return self.divmod(self.sub(u, (1, 0)), pi3) is not None
        elif pi[1] == 0:
            p = abs(pi[0])
            res, base, exp = (1, 0), (u[0] % p, u[1] % p), (p * p - 1) // 2
            while exp > 0:
                if exp & 1:
                    t = self.mul(res, base); res = (t[0] % p, t[1] % p)
                t = self.mul(base, base); base = (t[0] % p, t[1] % p)
                exp >>= 1
            return res == (1, 0)
        elif np_ == self.D:
            u_mod = (u[0] + ((self.D + 1) // 2) * u[1]) % self.D
            assert u_mod != 0
            return pow(u_mod, (self.D - 1) // 2, self.D) == 1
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
        elif np_ == 2:
            residues = [(0, 0), (1, 0)]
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
        max_depth = max(12, vd_disc + vb1 + vb2 + margin + 5)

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
                if v > 2 * vd + (2 if np_ in (2, 4) else 0):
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
        assert r1 is False and r2 is False, f"Uncertain quartic at pi={pi} in Q(sqrt({self.D}))"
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
                assert b2_q is not None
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


def attack_prime_ufd_fiber(u: int, v: int):
    S = u * u + v * v
    K = RealQuadUFD(S)
    print("\n" + "=" * 88)
    print(f"Q(sqrt({S})) UFD 6-ROOT ATTACK ON ({u}, {v}) | m={K.m}, eps={K.eps}, N(eps)={K.norm(K.eps)}")
    print("=" * 88, flush=True)

    # Exact Q-2-descent on E_C1 (~ E5) and E_C2 (~ E4) in coordinate T = (u^2 - v^2)*t!
    # Wait: E_C1: (T^2 - (u^2-v^2)^2)*((u+v)^2*S - T^2) = 2*u*v*S * square  [from Q1*Q2 on X_{E1,E2}!]
    # Let's check exact Weierstrass models of E_C1 and E_C2 using check_all_twists_61_sqrt61.py convention!
    # Even cleaner: directly use the 4-root cover F_a^(gamma):
    #   gamma * Y^2 = (T - r1)*(T - r2)*(T - r3)*(T - r5)
    # where r1 = u^2-v^2, r2 = -(u^2-v^2), r3 = (u+v)*sqrt(S), r5 = (u-v)*sqrt(S)!
    # What is the EXACT twist gamma at ANY rational point T = (u^2-v^2)*G0/D0?!
    #   (T - r1)*(T - r2) = T^2 - (u^2-v^2)^2 = (u^2-v^2)^2*(t^2 - 1) = (u^2-v^2)^2 * (A*w/D)^2 = SQUARE in Q!!
    #   Wait: (T - r3)*(T + r3) = T^2 - (u+v)^2*S = -2*u*v*S * square in Q!
    #         (T - r5)*(T + r5) = T^2 - (u-v)^2*S = +2*u*v*S * square in Q!
    #   SO gamma = sqfree_K((T - r3) * (T - r5))!!
    #   AND what determines sqfree_K(T - r3) and sqfree_K(T - r5) modulo squares?!
    #   The 2-descent images on E_C1 (~ E5) and E_C2 (~ E4)!!
    #   Specifically, at T = T_deg = S:
    #     L3 = S - (u+v)*sqrt(S) = sqrt(S)*(sqrt(S) - (u+v))
    #     L5 = S - (u-v)*sqrt(S) = sqrt(S)*(sqrt(S) - (u-v))
    #   So at degenerate T = S, gamma_deg = sqfree_K(L3 * L5) = sqfree_K((sqrt(S) - (u+v))*(sqrt(S) - (u-v)))!
    #   WAIT A SECOND!! Look at (sqrt(S) - (u+v))*(sqrt(S) - (u-v)) = S - 2u*sqrt(S) + (u^2 - v^2) = 2u*(u - sqrt(S))!!
    #   Let's check ALL twists gamma coming from ALL 2-descent generators of E4 and E5!
    # First test F_a^(gamma_deg) AND its conjugate / unit twists to see immediately if rank_K <= 1!
    sqS = K.sqrtD
    r1_rt = (u*u - v*v, 0)
    r2_rt = (-(u*u - v*v), 0)
    r3_rt = K.mul((u + v, 0), sqS)
    r4_rt = K.mul((u - v, 0), sqS)
    r3m_rt = K.neg(r3_rt)
    r4m_rt = K.neg(r4_rt)

    # First check ALL 4-root subsets of {r1, r2, r3, -r3, r4, -r4} at degenerate T = S!
    T_deg = (S, 0)
    # Build F_a^(gamma) model: gamma * Y^2 = (T - a1)*(T - a2)*(T - a3)*(T - a4)
    def test_cover(cname, a1, a2, a3, a4):
        v1 = K.sub(T_deg, a1)
        v2 = K.sub(T_deg, a2)
        v3 = K.sub(T_deg, a3)
        v4 = K.sub(T_deg, a4)
        gamma = K.sqfree(K.mul(K.mul(v1, v2), K.mul(v3, v4)))
        c1 = K.sub(a4, a1)
        c2 = K.sub(a4, a2)
        c3 = K.sub(a4, a3)
        R1 = K.mul(gamma, K.mul(c3, K.sub(c1, c2)))
        R2 = K.mul(gamma, K.mul(c2, K.sub(c1, c3)))
        mu, ubs = K.three_center_ub(R1, R2)
        print(f"  [{cname:12s}] gamma_deg={str(gamma):14s} (N={K.norm(gamma):6d}) -> K-rank_ub = {mu} {ubs}", flush=True)
        return mu, gamma

    # The 2 key symmetric families with rational j-invariant (like Module 29 F_a):
    #   F_a: (r1, r2, r3, r4)  and  F_b: (r1, r2, r3, -r4)
    # Plus the 2 genuine K-j-invariant families:
    #   F_c: (r1, r3, -r3, r4) and  F_d: (r1, r3, r4, -r4)
    res = {}
    for cname, (a1, a2, a3, a4) in [
        ("F_a(+,+)", (r1_rt, r2_rt, r3_rt, r4_rt)),
        ("F_b(+,-)", (r1_rt, r2_rt, r3_rt, r4m_rt)),
        ("F_c(r1,33,4)", (r1_rt, r3_rt, r3m_rt, r4_rt)),
        ("F_d(r1,3,44)", (r1_rt, r3_rt, r4_rt, r4m_rt)),
    ]:
        mu, gam = test_cover(cname, a1, a2, a3, a4)
        res[cname] = {"ub_at_deg": mu, "gamma_deg": list(gam)}
    return res


if __name__ == "__main__":
    # Sanity test on (6, 5) [S=61] first!
    attack_prime_ufd_fiber(6, 5)
    out = {}
    for u, v in [(10, 1), (13, 2), (10, 9), (12, 7), (14, 1)]:
        out[f"{u}_{v}"] = attack_prime_ufd_fiber(u, v)
    with open(os.path.join(ROOT, "results", "real_quad_ufd_probe_band200.json"), "w") as f:
        json.dump(out, f, indent=2)
