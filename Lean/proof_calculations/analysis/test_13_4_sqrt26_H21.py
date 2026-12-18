#!/usr/bin/env python3
"""
Test Fiber (13, 4) [S = 185, q = 26, E_2 = C_23 has EXACT Q-rank 1!] on:
  1. Exact class-number-2 2-isogeny descent over K = Q(sqrt(26)) [h(26) = 2, eps = 5 + sqrt(26), N(eps) = -1]
     for H_21^(al2): y^2 = al2 * (x - r3) * (x^2 + A^2)  [pinned by RANK-1 C_23 = E_2!!]
     and H_23^(al2): y^2 = al2 * S * (x - r3) * (x^2 + 2*A*(u+v)^2)!
  2. Also test exact class-number-2 2-isogeny descent over K = Q(sqrt(185)) [h(185) = 2, eps = 68 + 5*sqrt(185), N(eps) = -1]
     for X_{E1, E2} and X_{E2, E4}/X_{E2, E5}!
  3. Also test exact 2-isogeny descent over K = Q(sqrt(-13)) [h(-13) = 2] on X_{E0, E4}!
"""
import math, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from deep_audit_41_to_65 import sqfree_int


class QuadH2:
    """Exact arithmetic + ideal-class-group-aware 2-isogeny Selmer descent for any quadratic field
    K = Q(sqrt(D)) with class number h(K) <= 2!
    Works by finding ALL elements in K*/(K*)^2 supported on bad primes (accounting for Cl(K)[2] = Z/2:
    every prime ideal P is either principal (pi), or P*P_ref = (pi) is principal where P_ref^2 = (g_ref)!)
    """
    def __init__(self, D: int):
        self.D = D
        self.mod4 = (D % 4 == 1)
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
        self.theta = (0, 1)
        if D > 0:
            self.fund_unit = self._find_fund_unit()
            self.unit_gens = [(-1, 0), self.fund_unit]
        else:
            self.fund_unit = None
            self.unit_gens = [(-1, 0)]
        # Find a small non-principal ramified prime P_ref with P_ref^2 = (g_ref) [g_ref rational prime | disc]!
        # For D = 26: 2 = P_2^2 is non-principal (x^2 - 26 y^2 = +-2 has no solution mod 13: +-2 is NQR mod 13? Wait:
        #   (2/13) = -1, (-2/13) = -1 -> YES! 2 is NQR mod 13 so P_2 = <2, sqrt(26)> is NON-PRINCIPAL and P_2^2 = (2)!)
        # For D = 185 = 5*37: check x^2 - 185 y^2 = +-20 (5): (5/37) = (37/5) = (2/5) = -1 -> P_5 = <5, sqrt(185)> is NON-PRINCIPAL and P_5^2 = (5)!!
        # For D = -13: x^2 + 13 y^2 = 2 has no solution -> P_2 = <2, 1 + sqrt(-13)> is NON-PRINCIPAL and P_2^2 = (2)!!
        if D == 26:
            self.g_ref = 2
        elif D == 185:
            self.g_ref = 5
        elif D == -13:
            self.g_ref = 2
        else:
            raise ValueError(f"Unsupported D={D}")
        self._p_elem = {}

    def _find_fund_unit(self):
        D = self.D
        a0 = math.isqrt(D)
        m, d, a = 0, 1, a0
        p0, p1 = 1, a0
        q0, q1 = 0, 1
        for _ in range(10000):
            val = p1*p1 - D*q1*q1
            if self.mod4 and abs(val) == 4 and (p1 - q1) % 2 == 0:
                u = ((p1 - q1)//2, q1)
                if abs(self.norm(u)) == 1 and u not in ((1,0), (-1,0)):
                    return u
            if abs(val) == 1:
                return (p1 - q1, 2*q1) if self.mod4 else (p1, q1)
            m = d*a - m
            d = (D - m*m)//d
            a = (a0 + m)//d
            p0, p1 = p1, a*p1 + p0
            q0, q1 = q1, a*q1 + q0
        raise RuntimeError("No unit found")

    def add(self, a, b): return (a[0]+b[0], a[1]+b[1])
    def sub(self, a, b): return (a[0]-b[0], a[1]-b[1])
    def neg(self, a): return (-a[0], -a[1])
    def mul(self, a, b):
        bd = a[1]*b[1]
        return (a[0]*b[0] - self.n_th*bd, a[0]*b[1] + a[1]*b[0] + self.tr_th*bd)
    def conj(self, a): return (a[0] + self.tr_th*a[1], -a[1])
    def norm(self, a): return a[0]*a[0] + self.tr_th*a[0]*a[1] + self.n_th*a[1]*a[1]
    def from_ab_sqrtD(self, a, b):
        return (a - b, 2*b) if self.mod4 else (a, b)
    def real_sign(self, z, idx):
        assert self.D > 0
        A = 2*z[0] + z[1] if self.mod4 else 2*z[0]
        B = z[1] if self.mod4 else 2*z[1]
        if idx == 1: B = -B
        if A == 0 and B == 0: return 0
        if A >= 0 and B >= 0: return 1
        if A <= 0 and B <= 0: return -1
        diff = A*A - self.D*B*B
        if diff == 0: return 0
        return (1 if diff > 0 else -1) if A > 0 else (-1 if diff > 0 else 1)

    def div_exact(self, a, b):
        nb = self.norm(b)
        if nb == 0: return None
        num = self.mul(a, self.conj(b))
        if num[0] % nb == 0 and num[1] % nb == 0:
            return (num[0]//nb, num[1]//nb)
        return None

    def _solve_norm(self, target_N: int):
        """Find element z in O_K with |N(z)| == target_N (returns None if no such element exists)."""
        if target_N in self._p_elem:
            return self._p_elem[target_N]
        D = self.D
        if D < 0:
            # Positive definite: x^2 + |D| y^2 = target_N (or 4*target_N)
            absD = -D
            if not self.mod4:
                for y in range(0, math.isqrt(target_N // absD) + 1):
                    x2 = target_N - absD * y * y
                    if x2 >= 0:
                        x = math.isqrt(x2)
                        if x*x == x2:
                            self._p_elem[target_N] = (x, y)
                            return (x, y)
                self._p_elem[target_N] = None
                return None
            else:
                for y in range(0, math.isqrt(4*target_N // absD) + 1):
                    t2 = 4*target_N - absD * y * y
                    if t2 >= 0:
                        t = math.isqrt(t2)
                        if t*t == t2 and (t - y) % 2 == 0:
                            el = ((t - y)//2, y)
                            self._p_elem[target_N] = el
                            return el
                self._p_elem[target_N] = None
                return None
        # Real quadratic D > 0: check all binary quadratic forms of disc = self.disc with a = target_N via Lagrange cycle!
        # Wait: target_N is either prime p, or p * g_ref! Use exact Cornacchia-Lagrange reduction on every b0^2 = disc mod 4*target_N!
        disc = self.disc
        N = target_N
        # Find ALL roots r of r^2 == disc mod 4*N (up to +-r)
        # Factor 4*N and lift via CRT!
        facs = sp.factorint(4 * N)
        mod_roots = []
        for q, e in facs.items():
            qe = q ** e
            if q == 2:
                rs = [x for x in range(qe) if (x*x - disc) % qe == 0]
            else:
                if disc % q == 0:
                    rs = [x for x in range(qe) if (x*x - disc) % qe == 0]
                else:
                    r0 = sp.sqrt_mod(disc % q, q)
                    if r0 is None:
                        self._p_elem[target_N] = None
                        return None
                    # Hensel lift r0 and q-r0 to mod q^e
                    rs = []
                    for start in set([r0, (q - r0) % q]):
                        cur = start
                        mod = q
                        for _ in range(e - 1):
                            f_val = (cur*cur - disc) // mod
                            inv2 = pow((2*cur) % q, -1, q)
                            step = (-f_val * inv2) % q
                            cur += step * mod
                            mod *= q
                        rs.append(cur % qe)
            if not rs:
                self._p_elem[target_N] = None
                return None
            mod_roots.append((qe, rs))
        # Combine via CRT:
        b_cands = [0]
        cur_mod = 1
        for qe, rs in mod_roots:
            new_b = []
            inv_m = pow(cur_mod, -1, qe)
            for b0 in b_cands:
                for r in rs:
                    k = ((r - b0) * inv_m) % qe
                    new_b.append(b0 + k * cur_mod)
            b_cands = new_b
            cur_mod *= qe

        sqD = math.isqrt(disc)
        seen_b = set()
        for b0 in b_cands:
            b0 = b0 % (2 * N)
            if b0 in seen_b or (2 * N - b0) % (2 * N) in seen_b:
                continue
            seen_b.add(b0)
            a, b, c = N, b0, (b0*b0 - disc) // (4 * N)
            m00, m01, m10, m11 = 1, 0, 0, 1
            visited = set()
            for _ in range(20000):
                if abs(a) == 1:
                    X, Y = m11, -m10
                    if a == -1: a, b, c = -a, -b, -c
                    if self.mod4:
                        k_v = (b - 1) // 2
                        for cand in [(X + k_v*Y, Y), (X + (k_v+1)*Y, -Y)]:
                            if abs(self.norm(cand)) == N:
                                self._p_elem[target_N] = cand
                                return cand
                    else:
                        k_v = b // 2
                        for cand in [(X + k_v*Y, Y), (X + k_v*Y, -Y)]:
                            if abs(self.norm(cand)) == N:
                                self._p_elem[target_N] = cand
                                return cand
                # Cycle detection once reduced
                if abs(a) <= sqD and abs(c) <= sqD:
                    st = (a, b, c)
                    if st in visited:
                        break
                    visited.add(st)
                if c > 0:
                    k = (sqD + b) // (2 * c)
                else:
                    k = -((sqD - b) // (2 * (-c)))
                    if -b + 2*k*c <= sqD - 2*(-c):
                        k -= 1
                nb = -b + 2*k*c
                nc = a - b*k + c*k*k
                a, b, c = c, nb, nc
                m00, m01, m10, m11 = m01, -m00 + k*m01, m11, -m10 + k*m11
        self._p_elem[target_N] = None
        return None

    def ideals_above(self, p: int):
        """Return list of prime ideals above p as dicts:
           {'p': p, 'q_norm': qn, 'is_inert': bool, 'principal': bool, 'elem': pi_or_pi_times_Pref, 't_mod': root_of_theta_mod_p}
        where for non-principal prime P, P * P_ref = (elem) has norm p * g_ref!
        And local valuation v_P(z) is computed directly via exact modular criterion (NO UFD needed!!)!
        """
        if p == 2:
            if self.mod4:
                rem = self.D % 8
                if rem == 5:
                    return [{"p": 2, "qn": 4, "inert": True, "principal": True, "gen": (2, 0), "e": 1}]
                else:
                    # 2 splits in mod4 (D=1 mod 8): e.g. D=185!
                    # theta^2 - theta - 46 = 0 mod 2 => theta = 0 or 1 mod 2!
                    res = []
                    for t0 in (0, 1):
                        # Check if principal (norm 2) or non-principal (norm 2 * g_ref)
                        el = self._solve_norm(2)
                        if el is not None:
                            # Match conjugate by t0: (el[0] + el[1]*t0) % 2 == 0!
                            if (el[0] + el[1]*t0) % 2 != 0: el = self.conj(el)
                            res.append({"p": 2, "qn": 2, "inert": False, "principal": True, "gen": el, "t0": t0, "e": 1})
                        else:
                            el = self._solve_norm(2 * self.g_ref)
                            assert el is not None, f"Failed norm {2*self.g_ref} for D={self.D}"
                            if (el[0] + el[1]*t0) % 2 != 0: el = self.conj(el)
                            res.append({"p": 2, "qn": 2, "inert": False, "principal": False, "gen": el, "t0": t0, "e": 1})
                    return res
            else:
                # 2 ramifies (D=2,3 mod 4): P_2 = <2, theta> (if D even) or <2, theta+1> (if D odd)!
                t0 = 0 if (self.D % 2 == 0) else 1
                el = self._solve_norm(2)
                if el is not None:
                    return [{"p": 2, "qn": 2, "inert": False, "principal": True, "gen": el, "t0": t0, "e": 2}]
                else:
                    assert self.g_ref == 2
                    return [{"p": 2, "qn": 2, "inert": False, "principal": False, "gen": (2, 0), "t0": t0, "e": 2}]
        # Odd prime p:
        leg = pow(self.disc % p, (p - 1) // 2, p)
        if leg == p - 1:
            return [{"p": p, "qn": p * p, "inert": True, "principal": True, "gen": (p, 0), "e": 1}]
        elif leg == 0:
            # Ramified: p | D
            t0 = (pow(2, -1, p)) if self.mod4 else 0
            el = self._solve_norm(p)
            if el is not None:
                return [{"p": p, "qn": p, "inert": False, "principal": True, "gen": el, "t0": t0, "e": 2}]
            else:
                el2 = (p, 0) if p == self.g_ref else self._solve_norm(p * self.g_ref)
                assert el2 is not None, f"Failed norm {p*self.g_ref} for ramified p={p}, D={self.D}"
                return [{"p": p, "qn": p, "inert": False, "principal": False, "gen": el2, "t0": t0, "e": 2}]
        else:
            # Splits: two distinct roots t1, t2 of theta^2 - tr_th*theta + n_th == 0 mod p!
            r = sp.sqrt_mod(self.disc % p, p)
            if self.mod4:
                inv2 = (p + 1) // 2
                roots = [((1 + r) * inv2) % p, ((1 - r) * inv2) % p]
            else:
                r = sp.sqrt_mod(self.D % p, p)
                roots = [r % p, (p - r) % p]
            el = self._solve_norm(p)
            if el is not None:
                cands = [el, self.conj(el)]
                res = []
                for t0 in roots:
                    # Pick cand with cand[0] + cand[1]*t0 == 0 mod p!
                    hit = [c for c in cands if (c[0] + c[1]*t0) % p == 0][0]
                    res.append({"p": p, "qn": p, "inert": False, "principal": True, "gen": hit, "t0": t0, "e": 1})
                return res
            else:
                el2 = self._solve_norm(p * self.g_ref)
                assert el2 is not None, f"Failed norm {p*self.g_ref} for split p={p}, D={self.D}"
                cands = [el2, self.conj(el2)]
                res = []
                for t0 in roots:
                    hit = [c for c in cands if (c[0] + c[1]*t0) % p == 0][0]
                    res.append({"p": p, "qn": p, "inert": False, "principal": False, "gen": hit, "t0": t0, "e": 1})
                return res

    def val_ideal(self, z, P):
        """Exact prime ideal valuation v_P(z) for ANY z in O_K (even non-principal P!!)."""
        if z == (0, 0):
            return 10**9
        p = P["p"]
        if P["inert"]:
            c = 0; x, y = z
            while x % p == 0 and y % p == 0:
                x //= p; y //= p; c += 1
            return c
        # For split or ramified P: use norm valuation!
        # Wait: if ramified (e=2): v_P(z) = v_p(N(z))!!
        n = abs(self.norm(z))
        vn = 0
        tmp = n
        while tmp % p == 0:
            tmp //= p; vn += 1
        if P["e"] == 2 or vn == 0:
            return vn
        # Split (e=1): z in P^k iff N(z) divisible by p^k AND z not in P_bar (after removing common powers of p)!
        # Factor out p^m where m = min(v_p(z[0]), v_p(z[1]))!
        m = 0; x, y = z
        while x % p == 0 and y % p == 0:
            x //= p; y //= p; m += 1
        # Now (x, y) is NOT divisible by p, so it can only belong to ONE of P or P_bar!
        if (x + y * P["t0"]) % p == 0:
            # All remaining p-valuation of N(x, y) belongs to P!
            rem_n = abs(self.norm((x, y)))
            c = 0
            while rem_n % p == 0:
                rem_n //= p; c += 1
            return m + c
        return m

    def uniformizer_mod(self, P):
        """Return an element pi_loc in O_K with v_P(pi_loc) == 1 (for local Hensel / square checks)."""
        p = P["p"]
        if P["inert"]:
            return (p, 0)
        if P["principal"]:
            return P["gen"]
        # Non-principal P: P = <p, theta - t0> -> check v_P(theta - t0)!
        cand = (-P["t0"], 1)
        if self.val_ideal(cand, P) == 1:
            return cand
        cand2 = (p - P["t0"], 1)
        if self.val_ideal(cand2, P) == 1:
            return cand2
        cand3 = (p, 0)
        if self.val_ideal(cand3, P) == 1:
            return cand3
        raise RuntimeError(f"No uniformizer for P={P}")

    def odd_local_sq(self, z, P):
        """Check if z in O_K is a square in K_P for odd prime ideal P."""
        if z == (0, 0): return True
        v = self.val_ideal(z, P)
        if v & 1: return False
        p = P["p"]
        # Divide z by pi_loc^v in K_P: if we multiply by (conj(pi_loc)/norm(pi_loc))^v?
        # Even easier: multiply z by pi_loc_inv_unit! Actually, let pi = uniformizer_mod(P):
        # z * pi^{-v} = (z * conj(pi)^v) / N(pi)^v!
        # Wait: if N(pi) is divisible by p^1 (only!), then wait: p = pi * conj(pi) / k, so v_P(conj(pi)) = 0 (split) or 1 (ramified)!
        # For split P: v_P(pi) = 1, v_P(conj(pi)) = 0 => multiply z by pi^0 and divide by p^v? NO:
        #   if z = p^m * z0 with p \nmid z0 and v_P(z0) = k (v = m+k even):
        #   z / pi^v = z * (p / pi)^v / p^v — wait: just compute z_u = z * (pi_alt)^v where v_P(pi_alt) = -1,
        #   i.e., choose pi_loc with v_P(pi_loc) = 1, let r = v_P(z) even!
        #   Then z / pi_loc^r = z * (pi_loc_bar)^r / N(pi_loc)^r? Wait if ramified, v_P(pi_loc_bar) = 1!
        #   UNIVERSAL EXACT WAY: compute exact rational fraction num/den in K with v_P(num)=v_P(den)=0!
        #   Since K = Q(theta), pi_loc^{-1} = conj(pi_loc) / N(pi_loc) in Q(theta), so:
        #     u_frac = z * pi_loc^{-v} = (A + B*theta) / C  with gcd(A,B,C) reduced!
        #   Then reduce (A + B*theta) * C^{-1} mod P (works for split, ramified, AND inert identically!!)!
        pi = self.uniformizer_mod(P)
        # Compute z_num / z_den = z / pi^v as exact integer triple (a, b, den)
        num = z
        den = 1
        npi = self.norm(pi)
        cpi = self.conj(pi)
        for _ in range(v):
            num = self.mul(num, cpi)
            den *= npi
            g = math.gcd(abs(num[0]), math.gcd(abs(num[1]), abs(den)))
            if g > 1:
                num = (num[0]//g, num[1]//g); den //= g
        # Verify v_P(num) == v_P(den):
        assert self.val_ideal(num, P) == self.val_ideal((den, 0), P)
        # Remove any common p-power in case ramified (where v_P(den) = 2*v_p(den)):
        if P["e"] == 2:
            # Remove p from (num, den) using pi_loc? Wait: if v_P(num) = v_P(den) = 2*k, then p^k divides BOTH num and den!!
            while den % p == 0 and num[0] % p == 0 and num[1] % p == 0:
                den //= p; num = (num[0]//p, num[1]//p)
        else:
            while den % p == 0 and num[0] % p == 0 and num[1] % p == 0:
                den //= p; num = (num[0]//p, num[1]//p)
        assert den % p != 0, f"den still div by p={p}: num={num}, den={den}, P={P}"
        inv_d = pow(den % p, -1, p)
        if not P["inert"]:
            r = ((num[0] + num[1] * P["t0"]) * inv_d) % p
            assert r != 0, f"r==0 mod P={P} for z={z}"
            return pow(r, (p - 1) // 2, p) == 1
        else:
            r = ((num[0] * inv_d) % p, (num[1] * inv_d) % p)
            e = (p*p - 1) // 2
            res = (1, 0); base = r
            while e > 0:
                if e & 1:
                    m = self.mul(res, base); res = (m[0]%p, m[1]%p)
                m = self.mul(base, base); base = (m[0]%p, m[1]%p)
                e >>= 1
            return res == (1, 0)

    def local_solvable_odd_H2(self, b1, a, b2, P):
        """Exact local solvability of w^2 = b1*u^4 + a*u^2*v^2 + b2*v^4 at odd prime ideal P in K (class number <= 2)."""
        if self.odd_local_sq(b1, P) or self.odd_local_sq(b2, P):
            return True
        disc_q = self.sub(self.mul(a, a), self.mul((4, 0), self.mul(b1, b2)))
        vb1, vb2 = self.val_ideal(b1, P), self.val_ideal(b2, P)
        vd = self.val_ideal(disc_q, P) if disc_q != (0, 0) else 0
        if vb1 == 0 and vb2 == 0 and vd == 0:
            return True
        p = P["p"]
        pi = self.uniformizer_mod(P)
        reps = [(x, y) for x in range(p) for y in range(p)] if P["inert"] else [(x, 0) for x in range(p)]
        max_depth = max(12, vd + vb1 + vb2 + 6)
        pi_pows = [(1, 0)]
        for _ in range(max_depth + 2):
            pi_pows.append(self.mul(pi_pows[-1], pi))

        def search_branch(c0, c1, c2):
            stack = [(r, 1) for r in reps]
            while stack:
                t0, k = stack.pop()
                t2 = self.mul(t0, t0); t4 = self.mul(t2, t2)
                val = self.add(self.add(self.mul(c0, t4), self.mul(c1, t2)), c2)
                if val == (0, 0) or self.odd_local_sq(val, P):
                    return True
                v = self.val_ideal(val, P)
                if k >= v + 1:
                    continue
                t3 = self.mul(t2, t0)
                deriv = self.add(self.mul((4, 0), self.mul(c0, t3)), self.mul((2, 0), self.mul(c1, t0)))
                vd_v = 1000 if deriv == (0, 0) else self.val_ideal(deriv, P)
                if v > 2 * vd_v:
                    return True
                eff_k = min(2 * k, k + vd_v)
                if eff_k >= v + 1:
                    continue
                if k >= max_depth:
                    raise RuntimeError(f"H2 odd local solver hit max_depth at P={P}")
                pk = pi_pows[k]
                for r in reps:
                    stack.append((self.add(t0, self.mul(r, pk)), k + 1))
            return False

        if search_branch(b1, a, b2):
            return True
        pi2 = pi_pows[2]; pi4 = pi_pows[4]
        return search_branch(self.mul(b2, pi4), self.mul(a, pi2), b1)

    def local_solvable_2_H2(self, b1, a, b2):
        """Exact local solvability at real places and ALL primes above 2."""
        if self.D > 0:
            disc_q = self.sub(self.mul(a, a), self.mul((4, 0), self.mul(b1, b2)))
            for idx in (0, 1):
                if self.real_sign(b1, idx) > 0 or self.real_sign(b2, idx) > 0:
                    continue
                if not (self.real_sign(a, idx) > 0 and self.real_sign(disc_q, idx) >= 0):
                    return False
        for P in self.ideals_above(2):
            e2 = P["e"]
            sq_prec = 2 * e2 + 1
            pi = self.uniformizer_mod(P)
            reps = [(0, 0), (1, 0), (0, 1), (1, 1)] if P["inert"] else [(0, 0), (1, 0)]
            # Build exact O_K / P^{sq_prec} canonical reduction via pi_pow or norm!
            # Note for D = 26, -13: e2 = 2, P_2 = <2, theta> (or <2, theta+1>), P_2^5 = 4 * P_2!
            #   So O_K / P_2^5 has size 2^5 = 32, and every residue is (r0 + r1*theta) mod (8, 4)!
            #   Better: compute exact ideal basis of P^{sq_prec} = Z*u1 + Z*u2 (2x2 HNF)!!
            #   Start with P = <2, pi> -> multiply ideals sq_prec times!
            def ideal_mul_2(B1, B2):
                # Multiply two Z-bases of ideals in O_K and reduce to 2x2 HNF!
                vecs = [self.mul(x, y) for x in B1 for y in B2]
                # Reduce vecs to 2x2 HNF: (H00, 0), (H01, H11)
                g_y = 0
                for vx, vy in vecs: g_y = math.gcd(g_y, abs(vy))
                # Find linear comb with y = g_y, and gcd of x-coords of combinations with y = 0!
                # Simple exact Hermite reduction on list of 2-vectors:
                rows = [list(v) for v in vecs]
                # Eliminate col 1 to single row with row[1] = g_y:
                while sum(1 for r in rows if r[1] != 0) > 1:
                    nz = [i for i, r in enumerate(rows) if r[1] != 0]
                    piv = min(nz, key=lambda i: abs(rows[i][1]))
                    if rows[piv][1] < 0: rows[piv] = [-rows[piv][0], -rows[piv][1]]
                    pv = rows[piv][1]
                    for i in nz:
                        if i != piv:
                            q_d = rows[i][1] // pv
                            rows[i] = [rows[i][0] - q_d*rows[piv][0], rows[i][1] - q_d*rows[piv][1]]
                nz1 = [r for r in rows if r[1] != 0][0]
                if nz1[1] < 0: nz1 = [-nz1[0], -nz1[1]]
                H11 = nz1[1]
                H00 = 0
                for r in rows:
                    if r[1] == 0: H00 = math.gcd(H00, abs(r[0]))
                H01 = nz1[0] % H00
                return [(H00, 0), (H01, H11)]

            P_basis = [(2, 0), (0, 2)] if P["inert"] else [(2, 0), (-P["t0"], 1)]
            I_cur = [(1, 0), (0, 1)]
            for _ in range(sq_prec):
                I_cur = ideal_mul_2(I_cur, P_basis)
            H00, H01, H11 = I_cur[0][0], I_cur[1][0], I_cur[1][1]
            assert H00 * H11 == P["qn"] ** sq_prec

            def canon(z):
                q1, r1 = divmod(z[1], H11)
                return ((z[0] - q1 * H01) % H00, r1)

            usq = set()
            for r1 in range(H11):
                for r0 in range(H00):
                    if self.val_ideal((r0, r1), P) == 0:
                        usq.add(canon(self.mul((r0, r1), (r0, r1))))

            def is_sq2(val):
                if val == (0, 0): return True
                vv = self.val_ideal(val, P)
                if vv & 1: return False
                # Compute unit part val / pi^vv mod I_cur!
                # Exact fraction num/den:
                num = val; den = 1; npi = self.norm(pi); cpi = self.conj(pi)
                for _ in range(vv):
                    num = self.mul(num, cpi); den *= npi
                    g = math.gcd(abs(num[0]), math.gcd(abs(num[1]), abs(den)))
                    if g > 1: num = (num[0]//g, num[1]//g); den //= g
                while den % 2 == 0 and num[0] % 2 == 0 and num[1] % 2 == 0:
                    den //= 2; num = (num[0]//2, num[1]//2)
                assert den % 2 == 1, f"Even den={den} for val={val}, P={P}"
                inv_d = pow(den % H00, -1, H00)
                return canon((num[0] * inv_d, num[1] * inv_d)) in usq

            if is_sq2(b1) or is_sq2(b2):
                continue
            disc_q = self.sub(self.mul(a, a), self.mul((4, 0), self.mul(b1, b2)))
            vb1, vb2 = self.val_ideal(b1, P), self.val_ideal(b2, P)
            vd = self.val_ideal(disc_q, P) if disc_q != (0, 0) else 0
            max_depth = max(14, vd + vb1 + vb2 + sq_prec + 6)
            pi_pows = [(1, 0)]
            for _ in range(max_depth + 2): pi_pows.append(self.mul(pi_pows[-1], pi))

            def search_branch(c0, c1, c2):
                stack = [(r, 1) for r in reps]
                while stack:
                    t0, k = stack.pop()
                    t2 = self.mul(t0, t0); t4 = self.mul(t2, t2)
                    val = self.add(self.add(self.mul(c0, t4), self.mul(c1, t2)), c2)
                    if val == (0, 0) or is_sq2(val): return True
                    v = self.val_ideal(val, P)
                    if k >= v + sq_prec: continue
                    t3 = self.mul(t2, t0)
                    deriv = self.add(self.mul((4, 0), self.mul(c0, t3)), self.mul((2, 0), self.mul(c1, t0)))
                    vd_v = 1000 if deriv == (0, 0) else self.val_ideal(deriv, P)
                    if v > 2 * vd_v: return True
                    eff_k = min(2 * k, k + vd_v)
                    if eff_k >= v + sq_prec: continue
                    if k >= max_depth: raise RuntimeError(f"Prime-2 H2 solver hit max_depth at P={P}")
                    pk = pi_pows[k]
                    for r in reps:
                        stack.append((self.add(t0, self.mul(r, pk)), k + 1))
                return False

            pi2, pi4 = pi_pows[2], pi_pows[4]
            if not (search_branch(b1, a, b2) or search_branch(self.mul(b2, pi4), self.mul(a, pi2), b1)):
                return False
        return True

    def two_isogeny_rank_ub_H2(self, a, b, label=""):
        """Exact 2-isogeny descent rank upper bound for Y^2 = X*(X^2 + a*X + b) over class-number-2 K!
        Constructs exact F_2-basis of K(S, 2) = { d in K*/K*^2 : v_P(d) == 0 mod 2 for all P not dividing b }!
        """
        a_hat = self.mul((-2, 0), a)
        b_hat = self.sub(self.mul(a, a), self.mul((4, 0), b))

        def selmer_size(aa, bb):
            # Find all prime ideals P dividing bb!
            nb = abs(self.norm(bb))
            bad_P = []
            for p in sorted(sp.factorint(nb).keys()):
                for P in self.ideals_above(p):
                    if self.val_ideal(bb, P) > 0:
                        bad_P.append(P)
            # Construct exact F_2 basis of K(S, 2):
            #   - unit_gens
            #   - for each principal P in bad_P: generator P['gen']
            #   - for non-principal P_1, ..., P_r in bad_P:
            #       * (g_ref, 0) ALWAYS lies in K(S, 2) if P_ref in bad_P OR EVEN IF NOT (wait: P_ref^2 = (g_ref) has EVEN valuation at P_ref -> g_ref is ALWAYS unramified in K(S, 2)!!)!
            #         CHECK THAT! v_{P_ref}(g_ref) = 2 (EVEN!!), v_Q(g_ref) = 0 for all Q != P_ref!
            #         SO (g_ref, 0) IS IN K(empty, 2) = Cl(K)[2] FOR **EVERY** S!!
            #       * if r >= 2, pairwise products P_1 * P_j are principal: (P_1*P_ref)*(P_j*P_ref) / g_ref = gen_1 * gen_j / g_ref!
            gens = list(self.unit_gens) + [(self.g_ref, 0)]
            non_princ = []
            for P in bad_P:
                if P["principal"]:
                    gens.append(P["gen"])
                else:
                    non_princ.append(P)
            if len(non_princ) >= 2:
                g0 = non_princ[0]["gen"]
                for Pj in non_princ[1:]:
                    prod = self.mul(g0, Pj["gen"])
                    el = self.div_exact(prod, (self.g_ref, 0))
                    assert el is not None
                    gens.append(el)

            # Deduplicate gens modulo squares? (No: check exact F_2 independence! Wait: what if g_ref is a square or unit?
            # For D=26: g_ref=2, is 2 a square or +-eps*sq? N(2)=4, N(eps)=-1, check norm!
            # Better: remove any redundant generator if gens has F_2 dependency — verify exact dim = len(unit_gens) + 1 + len(princ) + max(0, len(non_princ)-1)!)
            # Wait: check if (g_ref, 0) could equal a square in K*!
            # For D=26: g_ref=2; sqrt(2) not in Q(sqrt(26)) -> 2 is NOT a square! Is -2 or +-2*eps a square?
            #   N(2)=4, N(eps)=-1 => 2*eps has norm -4 (not square!), -2 has norm 4, sqrt(-2) not in Q(sqrt(26))!
            #   So (2, 0) is ALWAYS independent of <-1, eps>!
            # For D=185: g_ref=5; sqrt(5) not in Q(sqrt(185)) (since 185/5 = 37 not sq!), N(5*eps)=-25 -> independent!
            # For D=-13: g_ref=2; sqrt(+-2) not in Q(sqrt(-13)) -> independent!
            # WAIT: What if P_ref itself is in non_princ? Then its 'gen' was (g_ref, 0) which ALREADY represents P_ref^2 = (g_ref)!
            # Let's handle P_ref in non_princ cleanly:
            #   For non-principal P != P_ref: P['gen'] generates P * P_ref!
            #   If P_ref IS in non_princ, then P_ref * P_ref = (g_ref) is already in gens, and for EVERY other non-principal P in non_princ,
            #   P * P_ref = (P['gen']) IS ALREADY PRINCIPAL and supported ONLY on {P, P_ref} subset S!!
            #   WAIT A SECOND!! THAT'S EVEN CLEANER!!
            #   If P_ref in non_princ: gens += [P['gen'] for P in non_princ if P != P_ref]!
            #   If P_ref NOT in non_princ: we cannot have odd v_{P_ref}, so we pair P_0 with P_j (j >= 1) via gen_0 * gen_j / g_ref!
            gens = list(self.unit_gens) + [(self.g_ref, 0)]
            non_princ_other = []
            has_pref = False
            for P in bad_P:
                if P["principal"]:
                    gens.append(P["gen"])
                else:
                    if P["p"] == self.g_ref and P["e"] == 2:
                        has_pref = True
                    else:
                        non_princ_other.append(P)
            if has_pref:
                for P in non_princ_other:
                    gens.append(P["gen"])
            elif len(non_princ_other) >= 2:
                g0 = non_princ_other[0]["gen"]
                for P in non_princ_other[1:]:
                    el = self.div_exact(self.mul(g0, P["gen"]), (self.g_ref, 0))
                    assert el is not None
                    gens.append(el)

            # Bad odd primes to check locally:
            disc_q = self.sub(self.mul(aa, aa), self.mul((4, 0), bb))
            bad_norm = abs(self.norm(bb)) * abs(self.norm(disc_q))
            odd_P = []
            for p in sorted(sp.factorint(bad_norm).keys()):
                if p == 2: continue
                for P in self.ideals_above(p):
                    if self.val_ideal(bb, P) > 0 or self.val_ideal(disc_q, P) > 0:
                        odd_P.append(P)

            # Use exact scaled test: w^2 = d*u^4 + a*u^2*v^2 + (b/d)*v^4
            # Multiply v -> d*v' => b1_t = d, a_t = a*d^2? No, divide out rational squares first, or keep (d, a*d, b*d)??
            # Wait: w^2 = d*u^4 + a*u^2*v^2 + (bb/d)*v^4!
            # Set v = d * v' => w^2 = d*u^4 + (a*d^2)*u^2*v'^2 + (bb*d^3)*v'^4!!
            # Wait: to avoid HUGE numbers, remove largest square divisor s^2 of d in O_K? Even simpler:
            # Let d = num_d (integral in O_K)! If bb % d == 0 in O_K, b2 = bb/d directly;
            # otherwise let g = gcd_ideal -> simply multiply v by N(d) / gcd?
            # Actually: (bb / d) = (bb * conj(d)) / N(d)! Let c = N(d) / gcd(bb*conj(d), N(d))!
            # Wait: if we substitute v -> c * v', then b2_t = (bb * conj(d) / N(d)) * c^4 = integer in O_K!
            # EVEN SMALLER: substitute v -> c * v' where c is the SMALLEST integer such that c^2 * (bb / d) in O_K (Wait: c^2 * bb * conj(d) / N(d) in O_K -> c = N(d) / ... actually v -> c*v' scales b2 by c^4, a by c^2, so we only need c^2 | N(d) or c = sqrt-part of den)!
            # Check: if bb / d = (x + y*theta) / den (reduced), take c = den (so c^2*a and c^4*(bb/d) = den^3*(x+y*theta) are integral, OR take c = smallest int with den | c^2 -> then c^2*bb/d? No, v -> c*v' multiplies bb/d by c^4, so we only need den | c^4!!)!
            # YES!! For any den = prod p^e, choose c = prod p^{ceil(e/4)}! Usually c = 1, 2, or 5!!
            n_g = len(gens)
            solvable = 0
            for mask in range(1 << n_g):
                d = (1, 0)
                for bit in range(n_g):
                    if (mask >> bit) & 1:
                        d = self.mul(d, gens[bit])
                # Compute bb / d as reduced fraction (nx, ny) / den:
                nd = self.norm(d)
                num_b2 = self.mul(bb, self.conj(d))
                if nd < 0:
                    nd = -nd; num_b2 = self.neg(num_b2)
                g_c = math.gcd(abs(num_b2[0]), math.gcd(abs(num_b2[1]), nd))
                num_b2 = (num_b2[0]//g_c, num_b2[1]//g_c)
                den = nd // g_c
                # Smallest c with den | c^4 (and if den | c^2 even better, wait: a scales by c^2, b2 by c^4!):
                c = 1
                if den > 1:
                    for pr, ex in sp.factorint(den).items():
                        c *= pr ** ((ex + 3) // 4)
                c2 = c * c; c4 = c2 * c2
                a_t = (aa[0] * c2, aa[1] * c2)
                b2_t = ((num_b2[0] * c4) // den, (num_b2[1] * c4) // den)
                if not self.local_solvable_2_H2(d, a_t, b2_t):
                    continue
                ok = True
                for P in odd_P:
                    if not self.local_solvable_odd_H2(d, a_t, b2_t, P):
                        ok = False
                        break
                if ok:
                    solvable += 1
            assert solvable > 0 and (solvable & (solvable - 1)) == 0, f"H2 Selmer {solvable} not power of 2 for {label}!"
            return solvable

        s1 = selmer_size(a, b)
        s2 = selmer_size(a_hat, b_hat)
        ub = int(round(math.log2(s1) + math.log2(s2))) - 2
        return ub, s1, s2


def main():
    t0 = time.time()
    u, v = 13, 4
    S = 185
    A = 4 * u * v  # 208
    # 1. H_21 and H_23 over K = Q(sqrt(26)) [h(26) = 2] — PINNED BY EXACT RANK-1 C_23 = E_2!!
    print("=" * 84)
    print("1. FIBER (13, 4) [S=185, q=26]: H_21 & H_23 OVER K = Q(sqrt(26)) [h=2] (PINNED BY RANK-1 E_2!)")
    print("=" * 84, flush=True)
    K26 = QuadH2(26)
    print(f"  K = Q(sqrt(26)): eps = {K26.fund_unit}, N(eps) = {K26.norm(K26.fund_unit)}")
    # 2*u*v = 104 = 2^2 * 26 => m = 2, r3 = 2*(u-v)*m*sqrt(26) = 36*sqrt(26)!
    r3 = (0, 36)
    x_deg = (2 * (u*u - v*v), 0)  # 306
    # Wait: x_deg - r3 = 306 - 36*sqrt(26) = 18*(17 - 2*sqrt(26))!
    # Check norm: N(17 - 2*sqrt(26)) = 289 - 104 = 185 = S!!
    # Remove rational square 9 from 18 -> al2(+) = 2*(17 - 2*sqrt(26)) = (34, -4)!
    # Check: (17 - 2*sqrt(26)) * 2 = 34 - 4*sqrt(26), norm = 4*185 = 185 * 2^2!
    # Even smaller: check if 2*(17 - 2*sqrt(26)) / (eps?) shrinks!
    for tag, al in [("al2(+)", (34, -4)), ("al2(-)", (-34, -4))]:
        # H_21: y^2 = al * (x - r3) * (x^2 + A^2) -> a = 2*al*r3, b = al^2 * 2*A*S
        a21 = K26.mul((2, 0), K26.mul(al, r3))
        b21 = K26.mul(K26.mul(al, al), (2 * A * S, 0))
        ub21, s1, s2 = K26.two_isogeny_rank_ub_H2(a21, b21, f"13_4_H21_{tag}")
        f1 = "  *** K26-CHABAUTY READY (<=1)!! ***" if ub21 <= 1 else ""
        print(f"  H_21 {tag} al={al}: K_ub = {ub21} ({s1}, {s2}){f1}", flush=True)

        # H_23: y^2 = al * S * (x - r3) * (x^2 + 2*A*(u+v)^2) -> a = 2*S*al*r3, b = al^2 * 4*A*S^3
        a23 = K26.mul((2 * S, 0), K26.mul(al, r3))
        b23 = K26.mul(K26.mul(al, al), (4 * A * S**3, 0))
        ub23, s1b, s2b = K26.two_isogeny_rank_ub_H2(a23, b23, f"13_4_H23_{tag}")
        f2 = "  *** K26-CHABAUTY READY (<=1)!! ***" if ub23 <= 1 else ""
        print(f"  H_23 {tag} al={al}: K_ub = {ub23} ({s1b}, {s2b}){f2}", flush=True)

    # 2. X_{E0, E4} over K = Q(sqrt(-13)) [h(-13) = 2]!!
    # Recall X_{E0, E4}: S*(x^2 + 4A)*(x^2 + 2A)*(S*x^2 + 2A(u-v)^2), x = w - A/w!
    # Check Q1 = x^2 + 4A = (w + A/w)^2 ~ 1*sq, roots +-8*sqrt(-13)!
    # x_deg at w = 2*u = 26: 26 - 208/26 = 26 - 8 = 18 = 2*(u-v)!
    # Check pairwise quartics of X_{E0, E4}: Q1*Q2 = E_1, Q2*Q3 = E_5, Q1*Q3 = E_2 (EXACT RANK 1!!)!
    print("\n" + "=" * 84)
    print("2. FIBER (13, 4) [S=185]: X_{E0, E4} OVER K = Q(sqrt(-13)) [h=2] (PINNED BY RANK-1 E_2!)")
    print("=" * 84, flush=True)
    Km13 = QuadH2(-13)
    r04 = (0, 8)  # 8*sqrt(-13)
    for tag, xd in [("+x_deg", (18, 0)), ("-x_deg", (-18, 0))]:
        # x_deg - r04 = 18 - 8*sqrt(-13) = 2*(9 - 4*sqrt(-13))! Check norm: 81 + 16*13 = 289 = 17^2 (SQUARE!!)!
        al = K26_al = (xd[0], -8)  # keep exact
        # Divide by 1 (actually 2*(9 - 4*sqrt(-13)), norm = 4*17^2 -> wait: Q1 = 1*sq!)
        # C04a: y^2 = al * S * (x - r04) * (x^2 + 2*A)  [Q1 & Q2]
        ald = Km13.mul(al, (S, 0))
        a_c = Km13.mul((2, 0), Km13.mul(ald, r04))
        b_c = Km13.mul(Km13.mul(ald, ald), Km13.add(Km13.mul(r04, r04), (2 * A, 0)))
        ub_a, s1a, s2a = Km13.two_isogeny_rank_ub_H2(a_c, b_c, f"13_4_X04a_{tag}")
        fa = "  *** K(-13)-CHABAUTY READY (<=1)!! ***" if ub_a <= 1 else ""
        print(f"  X04a(Q1Q2) {tag} al={al}: K_ub = {ub_a} ({s1a}, {s2a}){fa}", flush=True)

        # C04b: y^2 = al * S * (S*x - S*r04) * ((S*x)^2 + 2*A*S*(u-v)^2)  [Q1 & Q3]
        Sr = Km13.mul((S, 0), r04)
        a_cb = Km13.mul((2, 0), Km13.mul(ald, Sr))
        b_cb = Km13.mul(Km13.mul(ald, ald), Km13.add(Km13.mul(Sr, Sr), (2 * A * S * (u - v)**2, 0)))
        ub_b, s1b, s2b = Km13.two_isogeny_rank_ub_H2(a_cb, b_cb, f"13_4_X04b_{tag}")
        fb = "  *** K(-13)-CHABAUTY READY (<=1)!! ***" if ub_b <= 1 else ""
        print(f"  X04b(Q1Q3) {tag} al={al}: K_ub = {ub_b} ({s1b}, {s2b}){fb}", flush=True)

    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
