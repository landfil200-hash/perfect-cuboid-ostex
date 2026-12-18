#!/usr/bin/env python3
"""
Exact 2-isogeny descent over REAL quadratic UFD fields (class number 1):
  1. K = Q(sqrt(5))  [O_K = Z[(1+sqrt(5))/2], unit fund = phi]  -> fiber (5, 2) [d = 29] (t^2 - 80 splits!)
  2. K = Q(sqrt(3))  [O_K = Z[sqrt(3)],       unit fund = 2+sqrt(3)] -> fiber (6, 1) [d = 37] (t^2 - 48 splits!)
  3. K = Q(sqrt(6))  [O_K = Z[sqrt(6)],       unit fund = 5+2*sqrt(6)] -> fiber (6, 1) [d = 37] (t^2 - 96 splits!)

Every one of these three real quadratic rings is a Euclidean UFD with h_K = 1,
unit group modulo squares of size 4 ({±1, ±eps}), and TWO real embeddings sigma_+, sigma_-!
"""
import math
import sympy as sp
import sys
sys.path.insert(0, "analysis")
from genus5_decomposition import two_isogeny_descent


class RealQuadUFD:
    """
    Arithmetic & exact 2-isogeny descent in O_K = Z[theta] where:
      - D = 5: theta = (1 + sqrt(5))/2, theta^2 = theta + 1, disc = 5, eps = (0, 1) [phi]
      - D = 3: theta = sqrt(3),         theta^2 = 3,         disc = 12, eps = (2, 1) [2 + sqrt(3)]
      - D = 6: theta = sqrt(6),         theta^2 = 6,         disc = 24, eps = (5, 2) [5 + 2*sqrt(6)]
    Elements are pairs (a, b) = a + b*theta.
    """
    def __init__(self, D):
        self.D = D
        if D == 5:
            self.tr_th, self.nm_th = 1, -1  # theta^2 - theta - 1 = 0
            self.disc = 5
            self.eps = (0, 1)
            self.sqrtD = (-1, 2)  # 2*theta - 1 = sqrt(5)
        elif D == 3:
            self.tr_th, self.nm_th = 0, -3  # theta^2 - 3 = 0
            self.disc = 12
            self.eps = (2, 1)
            self.sqrtD = (0, 1)
        elif D == 6:
            self.tr_th, self.nm_th = 0, -6  # theta^2 - 6 = 0
            self.disc = 24
            self.eps = (5, 2)
            self.sqrtD = (0, 1)
        else:
            raise ValueError(D)
        self.units_mod_sq = [(1, 0), (-1, 0), self.eps, (-self.eps[0], -self.eps[1])]
        self.th_p = (self.tr_th + math.sqrt(self.D)) / 2.0 if self.D == 5 else math.sqrt(self.D)
        self.th_m = (self.tr_th - math.sqrt(self.D)) / 2.0 if self.D == 5 else -math.sqrt(self.D)

    def add(self, x, y): return (x[0] + y[0], x[1] + y[1])
    def sub(self, x, y): return (x[0] - y[0], x[1] - y[1])
    def neg(self, x): return (-x[0], -x[1])
    def mul(self, x, y):
        # (a + b*th)(c + d*th) = ac + (ad+bc)*th + bd*(tr_th*th - nm_th)
        a, b = x; c, d = y
        return (a * c - b * d * self.nm_th, a * d + b * c + b * d * self.tr_th)
    def conj(self, x):
        return (x[0] + x[1] * self.tr_th, -x[1])
    def norm(self, x):
        # x * conj(x)
        return x[0] * x[0] + self.tr_th * x[0] * x[1] + self.nm_th * x[1] * x[1]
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
        """Return list of prime elements in O_K above rational prime p (1 if inert/ramified, 2 if split)."""
        if self.D == 5:
            leg = 0 if p == 5 else (1 if p % 5 in (1, 4) else -1)
        elif self.D == 3:
            leg = 0 if p in (2, 3) else (1 if p % 12 in (1, 11) else -1)
        elif self.D == 6:
            leg = 0 if p in (2, 3) else (1 if p % 24 in (1, 5, 19, 23) else -1)
        if leg == -1:
            return [(p, 0)]
        # Split or ramified: find (a, b) with |N(a + b*th)| == p using Cornacchia / Tonelli-Shanks + LLL/continued fractions!
        if self.D == 5 and p == 5: return [(-1, 2)]
        if self.D == 3 and p == 2: return [(1, 1)]
        if self.D == 3 and p == 3: return [(0, 1)]
        if self.D == 6 and p == 2: return [(2, 1)]
        if self.D == 6 and p == 3: return [(3, 1)]
        # Split prime p: solve x^2 ≡ D (mod 4p if D=5 else p), then use binary quadratic form reduction!
        # Find root r of th^2 - tr_th*th + nm_th ≡ 0 (mod p):
        r = None
        for x in range(p):
            if (x * x - self.tr_th * x + self.nm_th) % p == 0:
                r = x; break
        assert r is not None, f"No root mod {p} for D={self.D}"
        # Ideal is (p, theta - r). Reduce 2D lattice {(p, 0), (-r, 1)} in O_K until |N(v)| == p!
        # Use simple Gauss/Euclidean GCD in O_K between (p, 0) and (-r, 1)!
        # Since all three rings are Euclidean wrt |N(.)|, Euclidean algorithm ALWAYS terminates at exact generator!
        def euc_gcd(u, v):
            while v != (0, 0):
                # q = round(u / v)
                nv = self.norm(v)
                num = self.mul(u, self.conj(v))
                q0 = int(round(num[0] / nv))
                q1 = int(round(num[1] / nv))
                rem = self.sub(u, self.mul((q0, q1), v))
                assert abs(self.norm(rem)) < abs(nv), f"Euclid failed on {u}, {v}"
                u, v = v, rem
            return u
        pi = euc_gcd((p, 0), (-r, 1))
        assert abs(self.norm(pi)) == p, f"Wrong norm {self.norm(pi)} for p={p}"
        if leg == 0:
            return [pi]
        pi_c = self.conj(pi)
        assert self.divmod(pi, pi_c) is None
        return [pi, pi_c]

    def prime_factors(self, N):
        if N == 0: return []
        res = []
        for p in sorted(sp.factorint(abs(N)).keys()):
            res.extend(self.find_prime_above(p))
        return res

    def sqfree(self, x):
        for pi in self.prime_factors(self.norm(x)):
            pi2 = self.mul(pi, pi)
            while True:
                q = self.divmod(x, pi2)
                if q is None: break
                x = q
        # Reduce by unit squares eps^2 to keep coefficients tiny!
        eps2 = self.mul(self.eps, self.eps)
        eps2_inv = (eps2[0] + eps2[1]*self.tr_th, -eps2[1])
        # Wait: norm(eps^2) = +1 always, so eps2^-1 = conj(eps2)!!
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
        # Check if pi lies above 2:
        if np_ in (2, 4):
            # Dyadic prime!
            # Wait: ramification index e = 1 (inert: D=5, np_=4) or e = 2 (ramified: D=3,6, np_=2).
            # In O_K / pi^(2e+1), unit u is a square iff z^2 ≡ u (mod pi^(2e+1))!
            # For e=1 (D=5, pi=(2,0)): mod 8 (exact!).
            # For e=2 (D=3,6, pi^2 ~ 2): 2e+1 = 5 -> check mod pi^5 (equivalently mod 8*O_K since 8 = u*pi^6)!
            # Actually mod 8 (64 pairs) is ALWAYS >= pi^(2e+1) for BOTH e=1 and e=2!!
            # Wait: check exact congruence mod pi^(2e+1):
            e = 1 if np_ == 4 else 2
            mod_pi = (1, 0)
            for _ in range(2 * e + 1):
                mod_pi = self.mul(mod_pi, pi)
            # Exhaust residues mod 8 (since mod_pi divides 8!):
            for a in range(8):
                for b in range(8):
                    diff = self.sub(self.mul((a, b), (a, b)), u)
                    if self.divmod(diff, mod_pi) is not None:
                        return True
            return False
        elif pi[1] == 0:
            # Odd inert prime p: unit u in F_{p^2}* is square iff u^((p^2-1)/2) ≡ 1 mod p
            p = abs(pi[0])
            res, base, exp = (1, 0), (u[0] % p, u[1] % p), (p * p - 1) // 2
            while exp > 0:
                if exp & 1:
                    t = self.mul(res, base); res = (t[0] % p, t[1] % p)
                t = self.mul(base, base); base = (t[0] % p, t[1] % p)
                exp >>= 1
            return res == (1, 0)
        else:
            # Odd split or ramified prime pi with norm ±p (residue field F_p)!
            p = np_
            # Find root r of th ≡ r mod pi: since pi = (pa, pb) divides a + b*th => pb*th ≡ -pa (mod p)
            pa, pb = pi
            if pb % p != 0:
                th_mod = (-pa * pow(pb, -1, p)) % p
            else:
                # Ramified prime where pb ≡ 0 mod p? Wait: for D=3, p=3, pi=(0,1)=sqrt(3) -> th_mod = 0!
                th_mod = 0
            u_mod = (u[0] + u[1] * th_mod) % p
            assert u_mod != 0, f"u={u} divisible by pi={pi}?"
            return pow(u_mod, (p - 1) // 2, p) == 1

    def has_real_quartic_sol(self, b1, a, b2):
        # Must have real solution at BOTH real embeddings sigma_+ and sigma_-!
        for idx in (0, 1):
            B1 = self.real_vals(b1)[idx]
            A  = self.real_vals(a)[idx]
            B2 = self.real_vals(b2)[idx]
            if B1 > 0 or B2 > 0:
                continue
            # Both B1 < 0 and B2 < 0: need max of B1*t^4 + A*t^2 + B2 >= 0
            # Max occurs at t^2 = -A/(2*B1) > 0 iff A > 0, value = B2 - A^2/(4*B1) >= 0 <=> A^2 - 4*B1*B2 >= 0
            if not (A > 0 and A * A - 4 * B1 * B2 >= -1e-9):
                return False
        return True

    def has_quartic_sol_at_pi(self, b1, a, b2, pi):
        if self.is_local_square(b1, pi) or self.is_local_square(b2, pi):
            return True
        np_ = abs(self.norm(pi))
        if np_ == 4:
            residues = [(r, s) for r in range(2) for s in range(2)]
            margin = 3
        elif np_ == 2:
            residues = [(0, 0), (1, 0)]
            margin = 5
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
        max_depth = max(12, vd_disc + vb1 + vb2 + margin + 6)

        def pow_pi(k):
            res, b = (1, 0), pi
            while k > 0:
                if k & 1: res = self.mul(res, b)
                b = self.mul(b, b); k >>= 1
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
                if v > 2 * vd:
                    return True
                if min(2 * k, k + vd) >= v + margin:
                    continue
                if k >= max_depth:
                    return None
                pk = pow_pi(k)
                for r in residues:
                    stack.append((self.add(t0, self.mul(r, pk)), k + 1))
            return False

        r1 = branch(b1, a, b2)
        if r1 is True: return True
        pi2 = self.mul(pi, pi); pi4 = self.mul(pi2, pi2)
        r2 = branch(self.mul(b2, pi4), self.mul(a, pi2), b1)
        if r2 is True: return True
        assert r1 is False and r2 is False, f"Uncertain at pi={pi}"
        return False

    def two_isog(self, a, b):
        def sel(A, B):
            disc = self.sub(self.mul(A, A), self.mul((4, 0), B))
            bad_norm = 2 * self.D * abs(self.norm(B)) * abs(self.norm(disc))
            all_p = self.prime_factors(bad_norm)
            bad_p = [pi for pi in all_p if self.divmod((2, 0), pi) is not None or self.divmod(B, pi) is not None or self.divmod(disc, pi) is not None]
            div_p = [pi for pi in self.prime_factors(self.norm(B)) if self.divmod(B, pi) is not None]
            divs = list(self.units_mod_sq)
            for pi in div_p:
                divs = divs + [self.mul(d, pi) for d in divs]
            out = []
            for d in divs:
                b2 = self.divmod(B, d)
                assert b2 is not None
                if not self.has_real_quartic_sol(d, A, b2):
                    continue
                if all(self.has_quartic_sol_at_pi(d, A, b2, pi) for pi in bad_p):
                    out.append(d)
            return out

        S1 = sel(a, b)
        S2 = sel(self.mul((-2, 0), a), self.sub(self.mul(a, a), self.mul((4, 0), b)))
        ub = int(round(math.log2(len(S1) * len(S2)))) - 2
        return {"S1": S1, "S2": S2, "rank_ub": ub}


print("=== 1. CROSS-VALIDATING REAL QUADRATIC 2-DESCENT (Q(sqrt5), Q(sqrt3), Q(sqrt6)) ===")
for D in (5, 3, 6):
    K = RealQuadUFD(D)
    a, b = 0, 1600  # E1(2, 1)
    rQ = two_isogeny_descent(a, b, "E1(2,1)/Q")
    rQD = two_isogeny_descent(D * a, D * D * b, f"E1(2,1)^({D})/Q")
    rK = K.two_isog((a, 0), (b, 0))
    print(f"  Q(sqrt({D})) on E1(2,1): UB(Q)={rQ['rank_ub']} + UB(Q^{D})={rQD['rank_ub']} = {rQ['rank_ub']+rQD['rank_ub']} vs UB(K)={rK['rank_ub']} (|S1|={len(rK['S1'])},|S2|={len(rK['S2'])})")

print("\n=== 2. FIBER (5, 2) [d = 29] OVER GOLDEN FIELD K = Q(sqrt(5)) ===")
# t-system for (5, 2): Y1^2 = t^2 - 160, Y2^2 = 29*(t^2 - 80) = 29*(t - 4*sqrt(5))*(t + 4*sqrt(5)), Y3^2 = 29*t^2 - 3920!
# Degenerate points: w = 10 -> t = 10 + 40/10 = 14! w = 4 -> t = 4 + 40/4 = 14 (SAME t!!)!
# Wait: w = -10 -> t = -14! So ONLY TWO degenerate values t = +14 and t = -14!
K5 = RealQuadUFD(5)
# Compute gamma = sqfree(29 * (t - 4*sqrt(5))) at t = +14 and t = -14!
# Also note: Y2^2 = 29*(t - 4*sqrt(5))*(t + 4*sqrt(5)), so u = t - 4*sqrt(5) => t = u + 4*sqrt(5):
#   Curve G1 (with t^2 - 160): gamma*Y^2 = 29*u*(u^2 + 8*sqrt(5)*u - 80)
#     X = 29*gamma*u / 4 => a = 2*29*sqrt(5)*gamma, b = -5*29^2*gamma^2 (Wait: multiply by 4^2: 8/4=2, -80/16=-5!)
#   Curve G2 (with 29*t^2 - 3920): 29*t^2 - 3920 = 29*u^2 + 232*sqrt(5)*u + (29*80 - 3920) = 29*u^2 + 232*sqrt(5)*u - 1600!
#     X = 29*gamma*u / 4 => a = 2*29*sqrt(5)*gamma, b = -100*29*gamma^2!
for tag, t_val in [("t=+14", 14), ("t=-14", -14)]:
    t_sub = K5.sub((t_val, 0), K5.mul((4, 0), K5.sqrtD))
    gam = K5.sqfree(K5.mul((29, 0), t_sub))
    # G1: Y^2 = X*(X^2 + (58*sqrt(5)*gam)*X - 5*29^2*gam^2)
    a1 = K5.mul((58, 0), K5.mul(K5.sqrtD, gam))
    b1 = K5.mul((-5 * 29 * 29, 0), K5.mul(gam, gam))
    d1 = K5.two_isog(a1, b1)
    # G2: Y^2 = X*(X^2 + (58*sqrt(5)*gam)*X - 100*29*gam^2)
    a2 = K5.mul((58, 0), K5.mul(K5.sqrtD, gam))
    b2 = K5.mul((-100 * 29, 0), K5.mul(gam, gam))
    d2 = K5.two_isog(a2, b2)
    print(f"  [{tag}] gamma={gam} (norm {K5.norm(gam)}):")
    print(f"    G1 (with t^2 - 160)     : |S1|={len(d1['S1'])}, |S2|={len(d1['S2'])} => rank_Q(sqrt5) <= {d1['rank_ub']}!!")
    print(f"    G2 (with 29*t^2 - 3920) : |S1|={len(d2['S1'])}, |S2|={len(d2['S2'])} => rank_Q(sqrt5) <= {d2['rank_ub']}!!")

print("\n=== 3. FIBER (6, 1) [d = 37] OVER K = Q(sqrt(3)) AND K = Q(sqrt(6)) ===")
# t-system for (6, 1): Y1^2 = t^2 - 96, Y2^2 = 37*(t^2 - 48), Y3^2 = 37*t^2 - 2352!
# Degenerate w = 12 -> t = 12 + 24/12 = 14! w = 2 -> t = 2 + 24/2 = 14! w = -12 -> t = -14!
K3 = RealQuadUFD(3)
for tag, t_val in [("t=+14", 14), ("t=-14", -14)]:
    t_sub = K3.sub((t_val, 0), K3.mul((4, 0), K3.sqrtD))
    gam = K3.sqfree(K3.mul((37, 0), t_sub))
    # With t^2 - 96: u = t - 4*sqrt(3) -> t^2 - 96 = u^2 + 8*sqrt(3)*u - 48!
    # X = 37*gam*u/4 -> a = 2*37*sqrt(3)*gam, b = -3*37^2*gam^2!
    a1 = K3.mul((74, 0), K3.mul(K3.sqrtD, gam))
    b1 = K3.mul((-3 * 37 * 37, 0), K3.mul(gam, gam))
    d1 = K3.two_isog(a1, b1)
    # With 37*t^2 - 2352: 37*u^2 + 296*sqrt(3)*u + (37*48 - 2352) = 37*u^2 + 296*sqrt(3)*u - 576!
    # X = 37*gam*u/4 -> a = 2*37*sqrt(3)*gam, b = -36*37*gam^2!
    a2 = K3.mul((74, 0), K3.mul(K3.sqrtD, gam))
    b2 = K3.mul((-36 * 37, 0), K3.mul(gam, gam))
    d2 = K3.two_isog(a2, b2)
    print(f"  Q(sqrt(3)) [{tag}] gamma={gam} (norm {K3.norm(gam)}):")
    print(f"    R1 (with t^2 - 96)      : |S1|={len(d1['S1'])}, |S2|={len(d1['S2'])} => rank_Q(sqrt3) <= {d1['rank_ub']}!!")
    print(f"    R2 (with 37*t^2 - 2352) : |S1|={len(d2['S1'])}, |S2|={len(d2['S2'])} => rank_Q(sqrt3) <= {d2['rank_ub']}!!")

K6 = RealQuadUFD(6)
for tag, t_val in [("t=+14", 14), ("t=-14", -14)]:
    t_sub = K6.sub((t_val, 0), K6.mul((4, 0), K6.sqrtD))
    gam = K6.sqfree(t_sub)  # Y1^2 = (t - 4*sqrt(6))*(t + 4*sqrt(6)) -> no factor of 37!
    # With 37*(t^2 - 48): u = t - 4*sqrt(6) -> t^2 - 48 = u^2 + 8*sqrt(6)*u + 48!
    # gamma*Y^2 = 37*u*(u^2 + 8*sqrt(6)*u + 48) -> X = 37*gam*u/4 -> a = 74*sqrt(6)*gam, b = 3*37^2*gam^2!
    a1 = K6.mul((74, 0), K6.mul(K6.sqrtD, gam))
    b1 = K6.mul((3 * 37 * 37, 0), K6.mul(gam, gam))
    d1 = K6.two_isog(a1, b1)
    # With 37*t^2 - 2352: 37*u^2 + 296*sqrt(6)*u + (37*96 - 2352) = 37*u^2 + 296*sqrt(6)*u + 1200!
    # gamma*Y^2 = u*(37*u^2 + 296*sqrt(6)*u + 1200) -> X = 37*gam*u/4 -> a = 74*sqrt(6)*gam, b = 75*37*gam^2!
    a2 = K6.mul((74, 0), K6.mul(K6.sqrtD, gam))
    b2 = K6.mul((75 * 37, 0), K6.mul(gam, gam))
    d2 = K6.two_isog(a2, b2)
    print(f"  Q(sqrt(6)) [{tag}] gamma={gam} (norm {K6.norm(gam)}):")
    print(f"    S1 (with 37*(t^2 - 48)) : |S1|={len(d1['S1'])}, |S2|={len(d1['S2'])} => rank_Q(sqrt6) <= {d1['rank_ub']}!!")
    print(f"    S2 (with 37*t^2 - 2352) : |S1|={len(d2['S1'])}, |S2|={len(d2['S2'])} => rank_Q(sqrt6) <= {d2['rank_ub']}!!")
