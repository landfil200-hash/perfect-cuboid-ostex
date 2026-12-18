#!/usr/bin/env python3
"""
Exact Full 2-Selmer Sel^2 (3-conic Hilbert check over quadratic UFDs Q(i) and Q(sqrt(197)))
for:
  1. Fiber (14, 1) [S=197]:
     - E_0-pinned H_2 cover drop(ip, jp) at X=+13 over Q(i) [2-isog ub = 3 -> check Full Sel^2!]
     - E_0-pinned X_{E1, E2} covers drop(ps, p2) and drop(ps, m2) over Q(sqrt(197)) [2-isog ub = 3 -> check Full Sel^2!]
     - Also check ALL 4-root covers of H_2 pinned by E_0 over Q(i) (all 3 centers)!
  2. Fiber (13, 4) [S=185]:
     - E_2-pinned H_2 covers E_C^(17i) and E_C^(221) over Q(i) [2-isog ub = 3, 5 -> check Full Sel^2!]
     - Also check ALL 4-root covers of H_2 pinned by E_2 over Q(i) (dropping {1, i*c} or {1, -1} etc.)!
"""
import math, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD


def full_2selmer_quad(K: QuadUFD, R1, R2, label=""):
    """Exact Full 2-Selmer group Sel^2(E / K) for E: Y^2 = X*(X + R1)*(X + R2) over QuadUFD K."""
    # Remove common square pi^2 dividing both R1 and R2:
    g = math.gcd(abs(K.norm(R1)), abs(K.norm(R2)))
    if g > 1:
        for p in sorted(sp.factorint(g).keys()):
            for pi, _ in K.primes_above(p):
                pi2 = K.mul(pi, pi)
                while True:
                    q1, q2 = K.div_exact(R1, pi2), K.div_exact(R2, pi2)
                    if q1 is None or q2 is None:
                        break
                    R1, R2 = q1, q2

    def get_S(aa, bb):
        aa, bb = K.minimize_ab(aa, bb)
        facs_b, _ = K.factor(bb)
        gens = list(K.unit_gens) + list(facs_b.keys())
        disc_q = K.sub(K.mul(aa, aa), K.mul((4, 0), bb))
        bad_norm = abs(K.norm(bb)) * abs(K.norm(disc_q))
        odd_primes = []
        for p in sorted(sp.factorint(bad_norm).keys()):
            if p == 2: continue
            for pi, qn in K.primes_above(p):
                if K.val(bb, pi) > 0 or K.val(disc_q, pi) > 0:
                    odd_primes.append((pi, qn))
        sols = []
        for mask in range(1 << len(gens)):
            d = (1, 0)
            for bit in range(len(gens)):
                if (mask >> bit) & 1:
                    d = K.mul(d, gens[bit])
            b2 = K.div_exact(bb, d)
            if not K._local_solvable_2_and_real(d, aa, b2):
                continue
            ok = True
            for pi, qn in odd_primes:
                if not K._local_solvable_odd(d, aa, b2, pi, qn):
                    ok = False
                    break
            if ok:
                sols.append(K.sqfree(d))
        return sorted(set(sols))

    S0 = get_S(K.add(R1, R2), K.mul(R1, R2))
    S1 = get_S(K.sub(R2, K.mul((2, 0), R1)), K.mul(K.neg(R1), K.sub(R2, R1)))
    S2 = get_S(K.sub(R1, K.mul((2, 0), R2)), K.mul(K.neg(R2), K.sub(R1, R2)))

    S2_set = set(S2)
    triples = []
    for d0 in S0:
        for d1 in S1:
            d2 = K.sqfree(K.mul(d0, d1))
            if d2 in S2_set:
                triples.append((d0, d1, d2))

    # Filter by 3-conic local solvability at ALL real places, ALL odd bad primes, and ALL primes above 2!
    R2mR1 = K.sub(R2, R1)
    disc_norm = abs(K.norm(R1)) * abs(K.norm(R2)) * abs(K.norm(R2mR1))
    odd_bad = []
    for p in sorted(sp.factorint(disc_norm).keys()):
        if p == 2: continue
        for pi, qn in K.primes_above(p):
            odd_bad.append((pi, qn))

    def conic_ok_real(a, b, c):
        if K.D < 0:
            return True
        for idx in (0, 1):
            sa, sb, sc = K.real_sign(a, idx), K.real_sign(b, idx), K.real_sign(c, idx)
            if sa == sb == sc:
                return False
        return True

    def conic_ok_odd(a, b, c, pi, qn):
        va, vb, vc = K.val(a, pi), K.val(b, pi), K.val(c, pi)
        ua = K.div_exact(a, K.pow(pi, 2 * (va // 2)))
        ub = K.div_exact(b, K.pow(pi, 2 * (vb // 2)))
        uc = K.div_exact(c, K.pow(pi, 2 * (vc // 2)))
        pa, pb, pc = va & 1, vb & 1, vc & 1
        if pa + pb + pc in (0, 3):
            return True
        p_rat = next(iter(sp.factorint(qn).keys()))
        is_inert = (qn == p_rat * p_rat)
        px, py = pi
        def is_sq_mod(z):
            if not is_inert:
                t_mod = (-px * pow(py, -1, p_rat)) % p_rat
                r = (z[0] + z[1] * t_mod) % p_rat
                return pow(r, (p_rat - 1) // 2, p_rat) == 1
            e = (p_rat * p_rat - 1) // 2
            res = (1, 0); base = (z[0] % p_rat, z[1] % p_rat)
            while e > 0:
                if e & 1:
                    m = K.mul(res, base); res = (m[0] % p_rat, m[1] % p_rat)
                m = K.mul(base, base); base = (m[0] % p_rat, m[1] % p_rat)
                e >>= 1
            return res == (1, 0)
        if pa + pb + pc == 1:
            prod = K.neg(K.mul(ub, uc)) if pa == 1 else (K.neg(K.mul(ua, uc)) if pb == 1 else K.neg(K.mul(ua, ub)))
            return is_sq_mod(prod)
        else:
            if pa == 0: prod = K.neg(K.mul(K.div_exact(ub, pi), K.div_exact(uc, pi)))
            elif pb == 0: prod = K.neg(K.mul(K.div_exact(ua, pi), K.div_exact(uc, pi)))
            else: prod = K.neg(K.mul(K.div_exact(ua, pi), K.div_exact(ub, pi)))
            return is_sq_mod(prod)

    # Check prime(s) above 2 via Hensel conic check: a*t^2 + b = -c*w^2
    primes2 = K.primes_above(2)
    def conic_ok_2(a, b, c):
        for pi, qn in primes2:
            # Use K._local_solvable_prime2 on w^2 = (-a*c)*u^4 + 0*u^2*v^2 + (-b*c)*v^4? NO! Wait:
            # Conic a*x^2 + b*y^2 + c*z^2 = 0 has a solution iff (-a*c)*x^2 + (-b*c)*y^2 = w^2!
            # Direct check using K's lattice HNF mod pi^(2*e2+1)!
            e2 = 1 if K.mod4 else 2
            is_inert = (qn == 4)
            sq_prec = 2 * e2 + 1
            pi_sq = K.pow(pi, sq_prec)
            reps = [(0, 0), (1, 0), (0, 1), (1, 1)] if is_inert else [(0, 0), (1, 0)]
            a1, b1v = pi_sq
            a2, b2v = K.mul(K.theta, pi_sq)
            while b2v != 0:
                q_d = b1v // b2v
                a1, b1v, a2, b2v = a2, b2v, a1 - q_d * a2, b1v - q_d * b2v
            if b1v < 0: a1, b1v = -a1, -b1v
            H11, H00, H01 = b1v, abs(a2), a1 % abs(a2)
            def canon(z):
                q1, r1 = divmod(z[1], H11)
                return ((z[0] - q1 * H01) % H00, r1)
            usq = set()
            for r1 in range(H11):
                for r0 in range(H00):
                    if K.val((r0, r1), pi) == 0:
                        usq.add(canon(K.mul((r0, r1), (r0, r1))))
            def is_sq2(val):
                if val == (0, 0): return True
                vv = K.val(val, pi)
                if vv & 1: return False
                return canon(K.div_exact(val, K.pow(pi, vv))) in usq
            mv = min(K.val(a, pi), K.val(b, pi), K.val(c, pi))
            aa, bb, cc = a, b, c
            if mv >= 2:
                sh = K.pow(pi, 2 * (mv // 2))
                aa, bb, cc = K.div_exact(a, sh), K.div_exact(b, sh), K.div_exact(c, sh)
            if is_sq2(K.neg(K.mul(aa, cc))) or is_sq2(K.neg(K.mul(bb, cc))) or is_sq2(K.neg(K.mul(aa, bb))):
                continue
            neg_c = K.neg(cc)
            pows = [K.pow(pi, k) for k in range(14)]
            def chart(c2, c0):
                stack = [(r, 1) for r in reps]
                while stack:
                    t0, k = stack.pop()
                    val = K.add(K.mul(c2, K.mul(t0, t0)), c0)
                    if val == (0, 0) or is_sq2(K.mul(neg_c, val)):
                        return True
                    vv = K.val(val, pi)
                    deriv = K.mul((2, 0), K.mul(c2, t0))
                    vd = 1000 if deriv == (0, 0) else K.val(deriv, pi)
                    if vv > 2 * vd: return True
                    eff_k = min(2 * k + K.val(c2, pi), k + vd)
                    if eff_k >= vv + sq_prec: continue
                    if k >= 10: return True
                    pk = pows[k]
                    for r in reps:
                        stack.append((K.add(t0, K.mul(r, pk)), k + 1))
                return False
            if not (chart(aa, bb) or chart(K.mul(bb, pows[2]), aa)):
                return False
        return True

    surv = []
    for d0, d1, d2 in triples:
        if not (conic_ok_real(d1, K.neg(d0), K.neg(R1)) and
                conic_ok_real(d2, K.neg(d0), K.neg(R2)) and
                conic_ok_real(d2, K.neg(d1), K.neg(R2mR1))):
            continue
        ok = True
        for pi, qn in odd_bad:
            if not (conic_ok_odd(d1, K.neg(d0), K.neg(R1), pi, qn) and
                    conic_ok_odd(d2, K.neg(d0), K.neg(R2), pi, qn) and
                    conic_ok_odd(d2, K.neg(d1), K.neg(R2mR1), pi, qn)):
                ok = False
                break
        if not ok: continue
        if not (conic_ok_2(d1, K.neg(d0), K.neg(R1)) and
                conic_ok_2(d2, K.neg(d0), K.neg(R2)) and
                conic_ok_2(d2, K.neg(d1), K.neg(R2mR1))):
            continue
        surv.append((d0, d1, d2))

    rk = int(round(math.log2(len(surv)))) - 2
    print(f"  [{label}] |S0|={len(S0)}, |S1|={len(S1)}, |S2|={len(S2)} -> triples={len(triples)} -> |Sel^2|={len(surv)} => EXACT Sel^2 rank_ub = {rk}!!", flush=True)
    return rk, surv, R1, R2


def main():
    Qi = QuadUFD(-1)
    # 1. (14, 1) on H_2 over Q(i): E_0-pinned drop(ip, jp) at X=+13!
    print("=== 1. (14, 1) [S=197] E_0-PINNED H_2 COVER OVER Q(i) ===")
    u, v, S = 14, 1, 197
    rt = {'p1': (15, 0), 'm1': (-15, 0), 'ip': (0, 15), 'im': (0, -15), 'jp': (0, 13), 'jm': (0, -13)}
    for d1n, d2n, c4n in [('ip', 'jp', ('p1', 'm1', 'im', 'jm')), ('ip', 'jm', ('p1', 'm1', 'im', 'jp'))]:
        c1, c2, c3, c4 = [rt[n] for n in c4n]
        d1, d2 = rt[d1n], rt[d2n]
        gam = Qi.sqfree(Qi.mul((-u*v*S, 0), Qi.mul(Qi.sub((13, 0), d1), Qi.sub((13, 0), d2))))
        R1 = Qi.mul(gam, Qi.mul(Qi.sub(c4, c3), Qi.sub(c2, c1)))
        R2 = Qi.mul(gam, Qi.mul(Qi.sub(c4, c2), Qi.sub(c3, c1)))
        full_2selmer_quad(Qi, R1, R2, f"(14,1) H2/Q(i) drop({d1n},{d2n}) X=+13")

    # 2. (14, 1) on X_{E1, E2} over Q(sqrt(197)): E_0-pinned drop(ps, p2) & drop(ps, m2)!
    print("\n=== 2. (14, 1) [S=197] E_0-PINNED X_{E1,E2} COVERS OVER Q(sqrt(197)) ===")
    K197 = QuadUFD(197)
    sqS = K197.from_ab_sqrtD(0, 1)
    rt2 = {'p1': (195, 0), 'm1': (-195, 0), 'ps': K197.mul((15, 0), sqS), 'ms': K197.mul((-15, 0), sqS),
           'p2': K197.mul((13, 0), sqS), 'm2': K197.mul((-13, 0), sqS)}
    for d1n, d2n, c4n in [('ps', 'p2', ('p1', 'm1', 'ms', 'm2')), ('ps', 'm2', ('p1', 'm1', 'ms', 'p2'))]:
        c1, c2, c3, c4 = [rt2[n] for n in c4n]
        d1, d2 = rt2[d1n], rt2[d2n]
        gam = K197.sqfree(K197.neg(K197.mul(K197.sub((S, 0), d1), K197.sub((S, 0), d2))))
        R1 = K197.mul(gam, K197.mul(K197.sub(c4, c3), K197.sub(c2, c1)))
        R2 = K197.mul(gam, K197.mul(K197.sub(c4, c2), K197.sub(c3, c1)))
        full_2selmer_quad(K197, R1, R2, f"(14,1) X12/Q(sqrt(197)) drop({d1n},{d2n}) T=+S")

    # 3. (13, 4) [S=185] on H_2 over Q(i): E_2-pinned covers (drop {p1, jp} etc. — i.e., E_C^(d2) for d2 in {17i, 221})!
    print("\n=== 3. (13, 4) [S=185] E_2-PINNED H_2 COVERS OVER Q(i) ===")
    u, v, S = 13, 4, 185
    rt3 = {'p1': (17, 0), 'm1': (-17, 0), 'ip': (0, 17), 'im': (0, -17), 'jp': (0, 9), 'jm': (0, -9)}
    # Check ALL 4-root covers dropping one from Q1={p1, m1} and one from Q3={jp, jm} (pinned ONLY by E_2 = Q1*Q3!!):
    for d1n, d2n, c4n in [('p1', 'jp', ('m1', 'ip', 'im', 'jm')), ('p1', 'jm', ('m1', 'ip', 'im', 'jp'))]:
        c1, c2, c3, c4 = [rt3[n] for n in c4n]
        d1, d2 = rt3[d1n], rt3[d2n]
        # Wait: at degenerate point X_deg = u - v = 9 (and X = -9, AND what are the 2 admissible twists from E_2(13,4)?)
        # Remember in audit_series_101_to_200.json: d2_set = [(0, 17), (221, 0)]!
        # Check at X = 9: (9 - 17)*(9 - 9i) = -8*(9 - 9i) = -72*(1 - i) -> times -u*v*S = -52*185!
        for Xv in [9, -9]:
            gam = Qi.sqfree(Qi.mul((-u*v*S, 0), Qi.mul(Qi.sub((Xv, 0), d1), Qi.sub((Xv, 0), d2))))
            R1 = Qi.mul(gam, Qi.mul(Qi.sub(c4, c3), Qi.sub(c2, c1)))
            R2 = Qi.mul(gam, Qi.mul(Qi.sub(c4, c2), Qi.sub(c3, c1)))
            full_2selmer_quad(Qi, R1, R2, f"(13,4) H2/Q(i) drop({d1n},{d2n}) X={Xv:+d}")
        # Also test the OTHER coset (multiplied by 221 / (17i) = -13i = (0, -13))!
        for Xv in [9, -9]:
            gam0 = Qi.mul((-u*v*S, 0), Qi.mul(Qi.sub((Xv, 0), d1), Qi.sub((Xv, 0), d2)))
            gam = Qi.sqfree(Qi.mul(gam0, (0, 13)))
            R1 = Qi.mul(gam, Qi.mul(Qi.sub(c4, c3), Qi.sub(c2, c1)))
            R2 = Qi.mul(gam, Qi.mul(Qi.sub(c4, c2), Qi.sub(c3, c1)))
            full_2selmer_quad(Qi, R1, R2, f"(13,4) H2/Q(i) drop({d1n},{d2n}) X={Xv:+d} * 13i")

    # 4. BONUS: (10, 1) [S=101] on X_{E1, E2} over Q(sqrt(101)) — check Full Sel^2 of the ub=2 branches!
    print("\n=== 4. (10, 1) [S=101] E_5-PINNED X_{E1, E2} OVER Q(sqrt(101)) ===")
    K101 = QuadUFD(101)
    u, v, S = 10, 1, 101
    sq101 = K101.from_ab_sqrtD(0, 1)
    rt4 = {'p1': (99, 0), 'm1': (-99, 0), 'ps': K101.mul((11, 0), sq101), 'ms': K101.mul((-11, 0), sq101),
           'p2': K101.mul((9, 0), sq101), 'm2': K101.mul((-9, 0), sq101)}
    for d1n, d2n, c4n in [('p1', 'ps', ('m1', 'ms', 'p2', 'm2')), ('p1', 'ms', ('m1', 'ps', 'p2', 'm2'))]:
        c1, c2, c3, c4 = [rt4[n] for n in c4n]
        d1, d2 = rt4[d1n], rt4[d2n]
        gam = K101.sqfree(K101.neg(K101.mul(K101.sub((S, 0), d1), K101.sub((S, 0), d2))))
        R1 = K101.mul(gam, K101.mul(K101.sub(c4, c3), K101.sub(c2, c1)))
        R2 = K101.mul(gam, K101.mul(K101.sub(c4, c2), K101.sub(c3, c1)))
        full_2selmer_quad(K101, R1, R2, f"(10,1) X12/Q(sqrt(101)) drop({d1n},{d2n}) T=+S")


if __name__ == "__main__":
    main()
