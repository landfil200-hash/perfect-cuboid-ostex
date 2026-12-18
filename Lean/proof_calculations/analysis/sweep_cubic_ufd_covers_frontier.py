#!/usr/bin/env python3
"""
EXHAUSTIVE QUADRATIC-UFD CUBIC (3-ROOT) COVER SWEEP ON THE UNIQUE SURVIVING TRIPLES
OF (10, 1), (11, 8), AND (13, 4)!!

For ANY surviving triple (d0, d1, d2) on y^2 = C * Q_0(x^2) * Q_1(x^2) * Q_2(x^2),
where Q_i(x^2) = a_i*x^2 + b_i = d_i * z_i^2 (i = 0, 1, 2):
Pick ANY factor Q_k whose root field K = Q(sqrt(D_k)) is a QUADRATIC UFD (h(K) = 1:
D in {-1, 2, -2, 3, -3, 5, 11, -11, 13, 22, 37, 101, ...})!
Over K = Q(sqrt(D_k)), Q_k(x^2) = a_k * (x - r_k) * (x + r_k) = d_k * z_k^2!
So for EVERY rational point x in Q on this triple:
  (x - r_k) = mu * w^2   in K* / (K*)^2   with N_{K/Q}(mu) == sqfree(a_k * d_k)  (mod Q*^2)!!
  (Wait: (x - r_k)(x + r_k) = (a_k*x^2 + b_k)/a_k = (d_k / a_k) * z_k^2 => N(x - r_k) = a_k*d_k * sq!)
And multiplying (x - r_k) = mu * w^2 by EACH of the other two factors Q_j(x^2) = d_j * z_j^2 (j != k)
gives TWO DISTINCT elliptic curves OVER K with a K-rational 2-torsion point (at x = r_k):
  E_{k, j}^{(mu)}:  Y^2 = (mu * d_j) * (x - r_k) * (a_j * x^2 + b_j)!!
Shift T = x - r_k:
  a_j * x^2 + b_j = a_j * (T + r_k)^2 + b_j = a_j * T^2 + 2*a_j*r_k * T + (a_j*r_k^2 + b_j)
  (and note a_j*r_k^2 + b_j = (a_j*(-b_k/a_k) + b_j) = (a_k*b_j - a_j*b_k)/a_k != 0!)
Multiply by (a_j * mu * d_j)^2 and set U = a_j * mu * d_j * T:
  W^2 = U * (U^2 + [2 * a_j * r_k * mu * d_j] * U + [a_j * (a_j*r_k^2 + b_j) * (mu * d_j)^2])!!
  i.e.  W^2 = U * (U^2 + A_K * U + B_K)  OVER THE QUADRATIC UFD K!!

We compute the EXACT 2-isogeny Selmer rank upper bound rk(E_{k,j}^{(mu)} / K) = dim S1 + dim S2 - 2
for EVERY allowed mu in K* / (K*)^2 (with N_{K/Q}(mu) == a_k*d_k and supported only on primes | 2*a_k*r_k*d_k)!
If for EVEN ONE pair (k, j) (or taking min_{j != k} rk(E_{k,j}^{(mu)}) for EACH allowed mu!!),
EVERY allowed mu satisfies min_{j != k} rk(E_{k,j}^{(mu)} / K) <= 1 (or 0!!),
THAT ENTIRE FIBER CLOSES IMMEDIATELY BY ELEMENTARY K-CHABAUTY OVER A QUADRATIC UFD!!
"""
import itertools, math, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from sweep_all_10_sextics_ufd_quad import get_all_10_sextics, sqfree_int
from audit_quad_subfields_x02 import QuadUFD


def quad_2isog_selmer_ub(K: QuadUFD, A, B):
    res = K.two_isogeny_rank_ub(A, B)
    return res[0], res[1], res[2]


def test_cubic_covers_for_triple(u, v, sname, facs, ds, ufd_cache):
    """For surviving triple (d0, d1, d2) on sextic sname, test EVERY factor k whose root field K is a UFD!"""
    UFD_D = {-1, 2, -2, 3, -3, 5, 6, 7, -7, 11, -11, 13, 14, 17, 19, -19, 21, 22, 23, 29, 33, 37, 41, 43, -43, 53, 67, -67, 73, 101}
    results = []
    for k in range(3):
        ak, bk = facs[k]; dk = ds[k]
        Dk = sqfree_int(-ak * bk)
        if Dk == 1 or Dk not in UFD_D:
            continue
        if Dk not in ufd_cache:
            ufd_cache[Dk] = QuadUFD(Dk)
        K = ufd_cache[Dk]

        # Root r_k of a_k * x^2 + b_k = 0:  (a_k * x)^2 = -a_k * b_k = m^2 * Dk => a_k * r_k = m * sqrt(Dk)!
        m_rt = math.isqrt((-ak * bk) // Dk)
        assert m_rt * m_rt * Dk == -ak * bk
        # Represent r_k_num = a_k * r_k = m_rt * sqrt(Dk) in O_K:
        rk_num = (-m_rt, 2 * m_rt) if (Dk % 4 == 1) else (0, m_rt)
        # Equation: (a_k * x - rk_num)(a_k * x + rk_num) = a_k * (a_k*x^2 + b_k) = a_k * d_k * z_k^2!
        # Let target_norm = sqfree(a_k * d_k)!
        # WAIT: for x = p/q coprime: (a_k*p - q*rk_num)*(a_k*p + q*rk_num) = a_k * d_k * (q*z_k)^2!
        # Any prime ideal Pi | gcd(a_k*p - q*rk_num, a_k*p + q*rk_num) divides 2 * rk_num (or a_k)!
        # Wait: ALSO any prime dividing a_k * d_k can divide (a_k*p - q*rk_num) to odd power!
        # So mu in K* / (K*)^2 is supported ONLY on unit generators of O_K* AND primes Pi | (2 * a_k * d_k * m_rt * Dk)!
        bad_rat_p = set([2]) | set(sp.factorint(abs(ak * dk * m_rt * Dk)).keys())
        pi_gens = []
        for p in sorted(bad_rat_p):
            for Pi, _ in K.primes_above(p):
                pi_gens.append(Pi)
        unit_gens = K.unit_gens  # e.g. [-1, eps] or [i]
        all_gens = unit_gens + pi_gens
        target_N = sqfree_int(ak * dk)

        # Enumerate ALL mu in <all_gens> / squares with sqfree(N_{K/Q}(mu)) == target_N!
        # AND check local conic solvability of a_k*p - q*rk_num = mu * w^2 (automatically satisfied for real/rational norm,
        # plus check real embeddings if K is real: N(mu) = mu1 * mu2 = target_N * sq; wait: if target_N > 0, BOTH signs
        # (mu1>0, mu2>0) and (mu1<0, mu2<0) can occur because a_k*x can be > rk or < -rk!).
        mus = []
        # Fast filter: compute sqfree(norm(g)) for each gen and solve F2 parity? Even simpler, len(all_gens) <= 12!
        if len(all_gens) > 13:
            print(f"    [skip {sname} k={k} K({Dk}): {len(all_gens)} gens too large]", flush=True)
            continue
        gen_norms = [sqfree_int(K.norm(g)) for g in all_gens]
        for bits in itertools.product((0, 1), repeat=len(all_gens)):
            nm = 1
            for gn, bit in zip(gen_norms, bits):
                if bit: nm = sqfree_int(nm * gn)
            if nm != target_N:
                continue
            mu = (1, 0)
            for g, bit in zip(all_gens, bits):
                if bit: mu = K.mul(mu, g)
            mu = K.sqfree(mu)
            # Check real embedding sign if needed (Wait: if a_k*x - r_k = mu*w^2, then a_k*x + r_k = conj(mu)*conj(w)^2;
            # since x in R, sign(a_k*x - r_k) and sign(a_k*x + r_k) can be (+,+), (-,-), or (-,+) (if r_k > 0 -> a_k*x - r_k < a_k*x + r_k)!
            # So the ONLY impossible real sign is (+, -) when r_k > 0! Let's check:
            #   emb(rk_num) = (+m*sqrt(Dk), -m*sqrt(Dk)): if mu1 > 0 and mu2 < 0 -> a_k*x > m*sqrt(Dk) AND a_k*x < -m*sqrt(Dk) -> IMPOSSIBLE!)
            if Dk > 0:
                if K.D % 4 == 1:
                    sD = math.sqrt(Dk)
                    m1 = mu[0] + mu[1] * (1.0 + sD) * 0.5
                    m2 = mu[0] + mu[1] * (1.0 - sD) * 0.5
                else:
                    sD = math.sqrt(Dk)
                    m1 = mu[0] + mu[1] * sD
                    m2 = mu[0] - mu[1] * sD
                if m1 > 0 and m2 < 0:
                    continue
            mus.append(mu)

        # Deduplicate mus up to squares in K*
        mus = sorted(set(mus))
        # ALSO check if a_k*x - rk_num = mu * w^2 has a local solution at every bad prime p!
        # (Wait: (a_k*x - rk_num) = mu * w^2 is equivalent to: over Q, the binary form Re/Im of mu*w^2:
        #  Since 2*rk_num = conj(mu)*conj(w)^2 - mu*w^2 -> THIS IS A CONIC OVER Q!!
        #  Specifically, write w = s + t*omega in O_K:
        #    mu*w^2 = P_0(s, t) + P_1(s, t) * sqrt(Dk), where we need P_1(s, t) == -m_rt * q^2 (Wait: a_k*x - m_rt*sqrt(Dk) = mu*w^2
        #    => coeff of sqrt(Dk) in mu*w^2 MUST equal -m_rt * q^2!!)
        #  OH!! MY!! GOD!! THAT'S A DIAGONALIZABLE CONIC OVER Q THAT ELIMINATES HALF THE mus INSTANTLY!!
        #  Check that!! a_k * p/q - m_rt * sqrt(Dk) = mu * (s + t*omega)^2 / q^2?
        #  Wait: multiply by q^2: a_k*p*q - m_rt*q^2*sqrt(Dk) = mu * (S + T*omega)^2!
        #  Taking the sqrt(Dk)-part of mu*(S + T*omega)^2 gives a BINARY QUADRATIC FORM Q_mu(S, T) = -m_rt * q^2!
        #  Wait: for ANY prime p, if Q_mu(S, T) + m_rt * q^2 = 0 is NOT locally solvable over Q_p, that mu is IMPOSSIBLE!!
        # Let's include that exact Q-conic filter on mu!
        from audit_58_and_61_exact import hilbert_symbol_qp
        filtered_mus = []
        for mu in mus:
            # Write mu = (u0 + u1*sqrt(Dk)) / 2 (with u0, u1 integers):
            if Dk % 4 == 1:
                u0 = 2 * mu[0] + mu[1]; u1 = mu[1]
            else:
                u0 = 2 * mu[0]; u1 = 2 * mu[1]
            # Write w = (X + Y*sqrt(Dk))/2 => w^2 = ((X^2 + Dk*Y^2) + 2*X*Y*sqrt(Dk))/4
            # sqrt(Dk)-part of mu * w^2 = (u1*(X^2 + Dk*Y^2) + 2*u0*X*Y) / 8!
            # We need: u1*X^2 + 2*u0*X*Y + u1*Dk*Y^2 == -8 * m_rt * Z^2!
            # Complete the square if u1 != 0:
            #   (u1*X + u0*Y)^2 + (u1^2*Dk - u0^2)*Y^2 + 8*m_rt*u1*Z^2 == 0!
            #   Note u0^2 - Dk*u1^2 = 4 * N_{K/Q}(mu)!
            #   So: A_c*U^2 + B_c*Y^2 + C_c*Z^2 = 0 with A_c = 1, B_c = -4*N(mu), C_c = 8*m_rt*u1!
            if u1 == 0:
                # 2*u0*X*Y = -8*m_rt*Z^2 -> ALWAYS solvable (set X = -4*m_rt, Y = u0, Z = u0)!
                ok_c = True
            else:
                Ac = 1; Bc = -4 * K.norm(mu); Cc = 8 * m_rt * u1
                if (Ac > 0 and Bc > 0 and Cc > 0) or (Ac < 0 and Bc < 0 and Cc < 0):
                    ok_c = False
                else:
                    bp = set([2]) | set(sp.factorint(abs(Bc)).keys()) | set(sp.factorint(abs(Cc)).keys())
                    ok_c = all(hilbert_symbol_qp(-Ac*Cc, -Bc*Cc, p) == 1 for p in bp)
            if ok_c:
                filtered_mus.append(mu)

        # Now for EACH surviving mu, compute ub_j for BOTH j != k!
        # Equation: (a_k*x - rk_num) = mu * w^2,  a_j*x^2 + b_j = d_j * z_j^2!
        # Set X' = a_k * x:  X' - rk_num = mu * w^2,  a_j * X'^2 + b_j * a_k^2 = d_j * a_k^2 * z_j^2!
        # Shift T = X' - rk_num:
        #   a_j*(T + rk_num)^2 + b_j*a_k^2 = a_j*T^2 + (2*a_j*rk_num)*T + (a_j*rk_num^2 + b_j*a_k^2)
        #   Note a_j*rk_num^2 + b_j*a_k^2 = a_j*(-a_k*b_k) + b_j*a_k^2 = a_k*(a_k*b_j - a_j*b_k) in Z!!
        # Multiply by mu * d_j:
        #   Y^2 = (mu * d_j) * T * (a_j*T^2 + (2*a_j*rk_num)*T + a_k*(a_k*b_j - a_j*b_k))
        # Set U = a_j * mu * d_j * T:
        #   W^2 = U * (U^2 + [2*a_j*rk_num*mu*d_j]*U + [a_j*a_k*(a_k*b_j - a_j*b_k)*(mu*d_j)^2])!!
        other_js = [j for j in range(3) if j != k]
        mu_ubs = []
        worst_min_ub = 0
        for mu in filtered_mus:
            pair_ubs = []
            for j in other_js:
                aj, bj = facs[j]; dj = ds[j]
                md = K.mul(mu, (dj, 0))
                A_K = K.mul((2 * aj, 0), K.mul(rk_num, md))
                res_kj = aj * ak * (ak * bj - aj * bk)
                B_K = K.mul((res_kj, 0), K.mul(md, md))
                try:
                    ub, s1, s2 = quad_2isog_selmer_ub(K, A_K, B_K)
                except Exception as exc:
                    print(f"    [err ({u},{v}) {sname} k={k} K({Dk}) j={j}: {exc}]", flush=True)
                    ub = 99
                pair_ubs.append((j, ub))
            m_ub = min(u_val for _, u_val in pair_ubs)
            if m_ub > worst_min_ub:
                worst_min_ub = m_ub
            mu_ubs.append((mu, pair_ubs))
        tag = " *** JACKPOT: EVERY mu HAS K-RANK <= 1 (INSTANT UFD CLOSURE)!! ***" if (filtered_mus and worst_min_ub <= 1) else ""
        print(f"  ({u},{v}) {sname:9s} ds={str(ds):15s} | drop Q{k} over K=Q(sqrt({Dk:3d})) | |mu|={len(filtered_mus):2d} | worst_min_ub={worst_min_ub}{tag}", flush=True)
        for mu, pubs in mu_ubs:
            if min(uv for _, uv in pubs) <= 2:
                print(f"      mu={mu} -> {pubs}", flush=True)


def main():
    t0 = time.time()
    ufd_cache = {}
    cases = [
        # (10, 1): ALL single-triple and small-triple sextics!
        (10, 1, "X_{E0,E4}", [(1, 101, 1)]),
        (10, 1, "X_{E1,E4}", [(5, 101, 1)]),
        (10, 1, "X_{E2,E4}", [(505, 101, 101)]),
        (10, 1, "X_{E0,E5}", [(1, 101, 1)]),
        (10, 1, "X_{E1,E5}", [(5, 101, 1)]),
        (10, 1, "X_{E2,E5}", [(505, 101, 101)]),
        (10, 1, "X_{E4,E5}", [(10, 202, 2)]),
        # (11, 8): ALL single-triple sextics!
        (11, 8, "X_{E0,E5}", [(1, 185, 1)]),
        (11, 8, "X_{E1,E5}", [(11, 185, 1)]),
        (11, 8, "X_{E2,E5}", [(2035, 185, 185)]),
        (11, 8, "X_{E0,E4}", [(1, 185, 1)]),
        (11, 8, "X_{E1,E4}", [(11, 185, 1)]),
        (11, 8, "X_{E2,E4}", [(2035, 185, 185)]),
        (11, 8, "X_{E4,E5}", [(22, 370, 2)]),
        # (13, 4): single-triple & 2-triple sextics!
        (13, 4, "X_{E0,E4}", [(1, 185, 1)]),
        (13, 4, "X_{E0,E5}", [(1, 185, 1), (1, 10, 74)]),
        (13, 4, "X_{E1,E5}", [(74, 65, 1), (26, 185, 1)]),
        (13, 4, "X_{E1,E4}", [(74, 65, 1), (26, 185, 1)]),
        (13, 4, "X_{E2,E4}", [(4810, 185, 185)]),
        (13, 4, "X_{E2,E5}", [(4810, 185, 185)]),
        (13, 4, "X_{E0,E2}", [(1, 481, 481), (1, 185, 185), (1, 65, 65)]),
        (13, 4, "X_{E4,E5}", [(37, 130, 2), (13, 5, 37), (13, 370, 2), (5, 13, 37)]),
    ]
    for u, v, sname, tr_list in cases:
        sextics = dict((n, (C, f)) for n, C, f in get_all_10_sextics(u, v))
        _, facs = sextics[sname]
        for ds in tr_list:
            test_cubic_covers_for_triple(u, v, sname, facs, ds, ufd_cache)
    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
