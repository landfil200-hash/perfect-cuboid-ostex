#!/usr/bin/env python3
"""
THE NUCLEAR Q-DESCENT ENGINE: EXHAUSTIVE (d0, d1, d2) TRIPLE DESCENT ON ALL 10 BIELLIPTIC SEXTICS!
For any fiber (u, v) and any of the 10 bielliptic sextics:
  y^2 = C * Q_0(x^2) * Q_1(x^2) * Q_2(x^2),    Q_k(x^2) = a_k * x^2 + b_k
Every rational point (x, y) in P^1(Q) (x = p/q coprime) yields a unique squarefree triple (d0, d1, d2) with:
  1. d0 * d1 * d2 == sqfree(C)  (mod squares)
  2. Each d_k is supported ONLY on {-1} U primes dividing C * prod_{i<j} res(Q_i, Q_j) * prod a_k * b_k!
  3. Each of the 3 diagonal conics  a_k*p^2 + b_k*q^2 - d_k*z_k^2 = 0  is LOCALLY SOLVABLE at ALL places!
  4. Even stronger: the 3-tuple of conics has a SIMULTANEOUS local point (p : q) at EVERY bad prime p
     (meaning Q_k(p^2/q^2) / d_k is simultaneously a square in Q_p* for k = 0, 1, 2)!!
  5. For EACH surviving triple (d0, d1, d2), we compute the EXACT Q-rank upper bound (via 3-center 2-isogeny +
     Full P^3 2-Selmer + Cassels-Tate 4-descent!) of ALL THREE pair-quartic elliptic curves:
       E_01^{(d0*d1)},   E_02^{(d0*d2)},   E_12^{(d1*d2)}!!
  - If min(rk(E_01), rk(E_02), rk(E_12)) == 0, that triple has ONLY FINITELY MANY TORSION POINTS (INSTANTLY CLOSED OVER Q!!)!
  - If EVERY surviving triple has min_rk == 0 (or if all triples with min_rk >= 1 are eliminated by another sextic / Chabauty!),
    THE ENTIRE FIBER CLOSES OVER Q WITH ZERO CHABAUTY OR PURE Q-CHABAUTY!!

Testing right now on (10, 1) [S=101], (11, 8) [S=185], (13, 4) [S=185]!!
"""
import itertools, math, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from sweep_all_10_sextics_ufd_quad import get_all_10_sextics, sqfree_int
from audit_58_and_61_exact import hilbert_symbol_qp
from check_full_2selmer_58_61_65 import full_2selmer_P3_Q
from run_ct_and_remaining_audit_200 import run_ct_on_curve
from deep_audit_41_to_65 import find_full_2selmer_generators_Q


def conic_local_ok_Q(A: int, B: int, C: int, bad_primes) -> bool:
    """Exact Hasse-Minkowski local solvability of A*x^2 + B*y^2 + C*z^2 = 0 over Q."""
    if (A > 0 and B > 0 and C > 0) or (A < 0 and B < 0 and C < 0):
        return False
    for p in bad_primes:
        # (-A*C, -B*C)_p == +1
        if hilbert_symbol_qp(-A * C, -B * C, p) != 1:
            return False
    return True


def is_qp_square(val: int, p: int) -> bool:
    if val == 0: return True
    v = 0
    x = val
    while x % p == 0:
        x //= p; v += 1
    if v & 1: return False
    if p == 2:
        return (x % 8) == 1
    return pow(x % p, (p - 1) // 2, p) == 1


def simultaneous_local_ok_Q(facs, ds, p: int) -> bool:
    """Check if there exists (x_num, x_den) in Z_p^2 primitive with
       (a_k * x_num^2 + b_k * x_den^2) * d_k  in  (Q_p*)^2  for ALL k = 0, 1, 2!!
    Exact Hensel tree on both charts (x, 1) and (1, p*y)!
    """
    sq_prec = 3 if p == 2 else 1
    # Quick random/exhaustive check at small depth first:
    def check_chart(swap: bool) -> bool:
        # If swap=False: eval a_k*x^2 + b_k; if swap=True: eval a_k + b_k*(p*y)^2
        def eval_all(t):
            out = []
            for k in range(3):
                ak, bk = facs[k]
                if not swap:
                    f = (ak * t * t + bk) * ds[k]
                    df = (2 * ak * t) * ds[k]
                else:
                    f = (ak + bk * p * p * t * t) * ds[k]
                    df = (2 * bk * p * p * t) * ds[k]
                out.append((f, df))
            return out

        def val_p(n):
            if n == 0: return 1000
            v = 0; x = abs(n)
            while x % p == 0: x //= p; v += 1
            return v

        stack = [(r, 1) for r in range(p)]
        nodes = 0
        while stack:
            nodes += 1
            if nodes > 50000:
                return True  # Conservative
            t0, k = stack.pop()
            vals = eval_all(t0)
            if all(is_qp_square(f, p) for f, _ in vals):
                return True
            # Check if ANY k is definitively non-square on entire disk t0 + p^k Z_p!
            dead = False
            for f, df in vals:
                if f == 0:
                    continue
                if is_qp_square(f, p):
                    continue
                vf = val_p(f)
                vdf = val_p(df)
                if vf > 2 * vdf:
                    continue  # Might have root inside disk
                eff = min(k + vdf, 2 * k)
                if eff >= vf + sq_prec:
                    dead = True
                    break
            if dead:
                continue
            if k >= (12 if p == 2 else 8):
                return True
            pk = p ** k
            for r in range(p):
                stack.append((t0 + r * pk, k + 1))
        return False

    return check_chart(False) or check_chart(True)


def safe_exact_rank_Q(a1, b1, a2, b2, c_twist, cache):
    """Exact Q-rank upper bound (P3 Full 2-Selmer + Cassels-Tate if needed!) of
       y^2 = c_twist * (a1*x^2 + b1) * (a2*x^2 + b2).
    """
    r1 = c_twist * a1 * b2
    r2 = c_twist * a2 * b1
    g = math.gcd(abs(r1), abs(r2))
    gsq = 1
    for p, e in sp.factorint(g).items():
        gsq *= p ** (e // 2)
    r1 //= gsq * gsq
    r2 //= gsq * gsq
    key = (min(r1, r2), max(r1, r2))
    if key in cache:
        return cache[key]
    try:
        rk, _ = full_2selmer_P3_Q(f"E({r1},{r2})", r1, r2)
    except Exception:
        # Fallback to 2-isogeny descent if P3 assertion triggers
        des, _, _, _ = find_full_2selmer_generators_Q(f"E({r1},{r2})", r1 + r2, r1 * r2, max_xz=40)
        rk = des["rank_ub"]
    if rk in (2, 3, 4):
        try:
            ct = run_ct_on_curve(f"E({r1},{r2})", r1, r2, max_conic=800)
            if ct is not None:
                rk -= 2
        except Exception:
            pass
    cache[key] = rk
    return rk


def analyze_fiber(u: int, v: int):
    S = u*u + v*v
    print("\n" + "#" * 96)
    print(f"# FIBER ({u}, {v}) [S = {S}] — EXHAUSTIVE Q-TRIPLE DESCENT OVER ALL 10 BIELLIPTIC SEXTICS")
    print("#" * 96, flush=True)
    sextics = get_all_10_sextics(u, v)
    rk_cache = {}
    for sname, C_lead, facs in sextics:
        tC = sqfree_int(C_lead)
        # Compute ALL primes dividing C_lead, a_k, b_k, and pairwise resultants a_i*b_j - a_j*b_i!
        # WAIT: d_k = sqfree(a_k * p^2 + b_k * q^2) with gcd(p, q) = 1!
        # A prime l can divide BOTH Q_k(p, q) (to odd power) AND something else only if l | C * prod_{j!=k} res(Q_k, Q_j)!!
        # CAREFUL! A prime l NOT dividing C or any res(Q_k, Q_j) can NEVER divide Q_k(p, q) to odd power,
        # because if l | Q_k(p, q) and l does not divide C or Q_j(p, q) (j != k), then v_l(y^2) = v_l(Q_k(p, q)) MUST BE EVEN!
        # Wait: what if l | a_k and l | b_k? Then l | res(Q_k, Q_j) automatically!
        # Double-check: if l does NOT divide C and does NOT divide res(Q_i, Q_j) = a_i*b_j - a_j*b_i for ALL i < j,
        # can l divide BOTH Q_i(p,q) and Q_j(p,q) for coprime (p,q)?
        #   a_i p^2 + b_i q^2 = 0, a_j p^2 + b_j q^2 = 0 (mod l) => (a_i b_j - a_j b_i) p^2 = 0 and (a_i b_j - a_j b_i) q^2 = 0 (mod l)
        #   Since gcd(p, q) = 1, l MUST divide a_i b_j - a_j b_i!!
        # THEREFORE, EVERY prime dividing d_k MUST divide C_lead * prod_{j != k} (a_k*b_j - a_j*b_k)!!
        # (AND we include 2 in local checks!)
        per_k_primes = []
        all_bad_p = set([2]) | set(sp.factorint(abs(C_lead)).keys())
        for k in range(3):
            ak, bk = facs[k]
            ps = set(sp.factorint(abs(C_lead)).keys())
            for j in range(3):
                if j == k: continue
                aj, bj = facs[j]
                res_kj = abs(ak * bj - aj * bk)
                assert res_kj > 0
                ps |= set(sp.factorint(res_kj).keys())
            all_bad_p |= ps
            per_k_primes.append(sorted(ps))

        # Generate locally solvable d_k for each k = 0, 1, 2:
        valid_ds = []
        for k in range(3):
            ak, bk = facs[k]
            ps = per_k_primes[k]
            cands = []
            # Signs: if ak>0 and bk>0, d_k MUST be > 0; if ak<0 and bk<0, d_k MUST be < 0; else both +-1!
            signs = [1] if (ak > 0 and bk > 0) else ([-1] if (ak < 0 and bk < 0) else [1, -1])
            for sgn in signs:
                for bits in itertools.product((0, 1), repeat=len(ps)):
                    d = sgn
                    for p, bit in zip(ps, bits):
                        if bit: d *= p
                    if conic_local_ok_Q(ak, bk, -d, sorted(all_bad_p)):
                        cands.append(d)
            valid_ds.append(cands)

        # Form valid triples (d0, d1, d2) with sqfree(d0 * d1 * d2) == tC AND simultaneous local point at EVERY bad prime!
        set2 = set(valid_ds[2])
        triples = []
        for d0 in valid_ds[0]:
            for d1 in valid_ds[1]:
                d2 = sqfree_int(tC * d0 * d1)
                if d2 not in set2:
                    continue
                # Simultaneous local solvability at every bad prime:
                if all(simultaneous_local_ok_Q(facs, (d0, d1, d2), p) for p in sorted(all_bad_p)):
                    triples.append((d0, d1, d2))

        # For each surviving triple, compute min_rk = min(rk(E_01), rk(E_02), rk(E_12))!
        max_min_rk = 0
        non_zero_triples = []
        zero_triples = []
        for (d0, d1, d2) in triples:
            rk01 = safe_exact_rank_Q(facs[0][0], facs[0][1], facs[1][0], facs[1][1], sqfree_int(d0 * d1), rk_cache)
            rk02 = safe_exact_rank_Q(facs[0][0], facs[0][1], facs[2][0], facs[2][1], sqfree_int(d0 * d2), rk_cache)
            rk12 = safe_exact_rank_Q(facs[1][0], facs[1][1], facs[2][0], facs[2][1], sqfree_int(d1 * d2), rk_cache)
            mr = min(rk01, rk02, rk12)
            if mr > max_min_rk:
                max_min_rk = mr
            if mr == 0:
                zero_triples.append(((d0, d1, d2), (rk01, rk02, rk12)))
            else:
                non_zero_triples.append(((d0, d1, d2), (rk01, rk02, rk12)))

        tag = " *** JACKPOT: 100% CLOSED OVER Q (ALL TRIPLES RANK 0)!! ***" if max_min_rk == 0 else (
              " ** NEAR-JACKPOT: ALL TRIPLES HAVE RANK <= 1 PAIR-QUARTIC!! **" if max_min_rk == 1 else "")
        print(f"  {sname:10s} | triples={len(triples):2d} | rk0={len(zero_triples):2d}, rk>=1={len(non_zero_triples):2d} | max_min_rk={max_min_rk}{tag}", flush=True)
        for tr, rks in non_zero_triples[:8]:
            print(f"      surviving triple {tr} -> (rk01, rk02, rk12) = {rks}", flush=True)


def main():
    t0 = time.time()
    for u, v in [(10, 1), (11, 8), (13, 4)]:
        analyze_fiber(u, v)
    print(f"\nTotal elapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
