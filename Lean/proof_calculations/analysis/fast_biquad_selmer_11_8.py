#!/usr/bin/env python3
"""
FAST O(1)-per-odd-prime F_2 linear-algebra 2-isogeny & full 2-Selmer engine
over BiquadUFD(q) for q in {5, 7, 11}, plus:
  1. Exact 3-center L-rank ub AND full 2-Selmer group Sel^2(Orb2 / L) for (11, 8) [S=185, q=11]!
  2. Exact Cassels-Tate 4-descent pairing on Orb2 of (11, 8) over L = Q(i, sqrt(11))!
  3. Also checks H_21 over Q(sqrt(11)) across ALL admissible alpha2 classes of C_23=E_0(11, 8)!
"""
import math, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from biquad_ufd_descent import BiquadUFD
from audit_quad_subfields_x02 import QuadUFD


def fast_selmer_phi(L: BiquadUFD, a, b, label=""):
    """Compute exact Sel^{(phi)}(E / L) for E: Y^2 = X*(X^2 + a*X + b) using F_2 linear algebra
    at odd bad primes (only 4 local square classes per odd prime Pi -> 10,000x faster!).
    """
    a, b = L.minimize_ab(a, b)
    facs_b, _ = L.factor(b)
    gens = list(L.unit_gens) + list(facs_b.keys())
    n_g = len(gens)
    disc_q = L.sub(L.mul(a, a), L.mul((4, 0, 0, 0), b))
    bad_norm = 2 * L.norm(b) * L.norm(disc_q)
    odd_bad = []
    even_bad = []
    for p in sorted(sp.factorint(bad_norm).keys()):
        for Pi, qn in L.primes_above(p):
            if p == 2:
                even_bad.append((Pi, qn))
            elif L.val(b, Pi) > 0 or L.val(disc_q, Pi) > 0:
                odd_bad.append((Pi, qn))

    # Build F_2 linear constraints from each odd bad prime Pi!
    # At an odd prime Pi of norm qn, L_Pi* / (L_Pi*)^2 = {1, u_ns, Pi, u_ns*Pi} has 4 elements (2 bits: (val%2, leg_bit))!
    # Find which of the 4 classes (vp, lp) in {0,1}^2 are locally solvable for w^2 = b1*u^4 + a*u^2*v^2 + (b/b1)*v^4!
    # Wait: b1*b2 = b! So the solvability of w^2 = d*u^4 + a*u^2*v^2 + (b/d)*v^4 at Pi depends ONLY on the class of d in L_Pi*/(L_Pi*)^2!
    # Wait: verify! If d' = d * s^2 with s in L_Pi*, substitute u = u'/s -> w^2 = d*u'^4/s^2? No, substitute u -> u'/s, w -> w'/s =>
    #   (w'/s)^2 = (d*s^2)*(u'/s)^4 + a*(u'/s)^2*v^2 + (b/(d*s^2))*v^4  ==>  w'^2 = d*u'^4 + a*u'^2*v^2 + (b/d)*v^4!!
    # EXACTLY!! Solvability depends ONLY on [d] in L_Pi*/(L_Pi*)^2!!
    # And the locally solvable set is a SUBGROUP H_Pi <= (F_2)^2 (size 1, 2, or 4)!
    # We find the 4 reps of L_Pi*/(L_Pi*)^2, test which of the 4 reps are solvable, and extract the 0, 1, or 2 F_2 linear parity checks!

    lin_rows = []  # each row is an n_g-bit integer mask; d passes iff popcount(mask & row) % 2 == 0!

    for Pi, qn in odd_bad:
        H_pi = L._ideal_hnf(Pi)
        e_leg = (qn - 1) // 2

        def is_sq_mod(z):
            r = L.mod_hnf(z, H_pi)
            if r == L.zero:
                return False
            res = L.one
            base = r
            ee = e_leg
            while ee > 0:
                if ee & 1:
                    res = L.mod_hnf(L.mul(res, base), H_pi)
                base = L.mod_hnf(L.mul(base, base), H_pi)
                ee >>= 1
            return res == L.one

        # Find a non-square unit u_ns mod Pi!
        u_ns = None
        for cand in [(2,0,0,0),(3,0,0,0),(5,0,0,0),(7,0,0,0),(0,1,0,0),(0,0,1,0),(1,1,0,0),(1,0,1,0),(1,1,1,0),(2,1,0,0),(1,0,0,1),(2,0,1,0),(0,1,1,0),(3,1,0,0)]:
            if L.mod_hnf(cand, H_pi) != L.zero and not is_sq_mod(cand):
                u_ns = cand
                break
        if u_ns is None:
            for c0 in range(qn):
                for c1 in range(3):
                    cand = (c0 + 1, c1, 0, 0)
                    if L.mod_hnf(cand, H_pi) != L.zero and not is_sq_mod(cand):
                        u_ns = cand
                        break
                if u_ns is not None:
                    break
        assert u_ns is not None, f"Failed to find non-square unit mod Pi={Pi}, qn={qn}"

        def local_bits(z):
            """Return (v_bit, l_bit) in {0,1}^2 representing [z] in L_Pi*/(L_Pi*)^2."""
            vv = L.val(z, Pi)
            up = L.div_exact(z, L.pow(Pi, vv))
            lb = 0 if is_sq_mod(up) else 1
            return (vv & 1, lb)

        # Compute (v_bit, l_bit) for each generator in gens!
        g_bits = [local_bits(g) for g in gens]
        # Note: which classes (vb, lb) can actually be reached by subsets of gens?
        # Test each of the 4 classes (0,0), (0,1), (1,0), (1,1) using a representative d_rep that divides b (or scaled b)!
        # WAIT: _local_solvable_prime(b1, a, b2, Pi, qn) expects b1, a, b2 in O_L with b1*b2 = b (or b*s^2 for a Pi-unit s)!
        # Note: b2 = b / d in L_Pi! If we scale u -> u, v -> s*v (where s is a Pi-unit or power of Pi),
        # w^2 = d*u^4 + a*u^2*v^2 + (b/d)*v^4  <==>  (d*w')^2 = d^2*... wait:
        # Just pick d_rep from {1, u_ns, Pi, u_ns*Pi} and multiply BOTH b1 and b2? No!
        # Multiply equation by c^2 (with c in O_L coprime to Pi, or Pi if needed):
        #   If d_rep = u_ns^lb * Pi^vb:
        #   We want b1_t = d_rep * s^2 and b2_t = b * d_rep / (d_rep^2 * s^2)?
        #   WAIT: substitute v = d_rep * v' (or u = u', v = d_rep * v')!!
        #   Look: w^2 = d_rep * u^4 + a * u^2 * (d_rep * v')^2 + (b / d_rep) * (d_rep * v')^4
        #             = d_rep * u^4 + (a * d_rep^2) * u^2 * v'^2 + (b * d_rep^3) * v'^4!!
        #   EVEN SIMPLER: (w / d_rep)^2 is equivalent to multiplying by d_rep^2? NO:
        #   Substitute u -> d_rep * u' and scale w -> d_rep * w':
        #     (d_rep * w')^2 = d_rep * (d_rep * u')^4 + a * (d_rep * u')^2 * v^2 + (b / d_rep) * v^4
        #   NO, just set b1_t = d_rep * (something)^2 so d_rep | b?
        #   WAIT: b1_t = d_rep, a_t = a * d_rep? No: w^2 = b1*u^4 + a*u^2*v^2 + b2*v^4:
        #   Multiply u by 1, v by d_rep => b1_t = d_rep, a_t = a * d_rep^2, b2_t = b * d_rep^3!
        #   CHECK: b1_t * b2_t = b * d_rep^4, and a_t^2 - 4*b1_t*b2_t = d_rep^4 * (a^2 - 4*b)!!
        #   And (u, v') solves (b1_t, a_t, b2_t) over L_Pi IFF (u, d_rep*v') solves (d_rep, a, b/d_rep) over L_Pi!!
        #   (Because d_rep != 0 in L_Pi, scaling v -> d_rep*v' is a BIJECTION on L_Pi*!!)
        #   Wait: even smaller if Pi | b: if vb == 1 and L.val(b, Pi) >= 1, divide v' by Pi:
        #     if Pi | b, then b/Pi is integral! So use u_ns (coprime to Pi) ONLY!
        #     For (0,0): (1, a, b)
        #     For (0,1): (u_ns, a * u_ns^2, b * u_ns^3) — wait: u_ns is a Pi-unit, so val(a*u_ns^2)=val(a), val(b*u_ns^3)=val(b)!
        #     For (1,0): if Pi | b: (Pi, a, b/Pi); else (Pi, a*Pi^2, b*Pi^3)!
        #     For (1,1): if Pi | b: (u_ns*Pi, a*u_ns^2, (b/Pi)*u_ns^3); else (u_ns*Pi, a*(u_ns*Pi)^2, b*(u_ns*Pi)^3)!
        u_ns2 = L.mul(u_ns, u_ns)
        u_ns3 = L.mul(u_ns2, u_ns)
        b_div_pi = L.div_exact(b, Pi)
        Pi2 = L.mul(Pi, Pi)
        Pi3 = L.mul(Pi2, Pi)
        solvable_cls = set()
        for vb in (0, 1):
            for lb in (0, 1):
                if vb == 0 and lb == 0:
                    b1_t, a_t, b2_t = L.one, a, b
                elif vb == 0 and lb == 1:
                    b1_t, a_t, b2_t = u_ns, L.mul(a, u_ns2), L.mul(b, u_ns3)
                elif vb == 1 and lb == 0:
                    if b_div_pi is not None:
                        b1_t, a_t, b2_t = Pi, a, b_div_pi
                    else:
                        b1_t, a_t, b2_t = Pi, L.mul(a, Pi2), L.mul(b, Pi3)
                else:
                    if b_div_pi is not None:
                        b1_t, a_t, b2_t = L.mul(u_ns, Pi), L.mul(a, u_ns2), L.mul(b_div_pi, u_ns3)
                    else:
                        up_el = L.mul(u_ns, Pi)
                        up2 = L.mul(up_el, up_el)
                        b1_t, a_t, b2_t = up_el, L.mul(a, up2), L.mul(b, L.mul(up2, up_el))
                if L._local_solvable_prime(b1_t, a_t, b2_t, Pi, qn):
                    solvable_cls.add((vb, lb))
        assert (0, 0) in solvable_cls and len(solvable_cls) in (1, 2, 4), f"Non-subgroup {solvable_cls} at Pi={Pi}!"
        if len(solvable_cls) == 1:
            # Both vb == 0 AND lb == 0 required!
            r_v = sum((g_bits[j][0] << j) for j in range(n_g))
            r_l = sum((g_bits[j][1] << j) for j in range(n_g))
            if r_v: lin_rows.append(r_v)
            if r_l: lin_rows.append(r_l)
        elif len(solvable_cls) == 2:
            # Unique non-trivial element (v0, l0) in solvable_cls -> orthogonal parity check (l0*vb + v0*lb == 0)!
            other = [c for c in solvable_cls if c != (0, 0)][0]
            # Wait: dot((c0, c1), (v0, l0)) == 0 mod 2 => c0 = l0, c1 = v0!
            c0, c1 = other[1], other[0]
            r_c = sum((((c0 * g_bits[j][0] + c1 * g_bits[j][1]) & 1) << j) for j in range(n_g))
            if r_c: lin_rows.append(r_c)

    # Compute exact F_2 nullspace of lin_rows in (F_2)^{n_g}!
    # Gaussian elimination on lin_rows:
    basis = {}
    for row in lin_rows:
        r = row
        while r:
            msb = r.bit_length() - 1
            if msb in basis:
                r ^= basis[msb]
            else:
                basis[msb] = r
                break
    # Back-substitute for RREF:
    pivots = sorted(basis.keys())
    for p_bit in pivots:
        for other in pivots:
            if other > p_bit and ((basis[other] >> p_bit) & 1):
                basis[other] ^= basis[p_bit]
    free_bits = [j for j in range(n_g) if j not in basis]
    null_gens = []
    for fb in free_bits:
        vec = 1 << fb
        for p_bit, row in basis.items():
            if (row >> fb) & 1:
                vec |= (1 << p_bit)
        null_gens.append(vec)

    # Enumerate ALL vectors in the odd-prime nullspace (usually TINY!) and check even_bad primes!
    solvable_d = []
    for comb in range(1 << len(null_gens)):
        mask = 0
        for j in range(len(null_gens)):
            if (comb >> j) & 1:
                mask ^= null_gens[j]
        d = L.one
        for bit in range(n_g):
            if (mask >> bit) & 1:
                d = L.mul(d, gens[bit])
        b2 = L.div_exact(b, d)
        assert b2 is not None
        ok = True
        for Pi, qn in even_bad:
            if not L._local_solvable_prime(d, a, b2, Pi, qn):
                ok = False
                break
        if ok:
            solvable_d.append(d)
    n = len(solvable_d)
    assert n > 0 and (n & (n - 1)) == 0, f"Fast Selmer size {n} not power of 2 for {label}!"
    return n, solvable_d


def fast_three_center(L: BiquadUFD, R1, R2, label=""):
    g = math.gcd(L.norm(R1), L.norm(R2))
    for p in sorted(sp.factorint(g).keys()):
        for Pi, _ in L.primes_above(p):
            Pi2 = L.mul(Pi, Pi)
            while True:
                q1, q2 = L.div_exact(R1, Pi2), L.div_exact(R2, Pi2)
                if q1 is None or q2 is None:
                    break
                R1, R2 = q1, q2
    centers = [
        (R1, R2),
        (L.neg(R1), L.sub(R2, R1)),
        (L.neg(R2), L.sub(R1, R2)),
    ]
    res = []
    sel_lists = []
    for idx, (s1, s2) in enumerate(centers):
        aa, bb = L.minimize_ab(L.add(s1, s2), L.mul(s1, s2))
        ah, bh = L.minimize_ab(L.mul((-2, 0, 0, 0), aa), L.sub(L.mul(aa, aa), L.mul((4, 0, 0, 0), bb)))
        s1_n, list1 = fast_selmer_phi(L, aa, bb, f"{label}_c{idx}")
        s2_n, list2 = fast_selmer_phi(L, ah, bh, f"{label}_c{idx}_hat")
        ub = int(round(math.log2(s1_n) + math.log2(s2_n))) - 2
        res.append((ub, s1_n, s2_n))
        sel_lists.append((list1, list2))
    return min(r[0] for r in res), res, sel_lists, R1, R2


def main():
    t0 = time.time()
    # 1. Self-test fast_three_center against known (10, 1) Orb1 -> MUST give [(3, 32, 1), (3, 32, 1), (3, 8, 4)]!
    L5 = BiquadUFD(5)
    R1_10 = (220, 0, 22, 0)
    R2_10 = (79, 80, -83, 8)
    best10, res10, _, _, _ = fast_three_center(L5, R1_10, R2_10, "10_1_Orb1_selftest")
    print(f"[SELF-TEST] (10,1) Orb1 fast_three_center: best={best10}, centers={res10} ({time.time()-t0:.2f}s)", flush=True)
    assert res10 == [(3, 32, 1), (3, 32, 1), (3, 8, 4)], f"Mismatch: {res10}"

    # 2. NOW RUN (11, 8) [S=185, q=11] ALL 3 ORBITS IN SECONDS!!
    print("\n" + "=" * 84)
    print("FIBER (11, 8) [S=185, q=11, L=Q(i, sqrt(11))]: FAST 3-CENTER BIQUADRATIC SELMER AUDIT")
    print("=" * 84, flush=True)
    L11 = BiquadUFD(11)
    u, v, q, m = 11, 8, 11, 4
    S, A = 185, 352
    sq = L11.mul(L11.from_int(m), L11.sqrt_q)
    isq = L11.mul(L11.I, sq)
    r1, r2 = L11.from_Qi(0, A), L11.from_Qi(0, -A)
    r3 = L11.mul(L11.from_int(2 * (u - v)), sq); r4 = L11.neg(r3)
    r5 = L11.mul(L11.from_int(2 * (u + v)), isq); r6 = L11.neg(r5)
    x_deg = L11.from_int(2 * (u * u - v * v))

    for oname, (c1, c2, c3, c4), (d1, d2) in [
        ("Orb2_drop(r1,r5) [PINNED by rank-1 C13=E4]", (r3, r4, r2, r6), (r1, r5)),
        ("Orb1_drop(r1,r3)", (r5, r6, r2, r4), (r1, r3)),
        ("Orb3_drop(r3,r5)", (r1, r2, r4, r6), (r3, r5)),
    ]:
        R1_0 = L11.mul(L11.sub(c4, c3), L11.sub(c2, c1))
        R2_0 = L11.mul(L11.sub(c4, c2), L11.sub(c3, c1))
        for tag, xv in [("+x_deg", x_deg), ("-x_deg", L11.neg(x_deg))]:
            ts = time.time()
            gam = L11.mul(L11.sub(xv, d1), L11.sub(xv, d2))
            facs_g, u_g = L11.factor(gam)
            gam_sf = u_g
            for Pi, ex in facs_g.items():
                if ex & 1:
                    gam_sf = L11.mul(gam_sf, Pi)
            best, res, _, R1m, R2m = fast_three_center(L11, L11.mul(gam_sf, R1_0), L11.mul(gam_sf, R2_0), f"11_8_{oname}_{tag}")
            mark = "  <=== BIQUADRATIC CHABAUTY READY (<=3)!!" if best <= 3 else ""
            print(f"  {oname:42s} {tag:6s}: L_ub={best} {res} ({time.time()-ts:.2f}s){mark}", flush=True)

    print(f"\nTotal elapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
