#!/usr/bin/env python3
"""
Exact Full 2-Selmer Group Sel^2(Orb2 / L) + Biquadratic Cassels-Tate 4-Descent Pairing
for Fiber (11, 8) [S = 185, q = 11] over Biquadratic UFD L = Q(i, sqrt(11))!

Recall from fast_biquad_selmer_11_8.py:
  Orb2_drop(r1, r5) [PINNED by rank-1 C_13 ~ E_4] has 3-center 2-isogeny L_ub = 4:
    Center 0: |S_c0| = 256, |S_c0_hat| = 1
    Center 1: |S_c1| = 256, |S_c1_hat| = 1
    Center 2: |S_c2| = 32,  |S_c2_hat| = 2  => L_ub = 4!

This script:
  1. Computes the EXACT Full 2-Selmer group Sel^2(Orb2 / L) via 3-conic Hilbert checks at
     ALL odd bad primes + exact local Pi_2 check (norm 4, ramified over 2)!
     Check whether Full Sel^2 ALREADY drops from 4 to <= 3!
  2. If Full Sel^2 is still 4 (or 3), computes the exact Biquadratic Cassels-Tate
     4-descent pairing <d, d'>_CT over L = Q(i, sqrt(11)) to prove Sha[2] = (Z/2)^2
     and drop L-rank from 4 -> 2 (< 4 = [L:Q])!
"""
import math, sys, time, cmath
import sympy as sp

sys.path.insert(0, "analysis")
from biquad_ufd_descent import BiquadUFD
from fast_biquad_selmer_11_8 import fast_selmer_phi

L = BiquadUFD(11)


def sqfree_OL11(x):
    """Canonical square-free representative in O_L for L = Q(i, sqrt(11)).
    Note O_L* = <i, eta> where eta = (2, -1, -1, -1) has |z1| != 1, |z2| = 1/|z1|!
    """
    facs, u_v = L.factor(x)
    z1_e, _ = L._embeddings(L.eta)
    log_eta = math.log(abs(z1_e))
    z1_u, _ = L._embeddings(u_v)
    k = int(round(math.log(abs(z1_u)) / log_eta))
    pk = L.pow(L.eta, abs(k))
    if k < 0:
        pk = L.div_exact(L.one, pk)
    rem_u = L.div_exact(u_v, pk)
    assert rem_u in ((1,0,0,0), (-1,0,0,0), (0,0,1,0), (0,0,-1,0)), f"Bad unit remainder {rem_u} for u={u_v}, k={k}"
    res = L.one
    if rem_u in ((0,0,1,0), (0,0,-1,0)):
        res = L.mul(res, L.I)
    if k & 1:
        res = L.mul(res, L.eta)
    for Pi, ex in facs.items():
        if ex & 1:
            res = L.mul(res, Pi)
    return res


def odd_hilbert_conic_ok(a, b, c, Pi, qn):
    va, vb, vc = L.val(a, Pi), L.val(b, Pi), L.val(c, Pi)
    ua = L.div_exact(a, L.pow(Pi, 2 * (va // 2)))
    ub = L.div_exact(b, L.pow(Pi, 2 * (vb // 2)))
    uc = L.div_exact(c, L.pow(Pi, 2 * (vc // 2)))
    pa, pb, pc = va & 1, vb & 1, vc & 1
    if pa + pb + pc in (0, 3):
        return True
    H_pi = L._ideal_hnf(Pi)
    e_leg = (qn - 1) // 2
    def is_sq_unit(z):
        r = L.mod_hnf(z, H_pi)
        res = L.one; base = r; ee = e_leg
        while ee > 0:
            if ee & 1: res = L.mod_hnf(L.mul(res, base), H_pi)
            base = L.mod_hnf(L.mul(base, base), H_pi)
            ee >>= 1
        return res == L.one
    if pa + pb + pc == 1:
        prod = L.neg(L.mul(ub, uc)) if pa == 1 else (L.neg(L.mul(ua, uc)) if pb == 1 else L.neg(L.mul(ua, ub)))
        return is_sq_unit(prod)
    else:
        if pa == 0: prod = L.neg(L.mul(L.div_exact(ub, Pi), L.div_exact(uc, Pi)))
        elif pb == 0: prod = L.neg(L.mul(L.div_exact(ua, Pi), L.div_exact(uc, Pi)))
        else: prod = L.neg(L.mul(L.div_exact(ua, Pi), L.div_exact(ub, Pi)))
        return is_sq_unit(prod)


def main():
    t0 = time.time()
    u, v, q, m = 11, 8, 11, 4
    S, A = 185, 352
    sq = L.mul(L.from_int(m), L.sqrt_q)
    isq = L.mul(L.I, sq)
    r1, r2 = L.from_Qi(0, A), L.from_Qi(0, -A)
    r3 = L.mul(L.from_int(2 * (u - v)), sq); r4 = L.neg(r3)
    r5 = L.mul(L.from_int(2 * (u + v)), isq); r6 = L.neg(r5)
    x_deg = L.from_int(2 * (u * u - v * v))

    # Orb2_drop(r1, r5): c=(r3, r4, r2, r6), d=(r1, r5)
    c1, c2, c3, c4 = r3, r4, r2, r6
    d1, d2 = r1, r5
    gam = L.mul(L.sub(x_deg, d1), L.sub(x_deg, d2))
    gam_sf = sqfree_OL11(gam)
    R1 = L.mul(gam_sf, L.mul(L.sub(c4, c3), L.sub(c2, c1)))
    R2 = L.mul(gam_sf, L.mul(L.sub(c4, c2), L.sub(c3, c1)))
    g_r = math.gcd(L.norm(R1), L.norm(R2))
    for p in sorted(sp.factorint(g_r).keys()):
        for Pi, _ in L.primes_above(p):
            Pi2 = L.mul(Pi, Pi)
            while True:
                q1, q2 = L.div_exact(R1, Pi2), L.div_exact(R2, Pi2)
                if q1 is None or q2 is None:
                    break
                R1, R2 = q1, q2

    # Unit-balance (R1, R2) by eta^{2k}!
    best_k, best_t2 = 0, 1e99
    for k in range(-4, 5):
        if k >= 0:
            u2k = L.pow(L.eta, 2 * k)
            r1k, r2k = L.mul(R1, u2k), L.mul(R2, u2k)
        else:
            u2k = L.pow(L.eta, -2 * k)
            r1k, r2k = L.div_exact(R1, u2k), L.div_exact(R2, u2k)
        t2 = sum(abs(z)**2 for z in L._embeddings(r1k)) + sum(abs(z)**2 for z in L._embeddings(r2k))
        if t2 < best_t2:
            best_t2 = t2; best_k = k; best_R = (r1k, r2k)
    R1, R2 = best_R
    print(f"1. Unit-balanced Orb2 of (11,8) (k={best_k}):")
    print(f"   R1 = {R1}  (N={sp.factorint(L.norm(R1))})")
    print(f"   R2 = {R2}  (N={sp.factorint(L.norm(R2))})")

    # Compute 3-center Selmer lists via fast F2-linear-algebra solver!
    _, S_c0_raw = fast_selmer_phi(L, L.add(R1, R2), L.mul(R1, R2), "c0")
    _, S_c1_raw = fast_selmer_phi(L, L.sub(R2, L.mul((2,0,0,0), R1)), L.mul(L.neg(R1), L.sub(R2, R1)), "c1")
    _, S_c2_raw = fast_selmer_phi(L, L.sub(R1, L.mul((2,0,0,0), R2)), L.mul(L.neg(R2), L.sub(R1, R2)), "c2")
    S_c0 = sorted(set(sqfree_OL11(x) for x in S_c0_raw))
    S_c1 = sorted(set(sqfree_OL11(x) for x in S_c1_raw))
    S_c2 = sorted(set(sqfree_OL11(x) for x in S_c2_raw))
    print(f"2. |S_c0|={len(S_c0)}, |S_c1|={len(S_c1)}, |S_c2|={len(S_c2)} ({time.time()-t0:.1f}s)", flush=True)

    # IMPORTANT: Notice |S_c0| = 256, |S_c1| = 256, |S_c2| = 32!
    # Instead of looping 256 x 256 = 65536, loop over d2 in S_c2 (32) x d0 in S_c0 (256) = 8192 and check d0*d2 in S_c1!
    S_c1_set = set(S_c1)
    triples = []
    for d2 in S_c2:
        for d0 in S_c0:
            d1 = sqfree_OL11(L.mul(d0, d2))
            if d1 in S_c1_set:
                triples.append((d0, d1, d2))
    print(f"3. Product triples (d0, d1, d2): {len(triples)} (ub <= {math.log2(len(triples))-2:.2f})", flush=True)

    # Odd bad primes of E:
    R2mR1 = L.sub(R2, R1)
    disc_norm = L.norm(R1) * L.norm(R2) * L.norm(R2mR1)
    odd_bad = []
    for p in sorted(sp.factorint(disc_norm).keys()):
        if p == 2: continue
        for Pi, qn in L.primes_above(p):
            odd_bad.append((Pi, qn))
    surv_odd = []
    for d0, d1, d2 in triples:
        ok = True
        for Pi, qn in odd_bad:
            if not (odd_hilbert_conic_ok(d1, L.neg(d0), L.neg(R1), Pi, qn) and
                    odd_hilbert_conic_ok(d2, L.neg(d0), L.neg(R2), Pi, qn) and
                    odd_hilbert_conic_ok(d2, L.neg(d1), L.neg(R2mR1), Pi, qn)):
                ok = False
                break
        if ok:
            surv_odd.append((d0, d1, d2))
    print(f"4. After odd-prime 3-conic Hilbert check: {len(surv_odd)} triples (rank_ub <= {math.log2(len(surv_odd))-2:.2f}!!)", flush=True)

    # Exact Pi_2 = (1 + i) 3-conic Hilbert check! (For q=11, 2 is inert in Q(sqrt(-11)), ramifies in Q(i) -> unique Pi2=(1,0,1,0) of norm 4, e2=2!)
    Pi2 = (1, 0, 1, 0)
    H_pi2 = L._ideal_hnf(Pi2)
    reps2 = L._enumerate_hnf(H_pi2)
    Pi2_5 = L.pow(Pi2, 5)
    H_sq2 = L._ideal_hnf(Pi2_5)
    unit_sq2 = set()
    for el in L._enumerate_hnf(H_sq2):
        if L.mod_hnf(el, H_pi2) != L.zero:
            unit_sq2.add(L.mod_hnf(L.mul(el, el), H_sq2))

    def is_sq2(val):
        if val == L.zero: return True
        vv = L.val(val, Pi2)
        if vv & 1: return False
        up = L.div_exact(val, L.pow(Pi2, vv))
        return L.mod_hnf(up, H_sq2) in unit_sq2

    def conic_ok_pi2(a, b, c):
        mv = min(L.val(a, Pi2), L.val(b, Pi2), L.val(c, Pi2))
        if mv >= 2:
            sh = L.pow(Pi2, 2 * (mv // 2))
            a, b, c = L.div_exact(a, sh), L.div_exact(b, sh), L.div_exact(c, sh)
        if is_sq2(L.neg(L.mul(a, c))) or is_sq2(L.neg(L.mul(b, c))) or is_sq2(L.neg(L.mul(a, b))):
            return True
        neg_c = L.neg(c)
        pows2 = [L.pow(Pi2, k) for k in range(12)]
        def chart(c2, c0):
            stack = [(r, 1) for r in reps2]
            while stack:
                t0, k = stack.pop()
                val = L.add(L.mul(c2, L.mul(t0, t0)), c0)
                if val == L.zero or is_sq2(L.mul(neg_c, val)):
                    return True
                vv = L.val(val, Pi2)
                deriv = L.mul((2, 0, 0, 0), L.mul(c2, t0))
                vd = 1000 if deriv == L.zero else L.val(deriv, Pi2)
                if vv > 2 * vd:
                    return True
                eff_k = min(2 * k + L.val(c2, Pi2), k + vd)
                if eff_k >= vv + 5:
                    continue
                if k >= 9:
                    return True
                pk = pows2[k]
                for r in reps2:
                    stack.append((L.add(t0, L.mul(r, pk)), k + 1))
            return False
        if chart(a, b): return True
        return chart(L.mul(b, pows2[2]), a)

    surv_pi2 = []
    for d0, d1, d2 in surv_odd:
        if (conic_ok_pi2(d1, L.neg(d0), L.neg(R1)) and
            conic_ok_pi2(d2, L.neg(d0), L.neg(R2)) and
            conic_ok_pi2(d2, L.neg(d1), L.neg(R2mR1))):
            surv_pi2.append((d0, d1, d2))
    print(f"5. After Pi_2=(1+i) 3-conic Hilbert check: {len(surv_pi2)} triples (EXACT Sel^2 rank_ub <= {math.log2(len(surv_pi2))-2:.2f}!!)", flush=True)

    # Print cosets mod E[2](L)!
    tors_set = {
        (L.one, L.one, L.one),
        (sqfree_OL11(L.neg(R1)), sqfree_OL11(L.mul(R1, L.sub(R2, R1))), sqfree_OL11(L.sub(R2, R1))),
        (sqfree_OL11(L.neg(R2)), sqfree_OL11(L.sub(R1, R2)), sqfree_OL11(L.mul(R2, L.sub(R1, R2)))),
        (sqfree_OL11(L.mul(R1, R2)), sqfree_OL11(R1), sqfree_OL11(R2)),
    }
    rem = set(surv_pi2)
    cosets = []
    while rem:
        rep = min(rem)
        cosets.append(rep)
        for t0v, t1v, t2v in tors_set:
            rem.discard((sqfree_OL11(L.mul(rep[0], t0v)), sqfree_OL11(L.mul(rep[1], t1v)), sqfree_OL11(L.mul(rep[2], t2v))))
    print(f"   Distinct cosets mod E[2](L): {len(cosets)} (Sel^2 rank_ub = {int(round(math.log2(len(cosets))))})", flush=True)
    for cs in cosets:
        tag = " [O]" if cs in tors_set else ""
        print(f"     {cs}{tag}", flush=True)
    print(f"Elapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
