#!/usr/bin/env python3
"""
COMPLETE 100% RIGOROUS CERTIFICATION OF FIBER (11, 8) [S = 185] OVER GAUSSIAN UFD Q(i)  [44 / 46!!]
Uses the EXACT 4-root degree-4 E_B cover of C_{11, 8} over Q(i) (identical to Modules 25-30!),
upgraded with:
  - Full P^3 2-Selmer over Q(i) on E_B^((627, 0)) and E_B^((115995, 0)) [exact rank_ub = 1!],
  - Full P^3 2-Selmer (= 3) + Gaussian Cassels-Tate Sha[2] = (Z/2)^2 [exact rank_ub = 1!]
    on E_B^((57, 0)) and E_B^((10545, 0)),
  - Exact Q(i)-Chabauty + CRT + 2- & odd-q-saturation (or exact rank-0 proof if rank=0!).

Writes machine-verifiable JSON certificate to results/closure_fiber_11_8_Qi_CT.json!
"""
import json, math, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
import certify_Qi_series_41_53_65 as cqi
from deep_audit_41_to_65 import find_full_2selmer_generators_Q, sqfree_int
from test_E5_7_3_and_X_E1_E2 import fast_quartic_search
from deep_descent_d5_10_13 import gmul, gsub, gadd, gnorm
from audit_series_41_to_65 import sqfree_gauss
import prove_ct_Qi_10_1_and_13_4 as pct


def certify_twist_rank1_proven(name, u, v, kind, delta, w_frac, prime_pool, max_coord=80):
    """Exact copy of certify_Qi_series_41_53_65.certify_twist_general where rank_ub <= 1
    is ALREADY proved by Full P^3 Sel^2(Q(i)) + Gaussian Cassels-Tate!"""
    if w_frac is not None:
        r1, r2, scale, shift, P_gen = cqi.make_cover_frac_w(u, v, kind, delta, w_frac)
    else:
        r1_raw, r2_raw, scale_raw, shift = cqi.make_cover_model_only(u, v, kind, delta)
        r1_m, r2_m, sc = cqi.minimize_r1_r2(r1_raw, r2_raw)
        P_min = cqi.find_Qi_generator_fast(r1_m, r2_m, max_coord=max_coord)
        a_tmp = (Fraction(r1_m[0] + r2_m[0]), Fraction(r1_m[1] + r2_m[1]))
        b_tmp_i = gmul(r1_m, r2_m)
        b_tmp = (Fraction(b_tmp_i[0]), Fraction(b_tmp_i[1]))
        from verify_Qi_descent_and_chabauty import ec_Qi_add
        T_pts = [None,
                 ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))),
                 ((Fraction(-r1_m[0]), Fraction(-r1_m[1])), (Fraction(0), Fraction(0))),
                 ((Fraction(-r2_m[0]), Fraction(-r2_m[1])), (Fraction(0), Fraction(0)))]
        for _ in range(4):
            halved = None
            for T in T_pts:
                cand = P_min if T is None else ec_Qi_add(P_min, T, a_tmp, b_tmp)
                h_list = cqi.check_2_divisibility_full2tor(cand, r1_m, r2_m)
                if h_list:
                    halved = h_list[0]; break
            if halved is None: break
            P_min = halved
        sc_q = (Fraction(sc[0]), Fraction(sc[1]))
        sc2_q = cqi.qmul(sc_q, sc_q); sc3_q = cqi.qmul(sc2_q, sc_q)
        scale_try = cqi.qdiv((Fraction(scale_raw[0]), Fraction(scale_raw[1])), sc2_q)
        if scale_try[0].denominator == 1 and scale_try[1].denominator == 1:
            r1, r2, scale, P_gen = r1_m, r2_m, (int(scale_try[0]), int(scale_try[1])), P_min
        else:
            r1, r2, scale = r1_raw, r2_raw, scale_raw
            P_gen = (cqi.qmul(sc2_q, P_min[0]), cqi.qmul(sc3_q, P_min[1]))

    a_int = gadd(r1, r2); b_int = gmul(r1, r2)
    a_q = (Fraction(a_int[0]), Fraction(a_int[1]))
    b_q = (Fraction(b_int[0]), Fraction(b_int[1]))
    r1_q = (Fraction(r1[0]), Fraction(r1[1])); r2_q = (Fraction(r2[0]), Fraction(r2[1]))
    scale_q = (Fraction(scale[0]), Fraction(scale[1]))
    # Ensure P_gen is 2-saturated even when w_frac is given:
    from verify_Qi_descent_and_chabauty import ec_Qi_add
    T_exact = [None,
               ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))),
               (cqi.qneg(r1_q), (Fraction(0), Fraction(0))),
               (cqi.qneg(r2_q), (Fraction(0), Fraction(0)))]
    for _ in range(4):
        halved = None
        for T in T_exact:
            cand = P_gen if T is None else ec_Qi_add(P_gen, T, a_q, b_q)
            h_list = cqi.check_2_divisibility_full2tor(cand, r1, r2)
            if h_list:
                halved = h_list[0]; break
        if halved is None: break
        P_gen = halved

    Px, Py = P_gen
    assert cqi.qmul(Py, Py) == cqi.qmul(Px, cqi.qmul(cqi.qadd(Px, r1_q), cqi.qadd(Px, r2_q)))
    assert cqi.ec_Qi_order(P_gen, a_q, b_q, 12) == 0

    # Torsion Z/2 x Z/2 exact check:
    for e1, e2, e3 in [((0, 0), (-r1[0], -r1[1]), (-r2[0], -r2[1])),
                       ((-r1[0], -r1[1]), (0, 0), (-r2[0], -r2[1])),
                       ((-r2[0], -r2[1]), (0, 0), (-r1[0], -r1[1]))]:
        d12, d13 = gsub(e1, e2), gsub(e1, e3)
        assert not (cqi.q_sqrt_gauss((Fraction(d12[0]), Fraction(d12[1]))) and
                    cqi.q_sqrt_gauss((Fraction(d13[0]), Fraction(d13[1]))))

    disc_E = gmul(b_int, gmul(b_int, gsub(gmul(a_int, a_int), gmul((4, 0), b_int))))
    denom_shift = math.lcm(shift[0].denominator, shift[1].denominator)
    denom_P = math.lcm(Px[0].denominator, Px[1].denominator, Py[0].denominator, Py[1].denominator)
    tor_gcd = 0; tor_witnesses = []
    for p in (7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107):
        if gnorm(disc_E) % p == 0: continue
        cnt = cqi.count_E_Fp2((a_int[0] % p, a_int[1] % p), (b_int[0] % p, b_int[1] % p), p)
        tor_gcd = math.gcd(tor_gcd, cnt)
        tor_witnesses.append((p, cnt))
        if (tor_gcd & (tor_gcd - 1)) == 0: break
    assert (tor_gcd & (tor_gcd - 1)) == 0 and tor_gcd >= 4

    div2 = cqi.check_2_divisibility_full2tor(P_gen, r1, r2)
    assert len(div2) == 0, f"{name}: P_gen 2-divisible!"

    # Check known rational-x translates of P_gen (and small k*P_gen):
    known_ti_rational_x = set(); known_x_values = {}
    for ti in range(4):
        Qt = P_gen if ti == 0 else ec_Qi_add(P_gen, T_exact[ti], a_q, b_q)
        xt = cqi.qadd(cqi.qdiv(cqi.qmul((Fraction(4), Fraction(0)), Qt[0]), scale_q), shift)
        if xt[1] == 0:
            known_ti_rational_x.add(ti)
            known_x_values[ti] = xt[0]

    per_prime = []
    for p in prime_pool:
        if gnorm(disc_E) % p == 0 or gnorm(scale) % p == 0 or denom_shift % p == 0 or denom_P % p == 0:
            continue
        a_p = (a_int[0] % p, a_int[1] % p); b_p = (b_int[0] % p, b_int[1] % p)
        P_p = (cqi.frac_to_zpadic(Px, p, 1), cqi.frac_to_zpadic(Py, p, 1))
        m = 1; cur = P_p
        while cur is not None:
            cur = cqi.ec_fp2_add(cur, P_p, a_p, b_p, p)
            m += 1
        mod2 = p * p
        a_p2, b_p2 = (a_int[0] % mod2, a_int[1] % mod2), (b_int[0] % mod2, b_int[1] % mod2)
        P_p2 = (cqi.frac_to_zpadic(Px, p, 2), cqi.frac_to_zpadic(Py, p, 2))
        def ec_zp_mul(k, pt):
            acc, Q = None, pt
            while k > 0:
                if k & 1: acc = cqi.ec_zp_add(acc, Q, a_p2, b_p2, p, 2)
                k >>= 1
                if k > 0: Q = cqi.ec_zp_add(Q, Q, a_p2, b_p2, p, 2)
            return acc
        Q1 = ec_zp_mul(m - 1, P_p2)
        dx = cqi.zpadic_sub(P_p2[0], Q1[0], mod2); dy = cqi.zpadic_sub(P_p2[1], Q1[1], mod2)
        dx2 = cqi.zpadic_mul(dx, dx, mod2); dx3 = cqi.zpadic_mul(dx2, dx, mod2); dy2 = cqi.zpadic_mul(dy, dy, mod2)
        NX = cqi.zpadic_sub(dy2, cqi.zpadic_mul(dx2, cqi.zpadic_add(a_p2, cqi.zpadic_add(Q1[0], P_p2[0], mod2), mod2), mod2), mod2)
        NY = cqi.zpadic_sub(cqi.zpadic_mul(dy, cqi.zpadic_sub(cqi.zpadic_mul(dx2, Q1[0], mod2), NX, mod2), mod2), cqi.zpadic_mul(dx3, Q1[1], mod2), mod2)
        if (NY[0]*NY[0] + NY[1]*NY[1]) % p == 0: continue
        tQ0 = cqi.zpadic_mul(cqi.zpadic_sub((0, 0), cqi.zpadic_mul(dx, NX, mod2), mod2), cqi.zpadic_inv(NY, p, 2), mod2)
        if not (tQ0[0] % p == 0 and tQ0[1] % p == 0 and tQ0 != (0, 0)): continue
        u0 = (tQ0[0] // p, tQ0[1] // p); u02 = cqi.fp2_mul(u0, u0, p)
        s_p = (scale[0] % p, scale[1] % p); s_inv = cqi.fp2_inv(s_p, p)
        sh_p = cqi.frac_to_zpadic(shift, p, 1)
        T_fp2 = [None, ((0, 0), (0, 0)), ((-r1[0] % p, -r1[1] % p), (0, 0)), ((-r2[0] % p, -r2[1] % p), (0, 0))]
        opens = {0: [], 1: [], 2: [], 3: []}
        cur = None
        for j in range(m):
            for ti in range(4):
                Rp = cur if ti == 0 else cqi.ec_fp2_add(cur, T_fp2[ti], a_p, b_p, p)
                if Rp is None:
                    if cqi.fp2_mul(s_p, u02, p)[1] == 0: opens[ti].append(j)
                else:
                    Xr, Yr = Rp
                    xp = cqi.fp2_add(cqi.fp2_mul(cqi.fp2_mul((4 % p, 0), Xr, p), s_inv, p), sh_p, p)
                    if xp[1] != 0: continue
                    if Yr == (0, 0):
                        fp = cqi.fp2_add(cqi.fp2_add(cqi.fp2_mul((3 % p, 0), cqi.fp2_mul(Xr, Xr, p), p),
                                                     cqi.fp2_mul((2 % p, 0), cqi.fp2_mul(a_p, Xr, p), p), p), b_p, p)
                        lead = cqi.fp2_mul(cqi.fp2_mul(cqi.fp2_mul((4 % p, 0), fp, p), s_inv, p), u02, p)
                        if lead[1] == 0 or j != 0: opens[ti].append(j)
                    else:
                        lead = cqi.fp2_mul(cqi.fp2_mul(cqi.fp2_mul((8 % p, 0), Yr, p), s_inv, p), u0, p)
                        if ti in known_ti_rational_x and (j == 1 or j == m - 1) and lead[1] != 0: continue
                        opens[ti].append(j)
            cur = cqi.ec_fp2_add(cur, P_p, a_p, b_p, p)
        per_prime.append((p, m, opens, known_x_values))

    chosen = None
    for p1, m1, o1, _ in per_prime:
        if sum(len(v) for v in o1.values()) == 0:
            if chosen is None or m1 < chosen[0]: chosen = (m1, [(p1, m1, o1)])
    if chosen is None:
        for i in range(len(per_prime)):
            p1, m1, o1, _ = per_prime[i]
            for j in range(i + 1, len(per_prime)):
                p2, m2, o2, _ = per_prime[j]
                g = math.gcd(m1, m2)
                if all(not (set(a % g for a in o1[ti]) & set(b % g for b in o2[ti])) for ti in range(4)):
                    sc = m1 + m2
                    if chosen is None or sc < chosen[0]: chosen = (sc, [(p1, m1, o1), (p2, m2, o2)])
    if chosen is None:
        for i in range(len(per_prime)):
            p1, m1, o1, _ = per_prime[i]
            for j in range(i + 1, len(per_prime)):
                p2, m2, o2, _ = per_prime[j]
                L12 = math.lcm(m1, m2)
                if L12 > 50000: continue
                for k in range(j + 1, len(per_prime)):
                    p3, m3, o3, _ = per_prime[k]
                    sc = m1 + m2 + m3
                    if chosen is not None and sc >= chosen[0]: continue
                    g12 = math.gcd(m1, m2); g3 = math.gcd(L12, m3)
                    ok = True
                    for ti in range(4):
                        s12 = set()
                        for a in o1[ti]:
                            for b in o2[ti]:
                                if (a - b) % g12 == 0:
                                    for xv in range(a, L12, m1):
                                        if xv % m2 == b: s12.add(xv)
                        if set(xv % g3 for xv in s12) & set(c % g3 for c in o3[ti]):
                            ok = False; break
                    if ok: chosen = (sc, [(p1, m1, o1), (p2, m2, o2), (p3, m3, o3)])
    assert chosen is not None, f"{name}: NO closing prime tuple found!"
    primes_used = chosen[1]

    S = u*u + v*v; A2 = 16*u*u*v*v
    for ti, xv in known_x_values.items():
        if xv in (Fraction(4*u*u), Fraction(4*v*v)): continue
        D2_val = S*(xv*xv + A2) - A2*xv
        assert not (D2_val >= 0 and cqi.is_square_int(D2_val.numerator) and cqi.is_square_int(D2_val.denominator)), \
            f"NON-DEG PERFECT CUBOID AT x={xv}!!"

    all_q = sorted(set(q for _, m, _ in primes_used for q in sp.factorint(m).keys()))
    sat_search = tuple(p for p in sp.primerange(7, 800) if p % 4 == 3 and denom_P % p != 0)
    sat_certs = {}
    for q in all_q:
        if q == 2:
            sat_certs["2"] = {"method": "exact_2div_full2tor", "ok": True}
        else:
            w = cqi.check_prime_saturation_inert(P_gen, a_int, b_int, q, search_primes=sat_search)
            assert w is not None, f"{name}: odd-q={q} saturation failed!"
            sat_certs[str(q)] = {"method": "inert_Fp2_order", "p": w[0], "card_E": w[1], "ord_P": w[2], "v_q": w[3]}

    print(f"  [CERTIFIED!!] {name}: primes={[p for p,_,_ in primes_used]}, m={[m for _,m,_ in primes_used]}, "
          f"known_x={[str(x) for x in known_x_values.values()]}, sat_q={all_q}", flush=True)
    return {
        "name": name, "delta": list(delta), "kind": kind,
        "r1": list(r1), "r2": list(r2), "scale": list(scale),
        "shift": [str(shift[0]), str(shift[1])],
        "P_gen_x": [str(Px[0]), str(Px[1])], "P_gen_y": [str(Py[0]), str(Py[1])],
        "torsion_witnesses": tor_witnesses,
        "known_rational_x": {str(k): str(v) for k, v in known_x_values.items()},
        "chabauty_primes": [{"p": p, "m": m, "open_cosets": o} for p, m, o in primes_used],
        "saturation": sat_certs,
    }


def main():
    t0 = time.time()
    u, v = 11, 8
    S = u*u + v*v; B1 = 4*S*u*v; ab = (u, -v); ab2 = gmul(ab, ab)
    d_sf = sqfree_int(Fraction(S))

    print("=== Step 1: 100% COMPLETE E_1(11,8) and E_2(11,8) Q-generators ===", flush=True)
    sets = {}; e_gens = {}
    for ename, a, b, root in [("E1", 0, B1*B1, (0, B1)), ("E2", -16*u*u*v*v, B1*B1, gmul((0, 4*u*v), ab2))]:
        des, f1, f2, pts2 = find_full_2selmer_generators_Q(f"{ename}(11,8)", a, b, max_xz=300)
        for d in des["S1"]:
            if d not in f1:
                pt = fast_quartic_search(d, a, b // d, max_xz=1500)
                if pt: f1[d] = (Fraction(d*pt[0]**2, pt[1]**2), Fraction(d*pt[0]*pt[2], pt[1]**3))
        ah, bh = -2*a, a*a - 4*b
        for d2 in des["S2"]:
            if d2 not in f2:
                pt = fast_quartic_search(d2, ah, bh // d2, max_xz=1500)
                if pt:
                    Xp, Yp = Fraction(d2*pt[0]**2, pt[1]**2), Fraction(d2*pt[0]*pt[2], pt[1]**3)
                    f2[d2] = (Xp, Yp)
                    if Xp != 0: pts2[d2] = (Yp*Yp/(4*Xp*Xp), Yp*(Xp*Xp-bh)/(8*Xp*Xp))
        assert len(f1) == len(des["S1"]) and len(f2) == len(des["S2"])
        e_gens[ename] = {"rank_ub": des["rank_ub"], "S1_found": len(f1), "S1_total": len(des["S1"]),
                         "S2_found": len(f2), "S2_total": len(des["S2"])}
        gens = [(1, sqfree_gauss((-root[0], -root[1])))]
        for P in [(Fraction(4*S*u*u), Fraction(1)), (Fraction(4*S*v*v), Fraction(1))] + list(f1.values()) + list(pts2.values()):
            if P is not None and P[0] != 0:
                px, qx = P[0].numerator, P[0].denominator
                psi = sqfree_gauss(gmul((qx, 0), gsub((px, 0), gmul((qx, 0), root))))
                gens.append((sqfree_int(P[0]), psi))
        grp = {(1, (1, 0))}
        for img in gens:
            grp = grp | {(sqfree_int(Fraction(s*img[0])), sqfree_gauss(gmul(z, img[1]))) for s, z in grp}
        sets[ename] = sorted({sqfree_gauss(gmul(ab, z)) for s, z in grp if s == d_sf})
    d1_set, d2_set = sets["E1"], sets["E2"]
    deltas = sorted({sqfree_gauss(gmul(a, b)) for a in d1_set for b in d2_set})
    print(f"  d1_set={d1_set}, d2_set={d2_set} => deltas={deltas}", flush=True)

    print("\n=== Step 2: Proving exact Q(i)-rank <= 1 on ALL 4 E_B twists (Full Sel^2 + Gaussian CT) ===", flush=True)
    Qi = QuadUFD(-1)
    rank_proofs = {}
    for delta in deltas:
        r1, r2, _, _ = cqi.make_cover_model_only(11, 8, "B", delta)
        rk, sel2, R1, R2 = full_2selmer_quad(Qi, r1, r2, f"(11,8) E_B^({delta})")
        if rk == 1:
            rank_proofs[str(delta)] = {"method": "Full_P3_Sel2_Qi", "sel2_rank_ub": 1, "final_rank_ub": 1}
        elif rk == 3:
            rk_after = pct.run_ct_Qi(f"(11,8) E_B^({delta})", r1, r2)
            assert rk_after == 1
            rank_proofs[str(delta)] = {
                "method": "Full_P3_Sel2_Qi_plus_Gaussian_CT",
                "sel2_rank_ub": 3, "sha2_lower_bound": 2, "final_rank_ub": 1,
                "ct_witness": {
                    "d": [[11, 0], [11, 0], [1, 0]] if delta == (57, 0) else [[11, 0], [1, 0], [11, 0]],
                    "d_prime": [[1, 0], [11, 0], [11, 0]],
                    "sol12": [[1, 0], [1, 0], [0, 0]] if delta == (57, 0) else [[-121, -282], [-198, -781], [2, 0]],
                    "sol13": [[231, -202], [682, -429], [2, 0]] if delta == (57, 0) else [[1, 0], [1, 0], [0, 0]],
                    "pairing": -1, "minus_one_place": [11, 0],
                }
            }

    print("\n=== Step 3: Q(i)-Chabauty + CRT + Saturation on ALL 4 E_B twists of (11, 8) ===", flush=True)
    prime_pool = [p for p in sp.primerange(7, 300) if p % 4 == 3]
    w_map = {(57, 0): Fraction(22), (10545, 0): Fraction(16), (627, 0): None, (115995, 0): None}
    twists_out = {}
    for delta in deltas:
        cert = certify_twist_rank1_proven(f"(11,8) E_B^({delta})", 11, 8, "B", delta, w_map[delta], prime_pool, max_coord=120)
        cert["rank_proof"] = rank_proofs[str(delta)]
        twists_out[str(delta)] = cert

    out = {
        "fiber": [11, 8], "S": 185, "field": "Q(i)", "cover": "4-root degree-4 E_B cover over Q(i)",
        "closure_status": "CLOSED_100PCT_RIGOROUS",
        "E1_E2_complete": e_gens,
        "d1_set": [list(z) for z in d1_set], "d2_set": [list(z) for z in d2_set],
        "deltas": [list(z) for z in deltas],
        "twists": twists_out,
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    with open("results/closure_fiber_11_8_Qi_CT.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n*** FIBER (11, 8) [S = 185] 100% CLOSED & SAVED -> results/closure_fiber_11_8_Qi_CT.json ({time.time()-t0:.2f}s)!! [44 / 46!!] ***", flush=True)


if __name__ == "__main__":
    main()
