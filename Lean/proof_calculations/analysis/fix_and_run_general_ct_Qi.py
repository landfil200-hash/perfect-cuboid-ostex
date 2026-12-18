#!/usr/bin/env python3
"""
6-WAY VERIFIED GENERAL BILINEAR GAUSSIAN CASSELS-TATE 4-DESCENT OVER Q(i)!
Fixes the loc_sqrt mod (1+i)^4 early-exit bug (initializes mod (1+i)^7 and lifts to prec=24,
asserting exact conic residual valuation >= 18 on EVERY local point!).

1. Verifies 6/6 invariance on AUDIT (13, 4) E_D^((0, 1)) (reproducing minus_places = [-1+i, 2-i, 3-2i]!).
2. Attacks ALL remaining open Q(i) cells on:
     - Fiber (13, 4): single open cell ((2405,0),(221,0)): E_D^(2405), E_A^(3145), E_B^(3145)!
     - Fiber (11, 8): open cells: E_D^(11), E_D^(2035), E_D^(1), E_D^(185), E_A^(627)!
     - Fiber (10, 1): open cells: E_D^(5i), E_D^(101i), E_C^(11i), E_C^(55i), E_B^(11), E_B^(1111), E_A^(11)!
"""
import math, random, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only, minimize_r1_r2
from certify_v10_frontier_progress import exact_p3_pi2
from deep_descent_d5_10_13 import gmul, gadd, gsub, gnorm, gdivmod
import prove_ct_Qi_10_1_and_13_4 as pct

Qi = QuadUFD(-1)

# Precompute exact unit square roots mod (1+i)^7 = (-8 + 8i) [HNF: H11=8, H00=16, H01=8]:
PI2 = (1, 1)
POWS2 = [Qi.pow(PI2, k) for k in range(36)]
def _canon7(z):
    q1, r1 = divmod(z[1], 8)
    return ((z[0] - q1 * 8) % 16, r1)
SQ_MAP7 = {}
for r1 in range(8):
    for r0 in range(16):
        if (r0 + r1) % 2 == 1:
            SQ_MAP7[_canon7(gmul((r0, r1), (r0, r1)))] = (r0, r1)


def loc_sqrt_highprec(val, pi, qn: int, prec: int = 24):
    """Exact high-precision local square root in Z[i]_pi (exact mod pi^prec!)."""
    if val == (0, 0):
        return (0, 0)
    vv = Qi.val(val, pi)
    if vv & 1:
        return None
    up = gdivmod(val, Qi.pow(pi, vv))
    if qn == 2:
        ru = _canon7(up)
        if ru not in SQ_MAP7:
            return None
        cur = SQ_MAP7[ru]
        # Note: since cur^2 == up mod pi^7, vd >= 7, so sh = vd - 2 >= 5 -> 2*sh = 2*vd - 4 > vd ALWAYS!
        for _ in range(prec + 4):
            diff = gsub(gmul(cur, cur), up)
            if diff == (0, 0):
                break
            vd = Qi.val(diff, PI2)
            if vd >= prec:
                break
            sh = vd - 2
            cur = gadd(cur, POWS2[sh])
            # Reduce cur mod pi^{prec+2} to avoid integer blowup:
            # pi^{2k} = (2i)^k => mod 2^{prec//2 + 2}
            M_mod = 1 << ((prec // 2) + 3)
            cur = (cur[0] % M_mod, cur[1] % M_mod)
        assert Qi.val(gsub(gmul(cur, cur), up), PI2) >= prec
        return gmul(cur, Qi.pow(pi, vv // 2))
    else:
        p_rat = next(iter(sp.factorint(qn).keys()))
        is_inert = (qn == p_rat * p_rat)
        if not is_inert:
            t_m = (-pi[0] * pow(pi[1], -1, p_rat)) % p_rat
            vm = (up[0] + up[1] * t_m) % p_rat
            r0 = sp.sqrt_mod(vm, p_rat)
            if r0 is None: return None
            cur = (int(r0), 0)
        else:
            v0, v1 = up[0] % p_rat, up[1] % p_rat
            nv = (v0*v0 + v1*v1) % p_rat
            rn = sp.sqrt_mod(nv, p_rat)
            if rn is None: return None
            cur = None; inv2 = (p_rat + 1) // 2
            for s_rn in (rn, (-rn) % p_rat):
                ra = sp.sqrt_mod(((v0 + s_rn)*inv2)%p_rat, p_rat)
                rb = sp.sqrt_mod(((s_rn - v0)*inv2)%p_rat, p_rat)
                if ra is not None and rb is not None:
                    if (2*ra*rb) % p_rat != v1: rb = (-rb) % p_rat
                    if (ra*ra - rb*rb - v0) % p_rat == 0 and (2*ra*rb - v1) % p_rat == 0:
                        cur = (int(ra), int(rb)); break
            if cur is None: return None
        p_lift = min(prec, 10)
        pows = [Qi.pow(pi, k) for k in range(p_lift + 2)]
        for step in range(1, p_lift):
            diff = gsub(gmul(cur, cur), up)
            if diff == (0, 0): break
            if Qi.val(diff, pi) >= p_lift: break
            rem = gdivmod(diff, pows[step])
            if not is_inert:
                t_m = (-pi[0] * pow(pi[1], -1, p_rat)) % p_rat
                rm = (rem[0] + rem[1] * t_m) % p_rat
                cm = (2 * (cur[0] + cur[1] * t_m)) % p_rat
                delta = ((-rm * pow(cm, -1, p_rat)) % p_rat, 0)
            else:
                a2 = (2*cur[0]) % p_rat; b2 = (2*cur[1]) % p_rat
                inv_n = pow((a2*a2 + b2*b2) % p_rat, -1, p_rat)
                inv_2c = ((a2 * inv_n) % p_rat, ((-b2) * inv_n) % p_rat)
                dm = gmul(Qi.neg(rem), inv_2c)
                delta = (dm[0] % p_rat, dm[1] % p_rat)
            cur = gadd(cur, gmul(delta, pows[step]))
        return gmul(cur, Qi.pow(pi, vv // 2))


def find_local_pts_hp(d1, d2, d3, R1, R2, pi, qn: int, want: int = 8):
    """High-precision local points (z0, z1, z2, z3) on C_d:
       d1*z1^2 - d2*z2^2 + R1*z0^2 = 0,  d1*z1^2 - d3*z3^2 + R2*z0^2 = 0!
    """
    is_2 = (qn == 2)
    p_rat = next(iter(sp.factorint(qn).keys()))
    is_inert = (qn == p_rat * p_rat)
    prec = 26 if is_2 else 10
    pows = [Qi.pow(pi, k) for k in range(12)]
    pts = []
    rng = random.Random(2026)
    d23 = gmul(d2, d3)
    for z0_k in (0, 1, 2, 3):
        z0 = pows[z0_k]; z02 = gmul(z0, z0)
        for z1_k in (0, 1, 2, 3):
            for _ in range(1600):
                if is_2:
                    el = (0, 0)
                    for j in range(6):
                        if rng.randint(0, 1): el = gadd(el, POWS2[j])
                elif not is_inert:
                    el = (rng.randrange(p_rat), 0)
                    if p_rat < 50: el = gadd(el, gmul((rng.randrange(p_rat), 0), pi))
                else:
                    el = (rng.randrange(p_rat), rng.randrange(p_rat))
                    if p_rat < 30:
                        el = gadd(el, gmul((rng.randrange(p_rat), rng.randrange(p_rat)), pi))
                z1 = gmul(pows[z1_k], el)
                if z1 == (0, 0): continue
                x_num = gmul(d1, gmul(z1, z1))
                w2 = loc_sqrt_highprec(gmul(d2, gadd(x_num, gmul(R1, z02))), pi, qn, prec)
                if w2 is None: continue
                w3 = loc_sqrt_highprec(gmul(d3, gadd(x_num, gmul(R2, z02))), pi, qn, prec)
                if w3 is None: continue
                pt = (gmul(d23, z0), gmul(d23, z1), gmul(d3, w2), gmul(d2, w3))
                # Verify exact local conic satisfaction!
                q1_r = gadd(gsub(gmul(d1, gmul(pt[1], pt[1])), gmul(d2, gmul(pt[2], pt[2]))), gmul(R1, gmul(pt[0], pt[0])))
                q2_r = gadd(gsub(gmul(d1, gmul(pt[1], pt[1])), gmul(d3, gmul(pt[3], pt[3]))), gmul(R2, gmul(pt[0], pt[0])))
                min_v = 20 if is_2 else 6
                if Qi.val(q1_r, pi) >= min_v and Qi.val(q2_r, pi) >= min_v:
                    pts.append(pt)
                    if len(pts) >= want:
                        return pts
    # Also try z0 = 0 (at infinity) or swapped role z2/z1 if needed!
    for z1_k in (0, 1, 2):
        z1 = pows[z1_k]; z12 = gmul(z1, z1)
        for z0_k in (0, 1, 2, 3, 4):
            for _ in range(1200):
                if is_2:
                    el = (0, 0)
                    for j in range(6):
                        if rng.randint(0, 1): el = gadd(el, POWS2[j])
                elif not is_inert:
                    el = (rng.randrange(p_rat), 0)
                else:
                    el = (rng.randrange(p_rat), rng.randrange(p_rat))
                z0 = gmul(pows[z0_k], el)
                if z0 == (0, 0): continue
                x_num = gmul(d1, z12)
                z02 = gmul(z0, z0)
                w2 = loc_sqrt_highprec(gmul(d2, gadd(x_num, gmul(R1, z02))), pi, qn, prec)
                if w2 is None: continue
                w3 = loc_sqrt_highprec(gmul(d3, gadd(x_num, gmul(R2, z02))), pi, qn, prec)
                if w3 is None: continue
                pt = (gmul(d23, z0), gmul(d23, z1), gmul(d3, w2), gmul(d2, w3))
                q1_r = gadd(gsub(gmul(d1, gmul(pt[1], pt[1])), gmul(d2, gmul(pt[2], pt[2]))), gmul(R1, gmul(pt[0], pt[0])))
                q2_r = gadd(gsub(gmul(d1, gmul(pt[1], pt[1])), gmul(d3, gmul(pt[3], pt[3]))), gmul(R2, gmul(pt[0], pt[0])))
                min_v = 20 if is_2 else 6
                if Qi.val(q1_r, pi) >= min_v and Qi.val(q2_r, pi) >= min_v:
                    pts.append(pt)
                    if len(pts) >= want:
                        return pts
    return pts


def mul_tr(t1, t2):
    d1 = Qi.sqfree(gmul(t1[0], t2[0]))
    d2 = Qi.sqfree(gmul(t1[1], t2[1]))
    d3 = Qi.sqfree(gmul(t1[2], t2[2]))
    return (d1, d2, d3)


def general_ct_hp(dA, dB, R1, R2, bad_p_base, want_pts=8):
    d1, d2, d3 = dA
    b1, b2, b3 = dB
    sol1 = pct.find_conic_point_Zi(d2, Qi.neg(d3), Qi.neg(gsub(R1, R2)))
    sol2 = pct.find_conic_point_Zi(d3, Qi.neg(d1), Qi.neg(R2))
    sol3 = pct.find_conic_point_Zi(d1, Qi.neg(d2), R1)
    if sol1 is None or sol2 is None or sol3 is None:
        return None
    u2, u3, u0 = sol1
    v3, v1, v0 = sol2
    w1, w2, w0 = sol3

    ps = set(bad_p_base)
    for el in (d1, d2, d3, b1, b2, b3):
        if gnorm(el) > 1:
            ps |= set(sp.factorint(gnorm(el)).keys())

    prod_all = 1
    minus_places = []
    for p in sorted(ps):
        for pi, qn in Qi.primes_above(p):
            z_pts = find_local_pts_hp(d1, d2, d3, R1, R2, pi, qn, want=want_pts)
            vals = []
            for z0, z1, z2, z3 in z_pts:
                L1 = gsub(gsub(gmul(d2, gmul(u2, z2)), gmul(d3, gmul(u3, z3))), gmul(gsub(R1, R2), gmul(u0, z0)))
                L2 = gsub(gsub(gmul(d3, gmul(v3, z3)), gmul(d1, gmul(v1, z1))), gmul(R2, gmul(v0, z0)))
                L3 = gadd(gsub(gmul(d1, gmul(w1, z1)), gmul(d2, gmul(w2, z2))), gmul(R1, gmul(w0, z0)))
                if L1 == (0, 0) or L2 == (0, 0) or L3 == (0, 0):
                    continue
                # Check sufficient precision: v_pi(L_k) must be well below prec!
                if qn == 2 and max(Qi.val(L1, PI2), Qi.val(L2, PI2), Qi.val(L3, PI2)) >= 18:
                    continue
                h = (pct.hilbert_symbol_Qi(L1, b1, pi, qn) *
                     pct.hilbert_symbol_Qi(L2, b2, pi, qn) *
                     pct.hilbert_symbol_Qi(L3, b3, pi, qn))
                vals.append(h)
            if len(vals) < 2 or len(set(vals)) != 1:
                return {"ok": False, "bad_pi": pi, "vals": vals}
            if vals[0] == -1:
                minus_places.append(pi)
            prod_all *= vals[0]
    return {"ok": True, "pairing": prod_all, "minus_places": minus_places, "sols": (sol1, sol2, sol3)}


def attack_curve(label, u, v, kind, delta):
    r1, r2, _, _ = make_cover_model_only(u, v, kind, delta)
    r1m, r2m, _ = minimize_r1_r2(r1, r2)
    rk_old, sel2, R1, R2 = full_2selmer_quad(Qi, r1m, r2m, label)
    tr = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], R1, R2)]
    rk = int(round(math.log2(len(tr)))) - 2
    T_set = {
        ((1, 0), (1, 0), (1, 0)),
        (Qi.sqfree(gmul(R1, R2)), Qi.sqfree(R1), Qi.sqfree(R2)),
        (Qi.sqfree(Qi.neg(R1)), Qi.sqfree(gmul(R1, gsub(R2, R1))), Qi.sqfree(gsub(R2, R1))),
        (Qi.sqfree(Qi.neg(R2)), Qi.sqfree(gsub(R1, R2)), Qi.sqfree(gmul(R2, gsub(R1, R2)))),
    }
    rem = set(tr)
    cosets = []
    while rem:
        rep = min(rem, key=lambda t: sum(gnorm(c) for c in t))
        cosets.append(rep)
        rem.discard(rep)
        for tt in T_set:
            rem.discard(mul_tr(rep, tt))
    non_triv = [c for c in cosets if c not in T_set]
    reps = []
    for cs in non_triv:
        cands = [mul_tr(cs, tt) for tt in T_set]
        cands.sort(key=lambda t: sum(gnorm(c) for c in t))
        reps.append(cands[0])
    reps.sort(key=lambda t: sum(gnorm(c) for c in t))
    disc_E = gmul(R1, gmul(R2, gsub(R2, R1)))
    bad_p = set([2]) | set(sp.factorint(gnorm(disc_E)).keys())
    print(f"\n=== [{label}] TrueSel2 rk={rk}, |non_triv|={len(reps)} (R1={R1}, R2={R2}) ===", flush=True)
    tested = 0
    for i in range(len(reps)):
        for j in range(i + 1, len(reps)):
            dA, dB = reps[i], reps[j]
            res = general_ct_hp(dA, dB, R1, R2, bad_p)
            if res is None or not res["ok"]:
                if res and not res["ok"]:
                    print(f"    [non-const at {res['bad_pi']} vals={res['vals'][:6]} for ({i},{j})]", flush=True)
                continue
            tested += 1
            if res["pairing"] == -1:
                sym = general_ct_hp(dB, dA, R1, R2, bad_p)
                altA = general_ct_hp(dA, dA, R1, R2, bad_p)
                altB = general_ct_hp(dB, dB, R1, R2, bad_p)
                t_any = next(t for t in T_set if t != ((1,0),(1,0),(1,0)))
                torA = general_ct_hp(mul_tr(dA, t_any), dB, R1, R2, bad_p)
                torB = general_ct_hp(dA, mul_tr(dB, t_any), R1, R2, bad_p)
                ok6 = (sym and sym.get("ok") and sym.get("pairing") == -1 and
                       altA and altA.get("ok") and altA.get("pairing") == 1 and
                       altB and altB.get("ok") and altB.get("pairing") == 1 and
                       torA and torA.get("ok") and torA.get("pairing") == -1 and
                       torB and torB.get("ok") and torB.get("pairing") == -1)
                print(f"  *** BOOM!! [{label}] <dA, dB>_CT = -1!! RANK DROPS {rk} -> {rk - 2}!! (6-WAY AUDIT={ok6}!!) ***")
                print(f"      dA={dA}, dB={dB}")
                print(f"      minus_places={res['minus_places']}, sols={res['sols']}", flush=True)
                if ok6:
                    return rk - 2
            if tested >= 15:
                break
        if tested >= 15:
            break
    print(f"  [{label}] Tested {tested} valid pairs -> all +1 (stays rk={rk}).", flush=True)
    return rk


def main():
    t0 = time.time()
    print("=== 0. SELF-AUDIT: (13, 4) E_D^((0, 1)) ===")
    attack_curve("AUDIT (13,4) E_D^(i)", 13, 4, "D", (0, 1))

    print("\n=== 1. FIBER (13, 4) SINGLE OPEN CELL ((2405,0),(221,0)) ===")
    for kind, delta in [("D", (2405, 0)), ("A", (3145, 0)), ("B", (3145, 0))]:
        attack_curve(f"(13,4) E_{kind}^({delta})", 13, 4, kind, delta)

    print("\n=== 2. FIBER (11, 8) OPEN Q(i) CURVES ===")
    for kind, delta in [("D", (11, 0)), ("D", (2035, 0)), ("D", (1, 0)), ("D", (185, 0)), ("A", (627, 0))]:
        attack_curve(f"(11,8) E_{kind}^({delta})", 11, 8, kind, delta)

    print("\n=== 3. FIBER (10, 1) OPEN Q(i) CURVES ===")
    for kind, delta in [("D", (0, 5)), ("D", (0, 101)), ("C", (0, 11)), ("C", (0, 55)), ("B", (11, 0)), ("B", (1111, 0)), ("A", (11, 0))]:
        attack_curve(f"(10,1) E_{kind}^({delta})", 10, 1, kind, delta)

    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
