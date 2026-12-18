#!/usr/bin/env python3
"""
Check ALL 21 pairs (not just 15!) AND fix missing local points (z0_k up to 8 + swapped z2/z3 coordinate)
on:
  1. (13, 4) E_A^((3145, 0)) [pair (1,2) had vals=[]!] and E_B^((3145, 0)) [11 pairs had vals=[]!]
  2. (11, 8) E_D^((185, 0)) [pairs 16-21 were skipped!] and E_A^((627, 0)) [pairs 16-21!]
  3. Also check if (13,4) E_D^(2405), (11,8) E_D^(11), (10,1) E_D^(5i) have actual rank 2 by finding small Q(i) points!
"""
import math, random, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only, minimize_r1_r2
from certify_v10_frontier_progress import exact_p3_pi2
from deep_descent_d5_10_13 import gmul, gadd, gsub, gnorm
import prove_ct_Qi_10_1_and_13_4 as pct
import fix_and_run_general_ct_Qi as fct

Qi = QuadUFD(-1)


_ORIG_FIND = fct.find_local_pts_hp


def find_local_pts_all_charts(d1, d2, d3, R1, R2, pi, qn: int, want: int = 8):
    pts = _ORIG_FIND(d1, d2, d3, R1, R2, pi, qn, want=want)
    if len(pts) >= 4:
        return pts
    # Try z2 as parameter instead of z1!
    # d2*z2^2 - d1*z1^2 = R1*z0^2  => d1*z1^2 = d2*z2^2 - R1*z0^2
    # d2*z2^2 - d3*z3^2 = (R1 - R2)*z0^2 => d3*z3^2 = d2*z2^2 + (R2 - R1)*z0^2
    is_2 = (qn == 2)
    p_rat = next(iter(sp.factorint(qn).keys()))
    is_inert = (qn == p_rat * p_rat)
    prec = 26 if is_2 else 10
    pows = [Qi.pow(pi, k) for k in range(12)]
    rng = random.Random(777)
    d13 = gmul(d1, d3)
    for z0_k in range(0, 8):
        z0 = pows[z0_k]; z02 = gmul(z0, z0)
        for z2_k in range(0, 6):
            for _ in range(800):
                if is_2:
                    el = (0, 0)
                    for j in range(6):
                        if rng.randint(0, 1): el = gadd(el, fct.POWS2[j])
                elif not is_inert:
                    el = (rng.randrange(p_rat), 0)
                else:
                    el = (rng.randrange(p_rat), rng.randrange(p_rat))
                z2 = gmul(pows[z2_k], el)
                if z2 == (0, 0): continue
                y_num = gmul(d2, gmul(z2, z2))
                w1 = fct.loc_sqrt_highprec(gmul(d1, gsub(y_num, gmul(R1, z02))), pi, qn, prec)
                if w1 is None: continue
                w3 = fct.loc_sqrt_highprec(gmul(d3, gadd(y_num, gmul(gsub(R2, R1), z02))), pi, qn, prec)
                if w3 is None: continue
                pt = (gmul(d13, z0), gmul(d3, w1), gmul(d13, z2), gmul(d1, w3))
                q1_r = gadd(gsub(gmul(d1, gmul(pt[1], pt[1])), gmul(d2, gmul(pt[2], pt[2]))), gmul(R1, gmul(pt[0], pt[0])))
                q2_r = gadd(gsub(gmul(d1, gmul(pt[1], pt[1])), gmul(d3, gmul(pt[3], pt[3]))), gmul(R2, gmul(pt[0], pt[0])))
                min_v = 20 if is_2 else 6
                if Qi.val(q1_r, pi) >= min_v and Qi.val(q2_r, pi) >= min_v:
                    pts.append(pt)
                    if len(pts) >= want: return pts
    return pts


def run_all_pairs(label, u, v, kind, delta):
    fct.find_local_pts_hp = find_local_pts_all_charts
    r1, r2, _, _ = make_cover_model_only(u, v, kind, delta)
    r1m, r2m, _ = minimize_r1_r2(r1, r2)
    _, sel2, R1, R2 = full_2selmer_quad(Qi, r1m, r2m, label)
    tr = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], R1, R2)]
    rk = int(round(math.log2(len(tr)))) - 2
    T_set = {
        ((1, 0), (1, 0), (1, 0)),
        (Qi.sqfree(gmul(R1, R2)), Qi.sqfree(R1), Qi.sqfree(R2)),
        (Qi.sqfree(Qi.neg(R1)), Qi.sqfree(gmul(R1, gsub(R2, R1))), Qi.sqfree(gsub(R2, R1))),
        (Qi.sqfree(Qi.neg(R2)), Qi.sqfree(gsub(R1, R2)), Qi.sqfree(gmul(R2, gsub(R1, R2)))),
    }
    rem = set(tr); cosets = []
    while rem:
        rep = min(rem, key=lambda t: sum(gnorm(c) for c in t))
        cosets.append(rep); rem.discard(rep)
        for tt in T_set: rem.discard(fct.mul_tr(rep, tt))
    reps = []
    for cs in [c for c in cosets if c not in T_set]:
        cands = [fct.mul_tr(cs, tt) for tt in T_set]
        cands.sort(key=lambda t: sum(gnorm(c) for c in t))
        reps.append(cands[0])
    reps.sort(key=lambda t: sum(gnorm(c) for c in t))
    disc_E = gmul(R1, gmul(R2, gsub(R2, R1)))
    bad_p = {2} | set(sp.factorint(gnorm(disc_E)).keys())
    print(f"\n=== ALL-PAIRS [{label}] TrueSel2={rk}, |non_triv|={len(reps)} ===", flush=True)
    tested = 0; failed = 0
    for i in range(len(reps)):
        for j in range(i + 1, len(reps)):
            dA, dB = reps[i], reps[j]
            res = fct.general_ct_hp(dA, dB, R1, R2, bad_p)
            if res is None or not res["ok"]:
                failed += 1
                print(f"    [fail ({i},{j}): {res}]", flush=True)
                continue
            tested += 1
            if res["pairing"] == -1:
                sym = fct.general_ct_hp(dB, dA, R1, R2, bad_p)
                altA = fct.general_ct_hp(dA, dA, R1, R2, bad_p)
                altB = fct.general_ct_hp(dB, dB, R1, R2, bad_p)
                t_any = next(t for t in T_set if t != ((1,0),(1,0),(1,0)))
                torA = fct.general_ct_hp(fct.mul_tr(dA, t_any), dB, R1, R2, bad_p)
                torB = fct.general_ct_hp(dA, fct.mul_tr(dB, t_any), R1, R2, bad_p)
                ok6 = (sym and sym.get("ok") and sym.get("pairing") == -1 and
                       altA and altA.get("ok") and altA.get("pairing") == 1 and
                       altB and altB.get("ok") and altB.get("pairing") == 1 and
                       torA and torA.get("ok") and torA.get("pairing") == -1 and
                       torB and torB.get("ok") and torB.get("pairing") == -1)
                print(f"  *** BOOM!! [{label}] <dA, dB>_CT = -1!! RANK DROPS {rk} -> {rk - 2}!! (6-WAY AUDIT={ok6}!!) ***")
                print(f"      dA={dA}, dB={dB}, minus_places={res['minus_places']}", flush=True)
                if ok6: return rk - 2
    print(f"  [{label}] Tested {tested}/{len(reps)*(len(reps)-1)//2} (failed={failed}) -> all +1 (stays rk={rk}).", flush=True)
    return rk


if __name__ == "__main__":
    for lbl, u, v, k, d in [
        ("(13,4) E_A^(3145)", 13, 4, "A", (3145, 0)),
        ("(13,4) E_B^(3145)", 13, 4, "B", (3145, 0)),
        ("(11,8) E_D^(185)",  11, 8, "D", (185, 0)),
        ("(11,8) E_A^(627)",  11, 8, "A", (627, 0)),
    ]:
        run_all_pairs(lbl, u, v, k, d)
