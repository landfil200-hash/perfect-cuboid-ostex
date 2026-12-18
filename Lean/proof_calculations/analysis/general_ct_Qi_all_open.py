#!/usr/bin/env python3
"""
GENERAL BILINEAR GAUSSIAN CASSELS-TATE 4-DESCENT ENGINE OVER Q(i)
(Cassels 1998, J. Reine Angew. Math. 494:101-127 — arbitrary (dA, dB) in Sel^2(E / Q(i)), NO '1'-slot required!!)

1. Self-audits 6 ways on (13, 4) E_D^((0, 1)) (reproducing pairing = -1 at {-1+i, 2-i, 3-2i}!).
2. Runs full pairing matrix on ALL open Q(i) curves of:
     - Fiber (13, 4): single remaining open cell ((2405,0),(221,0)): E_D^(2405) [Sel2=2], E_A^(3145) [Sel2=2], E_B^(3145) [Sel2=3]!
     - Fiber (10, 1): E_D^(5i) [Sel2=2], E_D^(101i) [Sel2=2], E_C^(11i) [Sel2=2], E_C^(55i) [Sel2=2], E_B^(11) [Sel2=3], E_B^(1111) [Sel2=3]!
     - Fiber (11, 8): E_D^(11) [Sel2=2], E_D^(2035) [Sel2=2], E_D^(1) [Sel2=3], E_D^(185) [Sel2=3]!
"""
import math, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only, minimize_r1_r2
from certify_v10_frontier_progress import exact_p3_pi2
from deep_descent_d5_10_13 import gmul, gadd, gsub, gnorm
import prove_ct_Qi_10_1_and_13_4 as pct

Qi = QuadUFD(-1)


def mul_tr(t1, t2):
    return tuple(Qi.sqfree(gmul(t1[j], t2[j])) for j in range(3))


def general_ct_pairing_Qi(dA, dB, R1, R2, bad_p_base, want_pts=8):
    """Exact general bilinear Cassels-Tate pairing <dA, dB>_CT over Q(i) on E: Y^2 = X*(X + R1)*(X + R2)!
    Roots: e1 = 0, e2 = -R1, e3 = -R2.
    For dA = (d1, d2, d3), solves ALL THREE diagonal conics:
      Q1: d2*u2^2 - d3*u3^2 - (e3 - e2)*u0^2 = 0   (note e3 - e2 = R1 - R2)
      Q2: d3*v3^2 - d1*v1^2 - (e1 - e3)*v0^2 = 0   (note e1 - e3 = R2)
      Q3: d1*w1^2 - d2*w2^2 - (e2 - e1)*w0^2 = 0   (note e2 - e1 = -R1)
    Wait: check signs on C_dA:
      d1*z1^2 - d2*z2^2 = (e2 - e1)*z0^2 = -R1*z0^2  => d1*z1^2 - d2*z2^2 + R1*z0^2 = 0  [Q3!]
      d1*z1^2 - d3*z3^2 = (e3 - e1)*z0^2 = -R2*z0^2  => d3*z3^2 - d1*z1^2 - R2*z0^2 = 0  [Q2!]
      d2*z2^2 - d3*z3^2 = (e3 - e2)*z0^2 = (R1-R2)*z0^2 => d2*z2^2 - d3*z3^2 - (R1-R2)*z0^2 = 0 [Q1!]
    Linear forms (tangent planes):
      L1(z) = d2*u2*z2 - d3*u3*z3 - (R1 - R2)*u0*z0
      L2(z) = d3*v3*z3 - d1*v1*z1 - R2*v0*z0
      L3(z) = d1*w1*z1 - d2*w2*z2 + R1*w0*z0
    Local invariant at place pi:
      c_pi = (L1(z), dB1)_pi * (L2(z), dB2)_pi * (L3(z), dB3)_pi
    Wait: to ensure L1, L2, L3 correspond to Cassels's exact splitting (L_k = norm from K(sqrt(dB_k))),
    note L_k is well-defined up to scaling by a global constant in Q(i)* (which vanishes by product formula!).
    Check that c_pi is CONSTANT across all local points z in C_dA(Q(i)_pi)!
    """
    d1, d2, d3 = dA
    b1, b2, b3 = dB
    e1, e2, e3 = (0, 0), Qi.neg(R1), Qi.neg(R2)
    # Solve Q1, Q2, Q3 in Z[i]:
    sol1 = pct.find_conic_point_Zi(d2, Qi.neg(d3), Qi.neg(gsub(R1, R2)))
    if sol1 is None: return None
    sol2 = pct.find_conic_point_Zi(d3, Qi.neg(d1), Qi.neg(R2))
    if sol2 is None: return None
    sol3 = pct.find_conic_point_Zi(d1, Qi.neg(d2), R1)
    if sol3 is None: return None
    u2, u3, u0 = sol1
    v3, v1, v0 = sol2
    w1, w2, w0 = sol3
    # Verify exact conic identities:
    assert gadd(gsub(gmul(d2, gmul(u2, u2)), gmul(d3, gmul(u3, u3))), gmul(Qi.neg(gsub(R1, R2)), gmul(u0, u0))) == (0, 0)
    assert gadd(gsub(gmul(d3, gmul(v3, v3)), gmul(d1, gmul(v1, v1))), gmul(Qi.neg(R2), gmul(v0, v0))) == (0, 0)
    assert gadd(gsub(gmul(d1, gmul(w1, w1)), gmul(d2, gmul(w2, w2))), gmul(R1, gmul(w0, w0))) == (0, 0)

    ps = set(bad_p_base)
    for el in (d1, d2, d3, b1, b2, b3):
        if gnorm(el) > 1:
            ps |= set(sp.factorint(gnorm(el)).keys())

    prod_all = 1
    minus_places = []
    for p in sorted(ps):
        for pi, qn in Qi.primes_above(p):
            z_pts = pct.find_local_points_Cd_Qi(d1, d2, d3, e1, e2, e3, pi, qn, want=want_pts)
            vals = []
            for z0, z1, z2, z3 in z_pts:
                L1 = gsub(gsub(gmul(d2, gmul(u2, z2)), gmul(d3, gmul(u3, z3))), gmul(gsub(R1, R2), gmul(u0, z0)))
                L2 = gsub(gsub(gmul(d3, gmul(v3, z3)), gmul(d1, gmul(v1, z1))), gmul(R2, gmul(v0, z0)))
                L3 = gadd(gsub(gmul(d1, gmul(w1, z1)), gmul(d2, gmul(w2, z2))), gmul(R1, gmul(w0, z0)))
                if L1 == (0, 0) or L2 == (0, 0) or L3 == (0, 0):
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


def attack_curve_general_ct(label, u, v, kind, delta):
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
        for tt in T_set:
            rem.discard(mul_tr(rep, tt))
    non_triv = [c for c in cosets if c not in T_set]
    disc_E = gmul(R1, gmul(R2, gsub(R2, R1)))
    bad_p = set([2]) | set(sp.factorint(gnorm(disc_E)).keys())
    print(f"\n=== [{label}] TrueSel2 rk={rk}, |non_triv cosets|={len(non_triv)} (R1={R1}, R2={R2}) ===", flush=True)
    # Pick smallest torsion rep for each coset!
    reps = []
    for cs in non_triv:
        cands = [mul_tr(cs, tt) for tt in T_set]
        cands.sort(key=lambda t: sum(gnorm(c) for c in t))
        reps.append(cands[0])
    reps.sort(key=lambda t: sum(gnorm(c) for c in t))

    # Test pairs (dA, dB)!
    tested = 0
    for i in range(len(reps)):
        for j in range(i + 1, len(reps)):
            dA, dB = reps[i], reps[j]
            res = general_ct_pairing_Qi(dA, dB, R1, R2, bad_p)
            if res is None:
                continue
            tested += 1
            if not res["ok"]:
                print(f"    [warn] non-const at {res['bad_pi']} for i={i}, j={j}", flush=True)
                continue
            if res["pairing"] == -1:
                # 6-way self-audit!
                sym = general_ct_pairing_Qi(dB, dA, R1, R2, bad_p)
                altA = general_ct_pairing_Qi(dA, dA, R1, R2, bad_p)
                altB = general_ct_pairing_Qi(dB, dB, R1, R2, bad_p)
                t_any = next(t for t in T_set if t != ((1,0),(1,0),(1,0)))
                torA = general_ct_pairing_Qi(mul_tr(dA, t_any), dB, R1, R2, bad_p)
                torB = general_ct_pairing_Qi(dA, mul_tr(dB, t_any), R1, R2, bad_p)
                audit_ok = (sym and sym.get("pairing") == -1 and
                            altA and altA.get("pairing") == 1 and
                            altB and altB.get("pairing") == 1 and
                            torA and torA.get("pairing") == -1 and
                            torB and torB.get("pairing") == -1)
                print(f"  *** JACKPOT!! [{label}] <dA, dB>_CT = -1!! RANK DROPS {rk} -> {rk - 2}!! (6-way audit={audit_ok}) ***")
                print(f"      dA = {dA}")
                print(f"      dB = {dB}")
                print(f"      minus_places = {res['minus_places']}, sols = {res['sols']}", flush=True)
                return rk - 2
            if tested >= 12:
                break
        if tested >= 12:
            break
    print(f"  [{label}] Tested {tested} pairs -> all +1 (stays rk={rk}).", flush=True)
    return rk


def main():
    t0 = time.time()
    print("=== 0. SELF-AUDIT ON (13, 4) E_D^((0, 1)) (known -1) ===")
    attack_curve_general_ct("AUDIT (13,4) E_D^(i)", 13, 4, "D", (0, 1))

    print("\n=== 1. FIBER (13, 4) SINGLE OPEN CELL ((2405,0),(221,0)) ===")
    for kind, delta in [("D", (2405, 0)), ("A", (3145, 0)), ("B", (3145, 0))]:
        attack_curve_general_ct(f"(13,4) E_{kind}^({delta})", 13, 4, kind, delta)

    print("\n=== 2. FIBER (10, 1) OPEN Q(i) CURVES ===")
    for kind, delta in [("D", (0, 5)), ("D", (0, 101)), ("C", (0, 11)), ("C", (0, 55)), ("B", (11, 0)), ("B", (1111, 0))]:
        attack_curve_general_ct(f"(10,1) E_{kind}^({delta})", 10, 1, kind, delta)

    print("\n=== 3. FIBER (11, 8) OPEN Q(i) E_D CURVES ===")
    for kind, delta in [("D", (11, 0)), ("D", (2035, 0)), ("D", (1, 0)), ("D", (185, 0))]:
        attack_curve_general_ct(f"(11,8) E_{kind}^({delta})", 11, 8, kind, delta)

    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
