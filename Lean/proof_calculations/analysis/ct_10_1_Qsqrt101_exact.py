#!/usr/bin/env python3
"""
FIXED 6-WAY VERIFIED Q(sqrt(101)) CASSELS-TATE 4-DESCENT ON FIBER (10, 1) [S = 101] 4-ROOT COVERS!
Exact sign convention matching full_2selmer_quad:
  E : Y^2 = X*(X - R1)*(X - R2)  (roots e1=0, e2=+R1, e3=+R2)
  Conics on C_d (d1*d2*d3 = sq):
    Q_{12}: d1*z1^2 - d2*z2^2 - R1*z0^2 = 0
    Q_{13}: d1*z1^2 - d3*z3^2 - R2*z0^2 = 0
    Q_{23}: d2*z2^2 - d3*z3^2 + (R1 - R2)*z0^2 = 0
  2-torsion images in Sel^2:
    T0 = (1, 1, 1)
    T1 (x=0):   (R1*R2, -R1, -R2)
    T2 (x=R1):  (R1, R1*(R1-R2), R1-R2)
    T3 (x=R2):  (R2, R2-R1, R2*(R2-R1))
"""
import math, random, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from ct_10_1_Qsqrt101 import solve_conic_K101_gp, loc_sqrt_K101, emb101, hilb_real

K = QuadUFD(101)


def legendre_K101(a, pi, qn: int) -> int:
    """Quadratic residue symbol (a / pi) in O_K = Z[(1+sqrt(101))/2] for odd prime pi with pi nmid a."""
    p_rat = next(iter(sp.factorint(qn).keys()))
    is_inert = (qn == p_rat * p_rat)
    if not is_inert:
        if p_rat == 101:
            t_m = 51  # (1 + 0)/2 mod 101
        else:
            t_m = (-pi[0] * pow(pi[1], -1, p_rat)) % p_rat
        am = (a[0] + a[1] * t_m) % p_rat
        assert am != 0
        return 1 if pow(am, (p_rat - 1) // 2, p_rat) == 1 else -1
    else:
        # Inert odd prime p: N_{F_{p^2}/F_p}(a) = a0^2 + a0*a1 - 25*a1^2 mod p!
        # Element in F_{p^2}* is a square iff its norm in F_p* is a square!
        a0, a1 = a[0] % p_rat, a[1] % p_rat
        nm = (a0 * a0 + a0 * a1 - 25 * a1 * a1) % p_rat
        assert nm != 0
        return 1 if pow(nm, (p_rat - 1) // 2, p_rat) == 1 else -1


# Precompute 2-adic Hilbert symbol table on O_K / 8 O_K units (since 2 is inert, Q_2(sqrt(101)) = unramified Q_4,
# units mod squares = (O_K/8O_K)* / squares has size 2^(2+1) = 8, wait: [Q_4* : Q_4*^2] = 2^3 * 2 = 16!
# Even faster & 100% exact: call PARI/GP nfhilbert(nf, a, b, pr) OR precompute exact 2-adic Hilbert table mod 16!
# Wait: for inert 2 in unramified Q_4, a x^2 + b y^2 = z^2 is soluble iff there is a unit solution mod 8 (since v2(2)=1,
# Hensel lifts any primitive mod-8 solution with odd derivative? Wait: v2(2) = 1, so Hensel lifts mod 2^3 = 8!).
# Even cleaner: PARI/GP nfhilbert(nf, a, b, pr) is 100% EXACT at EVERY prime (including p=2) — batch in one GP call!
def hilb_K101_finite(a, b, pi, qn: int) -> int:
    if qn != 4:
        # Exact tame Hilbert symbol for odd prime pi!
        va = K.val(a, pi); vb = K.val(b, pi)
        ua = K.div_exact(a, K.pow(pi, va))
        ub = K.div_exact(b, K.pow(pi, vb))
        sgn = -1 if (((va * vb) & 1) and (((qn - 1) // 2) & 1)) else 1
        if va & 1:
            sgn *= legendre_K101(ub, pi, qn)
        if vb & 1:
            sgn *= legendre_K101(ua, pi, qn)
        return sgn
    else:
        # Exact 2-adic Hilbert symbol via exact mod-8 norm / quadratic solubility in unramified Q_4!
        # Let's check with PARI/GP nfhilbert once and cache!
        return _hilb2_cached(a, b)

_H2_CACHE = {}
def _hilb2_cached(a, b):
    va = K.val(a, (2, 0)) & 1; vb = K.val(b, (2, 0)) & 1
    ua = K.div_exact(a, (1 << K.val(a, (2, 0)), 0))
    ub = K.div_exact(b, (1 << K.val(b, (2, 0)), 0))
    key = (va, ua[0] % 8, ua[1] % 8, vb, ub[0] % 8, ub[1] % 8)
    if key in _H2_CACHE:
        return _H2_CACHE[key]
    a_r = (ua[0] % 8, ua[1] % 8)
    if va: a_r = (2 * a_r[0], 2 * a_r[1])
    b_r = (ub[0] % 8, ub[1] % 8)
    if vb: b_r = (2 * b_r[0], 2 * b_r[1])
    gp = f"nf=nfinit(y^2-y-25); w=Mod(y,y^2-y-25); pr=idealprimedec(nf,2)[1]; print(nfhilbert(nf, ({a_r[0]})+({a_r[1]})*w, ({b_r[0]})+({b_r[1]})*w, pr)); quit;"
    p = subprocess.run(["gp", "-q"], input=gp, text=True, capture_output=True, timeout=15)
    val = int(p.stdout.strip())
    _H2_CACHE[key] = val
    return val


def find_local_pts_exact(d1, d2, d3, R1, R2, pi, qn: int, want: int = 8):
    """Exact local points on C_d: d1*z1^2 - d2*z2^2 - R1*z0^2 = 0, d1*z1^2 - d3*z3^2 - R2*z0^2 = 0!"""
    is_2 = (qn == 4)
    p_rat = next(iter(sp.factorint(qn).keys()))
    is_inert = (qn == p_rat * p_rat)
    prec = 18 if is_2 else 8
    pows = [K.pow(pi, k) for k in range(10)]
    pts = []
    rng = random.Random(2026)
    d23 = K.mul(d2, d3)
    nR1, nR2 = K.neg(R1), K.neg(R2)
    for z0_k in (0, 1, 2, 3, 4):
        z0 = pows[z0_k]; z02 = K.mul(z0, z0)
        for z1_k in (0, 1, 2, 3, 4):
            for _ in range(1200):
                if is_2:
                    el = (rng.randrange(16), rng.randrange(16))
                elif not is_inert:
                    el = (rng.randrange(p_rat), 0)
                    if p_rat < 50: el = K.add(el, K.mul((rng.randrange(p_rat), 0), pi))
                else:
                    el = (rng.randrange(p_rat), rng.randrange(p_rat))
                z1 = K.mul(pows[z1_k], el)
                if z1 == (0, 0): continue
                x_num = K.mul(d1, K.mul(z1, z1))
                w2 = loc_sqrt_K101(K.mul(d2, K.add(x_num, K.mul(nR1, z02))), pi, qn, prec)
                if w2 is None: continue
                w3 = loc_sqrt_K101(K.mul(d3, K.add(x_num, K.mul(nR2, z02))), pi, qn, prec)
                if w3 is None: continue
                pt = (K.mul(d23, z0), K.mul(d23, z1), K.mul(d3, w2), K.mul(d2, w3))
                q1_r = K.sub(K.sub(K.mul(d1, K.mul(pt[1], pt[1])), K.mul(d2, K.mul(pt[2], pt[2]))), K.mul(R1, K.mul(pt[0], pt[0])))
                q2_r = K.sub(K.sub(K.mul(d1, K.mul(pt[1], pt[1])), K.mul(d3, K.mul(pt[3], pt[3]))), K.mul(R2, K.mul(pt[0], pt[0])))
                min_v = 14 if is_2 else 5
                if K.val(q1_r, pi) >= min_v and K.val(q2_r, pi) >= min_v:
                    pts.append(pt)
                    if len(pts) >= want: return pts
    return pts


def find_real_pts_exact(d1, d2, d3, R1, R2, sgn, want=8):
    a1, a2, a3 = emb101(d1, sgn), emb101(d2, sgn), emb101(d3, sgn)
    r1, r2 = emb101(R1, sgn), emb101(R2, sgn)
    rng = random.Random(101 + sgn)
    pts = []
    for _ in range(10000):
        z0 = rng.uniform(-5.0, 5.0); z1 = rng.uniform(-5.0, 5.0)
        x = a1 * z1 * z1
        v2 = (x - r1 * z0 * z0) / a2
        v3 = (x - r2 * z0 * z0) / a3
        if v2 > 1e-8 and v3 > 1e-8:
            pts.append((z0, z1, math.sqrt(v2) * rng.choice([-1, 1]), math.sqrt(v3) * rng.choice([-1, 1])))
            if len(pts) >= want: break
    return pts


def ct_K101_exact(dA, dB, R1, R2, bad_p_base, want_pts=6):
    # Note: E: y^2 = x(x - R1)(x - R2) =>
    #   Q_{12}: d1*z1^2 - d2*z2^2 - R1*z0^2 = 0
    #   Q_{13}: d1*z1^2 - d3*z3^2 - R2*z0^2 = 0
    #   Q_{23}: d2*z2^2 - d3*z3^2 + (R1 - R2)*z0^2 = 0
    d1, d2, d3 = dA
    b1, b2, b3 = dB
    sol1 = solve_conic_K101_gp(d2, K.neg(d3), K.sub(R1, R2))
    sol2 = solve_conic_K101_gp(d3, K.neg(d1), R2)
    sol3 = solve_conic_K101_gp(d1, K.neg(d2), K.neg(R1))
    if sol1 is None or sol2 is None or sol3 is None:
        return None
    u2, u3, u0 = sol1; v3, v1, v0 = sol2; w1, w2, w0 = sol3

    ps = set(bad_p_base)
    for el in (d1, d2, d3, b1, b2, b3):
        n = abs(K.norm(el))
        if n > 1: ps |= set(sp.factorint(n).keys())

    prod_all = 1
    minus_places = []

    for sgn in (+1, -1):
        rpts = find_real_pts_exact(d1, d2, d3, R1, R2, sgn, want=want_pts)
        vals = []
        a1, a2, a3 = emb101(d1, sgn), emb101(d2, sgn), emb101(d3, sgn)
        r1, r2 = emb101(R1, sgn), emb101(R2, sgn)
        eb1, eb2, eb3 = emb101(b1, sgn), emb101(b2, sgn), emb101(b3, sgn)
        eu2, eu3, eu0 = emb101(u2, sgn), emb101(u3, sgn), emb101(u0, sgn)
        ev3, ev1, ev0 = emb101(v3, sgn), emb101(v1, sgn), emb101(v0, sgn)
        ew1, ew2, ew0 = emb101(w1, sgn), emb101(w2, sgn), emb101(w0, sgn)
        for z0, z1, z2, z3 in rpts:
            L1 = a2*eu2*z2 - a3*eu3*z3 + (r1 - r2)*eu0*z0
            L2 = a3*ev3*z3 - a1*ev1*z1 + r2*ev0*z0
            L3 = a1*ew1*z1 - a2*ew2*z2 - r1*ew0*z0
            if abs(L1) < 1e-8 or abs(L2) < 1e-8 or abs(L3) < 1e-8: continue
            vals.append(hilb_real(L1, eb1) * hilb_real(L2, eb2) * hilb_real(L3, eb3))
        if len(vals) < 2 or len(set(vals)) != 1:
            return {"ok": False, "bad_pi": f"real_{sgn:+d}", "vals": vals}
        if vals[0] == -1: minus_places.append(f"real_{sgn:+d}")
        prod_all *= vals[0]

    for p in sorted(ps):
        for pi, qn in K.primes_above(p):
            z_pts = find_local_pts_exact(d1, d2, d3, R1, R2, pi, qn, want=want_pts)
            vals = []
            for z0, z1, z2, z3 in z_pts:
                L1 = K.add(K.sub(K.mul(d2, K.mul(u2, z2)), K.mul(d3, K.mul(u3, z3))), K.mul(K.sub(R1, R2), K.mul(u0, z0)))
                L2 = K.add(K.sub(K.mul(d3, K.mul(v3, z3)), K.mul(d1, K.mul(v1, z1))), K.mul(R2, K.mul(v0, z0)))
                L3 = K.sub(K.sub(K.mul(d1, K.mul(w1, z1)), K.mul(d2, K.mul(w2, z2))), K.mul(R1, K.mul(w0, z0)))
                if L1 == (0, 0) or L2 == (0, 0) or L3 == (0, 0): continue
                if qn == 4 and max(K.val(L1, (2, 0)), K.val(L2, (2, 0)), K.val(L3, (2, 0))) >= 12: continue
                h = (hilb_K101_finite(L1, b1, pi, qn) *
                     hilb_K101_finite(L2, b2, pi, qn) *
                     hilb_K101_finite(L3, b3, pi, qn))
                vals.append(h)
            if len(vals) < 2 or len(set(vals)) != 1:
                return {"ok": False, "bad_pi": pi, "vals": vals}
            if vals[0] == -1: minus_places.append(pi)
            prod_all *= vals[0]

    return {"ok": True, "pairing": prod_all, "minus_places": minus_places, "sols": (sol1, sol2, sol3)}


def mul_tr(t1, t2):
    return (K.sqfree(K.mul(t1[0], t2[0])), K.sqfree(K.mul(t1[1], t2[1])), K.sqfree(K.mul(t1[2], t2[2])))


def attack_101(name, R1_in, R2_in):
    rk, sel2, R1, R2 = full_2selmer_quad(K, R1_in, R2_in, name)
    # Check exact sign convention of full_2selmer_quad by checking which T_set lies in sel2!
    T_plus = {
        ((1, 0), (1, 0), (1, 0)),
        (K.sqfree(K.mul(R1, R2)), K.sqfree(R1), K.sqfree(R2)),
        (K.sqfree(K.neg(R1)), K.sqfree(K.mul(K.neg(R1), K.sub(R2, R1))), K.sqfree(K.sub(R2, R1))),
        (K.sqfree(K.neg(R2)), K.sqfree(K.sub(R1, R2)), K.sqfree(K.mul(K.neg(R2), K.sub(R1, R2)))),
    }
    sel2_set = set(sel2)
    assert T_plus.issubset(sel2_set), f"T_plus not in sel2! T_plus={T_plus}, diff={T_plus - sel2_set}"
    T_set = T_plus
    R1_m, R2_m = K.neg(R1), K.neg(R2)  # E: Y^2 = X*(X - R1_m)*(X - R2_m)!
    sgn_model = +1
    R1, R2 = R1_m, R2_m

    rem = set(sel2)
    cosets = []
    while rem:
        rep = min(rem, key=lambda t: sum(abs(K.norm(c)) for c in t))
        cosets.append(rep)
        rem.discard(rep)
        for tt in T_set: rem.discard(mul_tr(rep, tt))
    reps = []
    for cs in [c for c in cosets if c not in T_set]:
        cands = [mul_tr(cs, tt) for tt in T_set]
        cands.sort(key=lambda t: sum(abs(K.norm(c)) for c in t))
        reps.append(cands[0])
    reps.sort(key=lambda t: sum(abs(K.norm(c)) for c in t))
    disc_E = K.mul(R1, K.mul(R2, K.sub(R2, R1)))
    bad_p = {2, 101} | set(sp.factorint(abs(K.norm(disc_E))).keys())
    print(f"\n=== [{name}] FullSel2={rk}, |non_triv|={len(reps)} (sgn={sgn_model}, R1={R1}, R2={R2}) ===", flush=True)
    tested = 0
    for i in range(len(reps)):
        for j in range(i + 1, len(reps)):
            dA, dB = reps[i], reps[j]
            res = ct_K101_exact(dA, dB, R1, R2, bad_p)
            if res is None or not res["ok"]:
                if res: print(f"    [fail at {res['bad_pi']} vals={res['vals'][:6]} for ({i},{j})]", flush=True)
                continue
            tested += 1
            if res["pairing"] == -1:
                sym = ct_K101_exact(dB, dA, R1, R2, bad_p)
                altA = ct_K101_exact(dA, dA, R1, R2, bad_p)
                altB = ct_K101_exact(dB, dB, R1, R2, bad_p)
                t_any = next(t for t in T_set if t != ((1,0),(1,0),(1,0)))
                torA = ct_K101_exact(mul_tr(dA, t_any), dB, R1, R2, bad_p)
                torB = ct_K101_exact(dA, mul_tr(dB, t_any), R1, R2, bad_p)
                ok6 = (sym and sym.get("ok") and sym.get("pairing") == -1 and
                       altA and altA.get("ok") and altA.get("pairing") == 1 and
                       altB and altB.get("ok") and altB.get("pairing") == 1 and
                       torA and torA.get("ok") and torA.get("pairing") == -1 and
                       torB and torB.get("ok") and torB.get("pairing") == -1)
                print(f"  *** BOOM!! [{name}] <dA, dB>_CT = -1!! RANK DROPS {rk} -> {rk - 2}!! (6-WAY AUDIT={ok6}!!) ***")
                print(f"      dA={dA}, dB={dB}")
                print(f"      minus_places={res['minus_places']}", flush=True)
                if ok6:
                    return rk - 2
    print(f"  [{name}] Tested all {tested} valid pairs -> all +1 (stays rk={rk}).", flush=True)
    return rk


def main():
    t0 = time.time()
    for nm, R1, R2 in [
        ("F_f2 (1-param!)", (-605, 110), (5, 0)),
        ("F_f1 (1-param!)", (495, 110), (500, 110)),
        ("F_d1 (1-param!)", (-4510, -990), (-55, 0)),
        ("G2(46,9) (2-param!)", (-10010, -2200), (-55, 0)),
    ]:
        res = attack_101(nm, R1, R2)
        if res <= 1:
            print(f"\n*** FIBER (10, 1) [S=101] CLOSED TO EXACT RANK <= 1 VIA {nm}!! ***", flush=True)
            break
    print(f"Elapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
