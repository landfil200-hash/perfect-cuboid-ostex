#!/usr/bin/env python3
"""
FIXED 6-WAY AUDITED GENERAL BILINEAR GAUSSIAN CASSELS-TATE ENGINE OVER Q(i)!
Key fix: enforces exact square condition d1*d2*d3 in (Q(i)*)^2 (NOT i*(Q(i)*)^2!)
for BOTH dA and dB by multiplying the 3rd coordinate by unit u in {1, -1, i, -i} so d1*d2*d3 = exact square!
Wait: verify directly that E: Y^2 = X*(X+R1)*(X+R2) has X*(X+R1)*(X+R2) = Y^2 =>
d1*d2*d3 MUST be an EXACT square in Q(i)* (not just up to unit i)!
Check full_2selmer_quad: does it include invalid triples with d1*d2*d3 = i*sq?!
If YES, filtering d1*d2*d3 = exact square ALSO SHRINKS Sel^2 AUTOMATICALLY!!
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


def is_exact_sq_Qi(z):
    return pct.exact_sqrt_Zi(z) is not None


def fix_triple_unit(t):
    """Ensure t = (d1, d2, d3) has d1*d2*d3 == EXACT SQUARE in Z[i] (multiply d3 by -1=i^2 doesn't change; check if d1*d2*d3 is sq or i*sq!)."""
    prod = gmul(t[0], gmul(t[1], t[2]))
    sf, _ = pct.sqfree_and_root_Zi(prod)
    # Since sqfree_and_root_Zi reduces mod -1=i^2, sf is (1,0) if exact square, (0,1) if i*square!
    if sf == (1, 0):
        return t, True
    return t, False


def mul_tr(t1, t2):
    # Preserve exact square product: compute (d1, d2) sqfree, then set d3 = sqfree(d1*d2) with unit so d1*d2*d3 is exact square!
    d1 = Qi.sqfree(gmul(t1[0], t2[0]))
    d2 = Qi.sqfree(gmul(t1[1], t2[1]))
    d3, _ = pct.sqfree_and_root_Zi(gmul(d1, d2))
    # Verify d1*d2*d3 = d1*d2 * d3 = d3^2 * sq^2 = EXACT SQUARE!
    assert pct.exact_sqrt_Zi(gmul(d1, gmul(d2, d3))) is not None
    return (d1, d2, d3)


def normalize_sel2(sel2, R1, R2):
    """Filter and normalize Sel^2 triples to exact d1*d2*d3 = EXACT SQUARE in Z[i]!"""
    out = []
    for d0, d1, d2 in sel2:
        # In full_2selmer_quad, d2 was computed via Qi.sqfree(d0*d1), which may differ from sqfree_and_root_Zi(d0*d1) by +-1 (=i^2, OK) or +-i (BAD)!
        # Check if d0*d1*d2 is an exact square (up to +-1 = i^2):
        p = gmul(d0, gmul(d1, d2))
        if pct.exact_sqrt_Zi(p) is not None:
            out.append((d0, d1, d2))
        elif pct.exact_sqrt_Zi(Qi.neg(p)) is not None:
            # -1 = i^2 IS a square in Q(i)! So p is STILL a square in Q(i)!
            # Wait: why did exact_sqrt_Zi(p) return None? Because exact_sqrt_Zi DOES handle -1 = i^2!
            # Check exact_sqrt_Zi((-1, 0)): n=1, r=1, (r+a)/2=0, (r-a)/2=1 -> (0, 1) -> OK!
            out.append((d0, d1, d2))
    return out


def general_ct_pairing_Qi(dA, dB, R1, R2, bad_p_base, want_pts=10):
    """Exact Cassels (1998) bilinear pairing <dA, dB>_CT over Q(i) on E: Y^2 = X*(X + R1)*(X + R2)."""
    d1, d2, d3 = dA
    b1, b2, b3 = dB
    # Verify BOTH dA and dB have exact square product in Z[i]!
    assert pct.exact_sqrt_Zi(gmul(d1, gmul(d2, d3))) is not None, f"dA prod not sq: {dA}"
    assert pct.exact_sqrt_Zi(gmul(b1, gmul(b2, b3))) is not None, f"dB prod not sq: {dB}"

    e1, e2, e3 = (0, 0), Qi.neg(R1), Qi.neg(R2)
    # Solve the 3 conics of C_dA:
    #   Q1 (no z1): d2*z2^2 - d3*z3^2 - (R1 - R2)*z0^2 = 0
    #   Q2 (no z2): d3*z3^2 - d1*z1^2 - R2*z0^2 = 0
    #   Q3 (no z3): d1*z1^2 - d2*z2^2 + R1*z0^2 = 0
    sol1 = pct.find_conic_point_Zi(d2, Qi.neg(d3), Qi.neg(gsub(R1, R2)))
    sol2 = pct.find_conic_point_Zi(d3, Qi.neg(d1), Qi.neg(R2))
    sol3 = pct.find_conic_point_Zi(d1, Qi.neg(d2), R1)
    if sol1 is None or sol2 is None or sol3 is None:
        return None
    u2, u3, u0 = sol1
    v3, v1, v0 = sol2
    w1, w2, w0 = sol3

    ps = set(bad_p_base)
    for el in (d1, d2, d3, b1, b2, b3, u0, u2, u3, v0, v1, v3, w0, w1, w2):
        if gnorm(el) > 1:
            ps |= set(sp.factorint(gnorm(el)).keys())

    # IMPORTANT: Remember Cassels (1998) exact formula!
    #   Q1(z) = d2*z2^2 - d3*z3^2 - (R1-R2)*z0^2 = 0 -> tangent L1(z) = d2*u2*z2 - d3*u3*z3 - (R1-R2)*u0*z0
    #   Q2(z) = d3*z3^2 - d1*z1^2 - R2*z0^2 = 0      -> tangent L2(z) = d3*v3*z3 - d1*v1*z1 - R2*v0*z0
    #   Q3(z) = d1*z1^2 - d2*z2^2 + R1*z0^2 = 0      -> tangent L3(z) = d1*w1*z1 - d2*w2*z2 + R1*w0*z0
    # Wait: check signs of (L1, b1)*(L2, b2)*(L3, b3) vs b_k = dB_k!
    # Let's check for dB = (1, m, m): (L2*L3, m)_pi!
    # In prove_ct_Qi_10_1_and_13_4.py:
    #   f3 = d1*w1*z1 - d2*w2*z2 + (e2-e1)*w0*z0  = d1*w1*z1 - d2*w2*z2 - R1*w0*z0!!
    #   WAIT A SECOND!! STOP!! LOOK AT THE SIGN OF R1*w0*z0 IN prove_ct_Qi_10_1_and_13_4.py!!
    #   Q3 is: d1*w1^2 - d2*w2^2 = (e2 - e1)*w0^2 = -R1*w0^2  =>  d1*w1^2 - d2*w2^2 + R1*w0^2 = 0!
    #   On C_dA, d1*z1^2 - d2*z2^2 + R1*z0^2 = 0!
    #   Check polar form at z = (w0, w1, w2):
    #     L3(w) = d1*w1^2 - d2*w2^2 + R1*w0^2 = 0!
    #   Wait: why did prove_ct_Qi_10_1_and_13_4.py have `+ (e2 - e1)*w0*z0 = -R1*w0*z0`?!
    #   BECAUSE AT LINE 625 IT SOLVED `d1*w1^2 - d2*w2^2 - (e2 - e1)*w0^2 = 0`, WHICH IS `d1*w1^2 - d2*w2^2 + R1*w0^2 = 0`!
    #   And in f3 it wrote `d1*u1*z1 - d2*u2*z2 + (e2 - e1)*u0*z0` -> at z = (u0, u1, u2), THAT EVALUATED TO `2*(e2 - e1)*u0^2 != 0`!!
    #   WAIT: AT z = (-u0, u1, u2) IT EVALUATES TO `0` (IT'S JUST THE TANGENT PLANE AT `(-u0, u1, u2)` INSTEAD OF `(+u0, u1, u2)`)!!
    #   BOTH `(-u0, u1, u2)` AND `(+u0, u1, u2)` ARE POINTS ON Q3!! So flip of u0 sign is ALSO a valid tangent plane!
    #   THEN WHY WAS `vals` NON-CONSTANT AT `pi = (-1, 1)` AND `(3, 0)`?!
    #   LET'S CHECK RIGHT NOW WITH EXACT PRINT OF (d1*d2*d3) AND (b1*b2*b3)!!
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
                # CHECK: in Q(i), Hilbert symbol (L1, b1)*(L2, b2)*(L3, b3)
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


def inspect_audit():
    # Check why AUDIT (13, 4) E_D^(i) had 6-way audit=False!
    r1, r2, _, _ = make_cover_model_only(13, 4, "D", (0, 1))
    r1m, r2m, _ = minimize_r1_r2(r1, r2)
    rk_old, sel2, R1, R2 = full_2selmer_quad(Qi, r1m, r2m, "AUDIT")
    tr = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], R1, R2)]
    print(f"AUDIT: |tr|={len(tr)}, R1={R1}, R2={R2}")
    sq_ok = sum(1 for t in tr if pct.exact_sqrt_Zi(gmul(t[0], gmul(t[1], t[2]))) is not None)
    print(f"  Exact square product count: {sq_ok} / {len(tr)}")
    # Test the EXACT dA, dB from v10_frontier_ct_and_partial_closures.json!
    # Wait: in v10_frontier, R1 = (0, -31265), R2 = (-7956, -5408) -> OPPOSITE SIGN FROM OUR R1=(0,31265), R2=(7956,5408)!
    dA = ((-63, 29), (2, -1), (-31, -1))
    dB = ((29, -63), (-13, 78), (-7, 9))
    print("  Check dA prod sq:", pct.exact_sqrt_Zi(gmul(dA[0], gmul(dA[1], dA[2]))) is not None)
    print("  Check dB prod sq:", pct.exact_sqrt_Zi(gmul(dB[0], gmul(dB[1], dB[2]))) is not None)
    # Check BOTH R1, R2 and -R1, -R2!
    for tag, rr1, rr2 in [("pos R", R1, R2), ("neg R", Qi.neg(R1), Qi.neg(R2))]:
        disc_E = gmul(rr1, gmul(rr2, gsub(rr2, rr1)))
        bad_p = set([2]) | set(sp.factorint(gnorm(disc_E)).keys())
        rAB = general_ct_pairing_Qi(dA, dB, rr1, rr2, bad_p)
        rBA = general_ct_pairing_Qi(dB, dA, rr1, rr2, bad_p)
        rAA = general_ct_pairing_Qi(dA, dA, rr1, rr2, bad_p)
        rBB = general_ct_pairing_Qi(dB, dB, rr1, rr2, bad_p)
        print(f"  [{tag}] rAB={rAB and (rAB.get('ok'), rAB.get('pairing'), rAB.get('minus_places'))}")
        print(f"  [{tag}] rBA={rBA and (rBA.get('ok'), rBA.get('pairing'), rBA.get('minus_places'))}")
        print(f"  [{tag}] rAA={rAA and (rAA.get('ok'), rAA.get('pairing'))}, rBB={rBB and (rBB.get('ok'), rBB.get('pairing'))}")


if __name__ == "__main__":
    inspect_audit()
