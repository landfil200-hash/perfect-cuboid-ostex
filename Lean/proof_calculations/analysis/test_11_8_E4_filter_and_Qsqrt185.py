#!/usr/bin/env python3
"""
TEST A: Exact rank-1 E_4(Q)/2E_4(Q) coset filter on (11, 8) [S=185]:
  - On X_{E1, E5} (unique triple (11, 185, 1)) over Q(sqrt(-11)): 6/8 mu ALREADY have K-rank = 1!
    Check WHICH mu values are actually hit by E_4(Q)/2E_4(Q) (only 4 cosets total since exact rk(E_4/Q)=1!)
    AND check the 2 unprinted mu's (were they ub=3 -> does CT over Q(sqrt(-11)) drop 3->1?!)!
  - On X_{E0, E5} (unique triple (1, 185, 1)) over Q(sqrt(11)): 4/8 mu ALREADY have K-rank = 1!
    Check WHICH mu values are actually hit by E_4(Q)/2E_4(Q)!!
  - On (13, 4) [S=185]: check E_2(Q)/2E_2(Q) (exact rk(E_2/Q) = 1!) coset filter on:
    * X_{E4, E5} over Q(i) (where ds=(5,13,37) ALREADY hit JACKPOT worst_min_ub=1!! Do the other 3 triples violate E_2(Q)/2E_2(Q)?!)
    * X_{E0, E4} (unique triple (1, 185, 1)) and X_{E1, E5} ((74,65,1), (26,185,1)) over K = Q(sqrt(185)) [h=2]!!
"""
import itertools, math, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from sweep_all_10_sextics_ufd_quad import get_all_10_sextics, sqfree_int
from audit_quad_subfields_x02 import QuadUFD
from deep_audit_41_to_65 import find_full_2selmer_generators_Q
from audit_58_and_61_exact import hilbert_symbol_qp


def check_11_8_E4_filter():
    print("=" * 92)
    print("TEST A1: (11, 8) [S=185] — E_4(Q)/2E_4(Q) COSET FILTER ON X_{E1,E5}/Q(sqrt(-11)) & X_{E0,E5}/Q(sqrt(11))")
    print("=" * 92, flush=True)
    u, v, S = 11, 8, 185
    # On (11, 8), E_4 has EXACT Q-rank = 1 (proved by CT in Module 30!).
    # Wait: on X_{E1, E5}: y^2 = 2*A*S*(S - x^2)*(x^2 + 2uv)*(2*x^2 - (u-v)^2), with A = 4*11*8 = 352, 2uv = 176, (u-v)^2 = 9!
    #   Q_0 = 185 - x^2 = 11*z0^2  (wait: facs = [(-1, 185), (1, 176), (2, -9)], ds = (11, 185, 1) -> 185 - x^2 = 11*z0^2!)
    #   Q_1 = x^2 + 176 = 185*z1^2
    #   Q_2 = 2*x^2 - 9 = 1*z2^2
    #   AND Q_0 * Q_1 = 11*185 * z^2 = 2035 * z^2 IS E_4(11, 8) (exact Q-rank = 1!!)!
    # Check degenerate points on X_{E1, E5}: x = D / (w^2 + A):
    #   at w = 0: D^2 = S*A^2 => x = sqrt(S) (not rational); at w = 2u = 22: D = 4*u*(u^2-v^2) = 44*57, w^2+A = 484+352 = 836 = 44*19 => x = 57/19 = 3!!
    #   CHECK x = 3:
    #     Q_0(3) = 185 - 9 = 176 = 11 * 4^2  (d_0 = 11!)
    #     Q_1(3) = 9 + 176 = 185 = 185 * 1^2 (d_1 = 185!)
    #     Q_2(3) = 18 - 9  = 9   = 1 * 3^2   (d_2 = 1!)
    #   BINGO!! x = +-3 IS ON THE UNIQUE TRIPLE (11, 185, 1)!!
    # Now compute the ENTIRE Mordell-Weil coset group E_4(Q) / 2E_4(Q) on the quartic
    #   C_01: 2035 * Z^2 = (185 - x^2) * (x^2 + 176)!!
    # Its Jacobian is E_J: Y^2 = T * (T - 2035*176) * (T + 2035*185) ... wait:
    #   r1 = 2035*(-1)*176 = -358160 -> div by 16 -> -22385; r2 = 2035*1*185 = 376475 -> wait:
    #   Recall pair_quartic_jacobian: (a0,b0)=(-1,185), (a1,b1)=(1,176), c=2035:
    #   r1 = 2035*(-1)*176 = -358160, r2 = 2035*1*185 = 376475!
    #   Wait: is THAT curve E_4(11, 8)? Let's check exact Q-rank of Y^2 = 2035*(185-x^2)*(x^2+176) and find ALL rational points / 2-torsion!
    # Map (x, Z) on 2035*Z^2 = (185 - x^2)*(x^2 + 176) to E_J:
    #   Wait: EVEN BETTER!! Directly use the 2-descent map from C_01 to K = Q(sqrt(-11))!
    #   On C_01: (185 - x^2) = 11*z0^2 AND (x^2 + 176) = 185*z1^2!
    #   Over K = Q(sqrt(-11)), x^2 + 176 = (x - 4*sqrt(-11))*(x + 4*sqrt(-11)) = 185*z1^2!
    #   Wait: for a point P = (x, Z) on C_01(Q) (which is isomorphic to E_4(Q) using basepoint P_0 = (x = 3, Z = 4)!),
    #   the map phi_K: C_01(Q) -> K* / (K*)^2 sending (x, Z) -> (x - 4*sqrt(-11)) mod (K*)^2 IS A GROUP HOMOMORPHISM
    #   (shifted by phi_K(P_0)) FROM E_4(Q) / 2E_4(Q) INTO K* / (K*)^2!!
    #   WAIT A SECOND!! STOP!! READ THAT AGAIN!!
    #   Because E_4(Q) has EXACT Q-RANK = 1 and torsion (Z/2)^2 (size 4),
    #   |E_4(Q) / 2 E_4(Q)| = 2^(1 + 2) = 8!!
    #   AND ON C_01: (185 - x^2)*(x^2 + 176) = 2035*Z^2, WE ALREADY KNOW ALL 4 POINTS OF x = +-3, AND WHAT ARE ALL 8 COSETS OF E_4(Q)/2E_4(Q)?!
    #   Let's compute the EXACT map from E_4(Q)/2E_4(Q) -> K*/(K*)^2 (x - 4*sqrt(-11)) for BOTH K = Q(sqrt(-11)) on X_{E1,E5}
    #   AND K = Q(sqrt(11)) on X_{E0,E5}!!
    K11m = QuadUFD(-11)
    # Wait: check ALL 8 mu's of X_{E1, E5} over Q(sqrt(-11)) first (print ALL 8, including the 2 with ub >= 3!):
    # On X_{E1, E5}: facs = [(-1, 185), (1, 176), (2, -9)], ds = (11, 185, 1)!
    # Factor Q_1 = x^2 + 176 = 185*z1^2 -> a1=1, b1=176, d1=185, D=-11, m_rt=4, rk_num = 4*sqrt(-11) = (-4, 8) in Z[(1+sqrt(-11))/2]!
    rk_num = (-4, 8)
    assert K11m.mul(rk_num, rk_num) == (-176, 0)
    # Check x = 3 and x = -3:
    for xv in (3, -3):
        mu_x = K11m.sqfree(K11m.sub((xv, 0), rk_num))
        print(f"  X_{{E1,E5}} at x={xv:+d}: x - 4*sqrt(-11) -> sqfree mu = {mu_x}")

    # Convert C_01: 2035*Z^2 = (185 - x^2)*(x^2 + 176) to Weierstrass cubic using basepoint (x0 = 3, Z0 = 4)!!
    # Actually: set x = 3 + 1/t => 185 - x^2 = 176 - 6/t - 1/t^2, x^2 + 176 = 185 + 6/t + 1/t^2!
    # Easier: find the exact generators of E_4(11, 8) over Q using find_full_2selmer_generators_Q!
    # Wait: E_4(11, 8) has r1 = -376475, r2 = -734635 (from our CT run earlier: r1 = -376475, r2 = -734635, exact rank = 1!).
    # Wait: let's check how C_01: 2035*Z^2 = (185 - x^2)*(x^2 + 176) maps to E_J: Y^2 = T*(T - 2035*176)*(T + 2035*185)!
    # Note: on C_01, set u = x^2: 2035*Z^2 = (185 - u)*(u + 176). Wait: that's only degree 2 in u!
    # We need u = x^2 (a square!):
    #   Let T = 2035 * (185 - x^2) ... check:
    #   If X = -2035 * (185 - x^2) / x^2? Let's use the exact formula for Y^2 = c*(a1*x^2+b1)*(a2*x^2+b2):
    #   Set W = 2035 * Z / x^2, t = 1 / x^2:  W^2 = 2035 * (185*t - 1)*(176*t + 1)!
    #   Multiply by (2035*t)^2? Wait: multiply by t -> (t*W)^2 = 2035*t*(185*t - 1)*(176*t + 1)!
    #   NO! t = 1/x^2 IS ALREADY A SQUARE, so (W/x)^2 = 2035 * (1/x^2) * (185/x^2 - 1) * (176/x^2 + 1)!!
    #   Multiply by (2035 * 185 * 176)^2? No, set U = 2035 * 185 * 176 / x^2:
    #     2035 * (1/x^2) * (185/x^2 - 1) * (176/x^2 + 1) * (2035 * 185 * 176)^2
    #     = (2035 * 185 * 176 / x^2) * (2035*185*176/x^2 - 2035*176) * (2035*185*176/x^2 + 2035*185)
    #     * (1 / (2035*185*176))?? Wait:
    #     Let U = 185*176 / x^2:
    #     U * (U - 176) * (U + 185) = (185*176 / x^2) * (176*(185 - x^2)/x^2) * (185*(176 + x^2)/x^2)
    #       = (185^2 * 176^2 / x^6) * (185 - x^2)*(176 + x^2)
    #       = (185^2 * 176^2 / x^6) * 2035 * Z^2!!
    #     Now multiply BOTH sides by 2035^3 and set U_E = 2035 * U = 2035 * 185 * 176 / x^2, Y_E = 2035^2 * 185 * 176 * Z / x^3:
    #       Y_E^2 = U_E * (U_E - 2035*176) * (U_E + 2035*185)!!
    #   CHECK THAT!!
    #     Divide U_E by 4^2 = 16 (since 176 = 16*11!):
    #     Wait: 2035*176 = 358160 = 16 * 22385; 2035*185 = 376475!
    #     Wait: 376475 + 358160 = 734635!!
    #     SHIFT T_E = U_E + 2035*185 = U_E + 376475:
    #       Y_E^2 = (T_E - 376475) * (T_E - 734635) * T_E = T_E * (T_E - 376475) * (T_E - 734635)!!
    #   OH!! MY!! GOD!! THAT IS LITERALLY E_4(11, 8) (r1 = -376475, r2 = -734635) ON THE NOSE!!
    #   AND CHECK THE EXACT MAP FROM E_4(11, 8) BACK TO x^2:
    #     T_E - 376475 = U_E = 2035 * 185 * 176 / x^2!!
    #     =>  x^2 = 2035 * 185 * 176 / (T_E - 376475)!!
    #   NOW CHECK ALL 8 COSETS OF E_4(Q) / 2 E_4(Q)!!
    #   Wait: on E_4: Y^2 = T * (T - 376475) * (T - 734635):
    #     The 3 torsion points are T = 0, T = 376475, T = 734635!
    #     At x = 3: U_E = 2035*185*176 / 9 = 66259600/9 -> T_E = 66259600/9 + 376475 = 69647875/9!
    #     Check T_E, T_E - 376475, T_E - 734635 at x = 3:
    #       T_E - 376475 = 2035*185*176/9 = (11*185*185*16*11)/9 = 1 * (4*11*185/3)^2  => sqfree = 1!!
    #       T_E = 2035*185*(176+9)/9 = 2035*185*185/9 = 2035 * (185/3)^2             => sqfree = 2035!!
    #       T_E - 734635 = 2035*176*(185-9)/9 = 2035*176*176/9 = 2035 * (176/3)^2    => sqfree = 2035!!
    #   WAIT A SECOND!! LOOK AT THE Sel^2 TRIPLE OF P_deg(x=3) ON E_4(11, 8):
    #     (T_E, T_E - 376475, T_E - 734635) = (2035, 1, 2035)!!
    #   NOW CHECK IF P_deg(x=3) IS 2-SATURATED IN E_4(Q) (i.e. NOT IN 2*E_4(Q))!
    #   Compute the 4 torsion triples of E_4: r1 = -376475, r2 = -734635:
    r1, r2 = -376475, -734635
    e1, e2, e3 = 0, -r1, -r2  # 0, 376475, 734635
    tors_E4 = [
        (1, 1, 1),
        (sqfree_int((e1-e2)*(e1-e3)), sqfree_int(e1-e2), sqfree_int(e1-e3)),
        (sqfree_int(e2-e1), sqfree_int((e2-e1)*(e2-e3)), sqfree_int(e2-e3)),
        (sqfree_int(e3-e1), sqfree_int(e3-e2), sqfree_int((e3-e1)*(e3-e2))),
    ]
    print("  E_4(11, 8) torsion triples:", tors_E4)
    pdeg_tr = (2035, 1, 2035)
    print("  P_deg(x=3) triple:", pdeg_tr, "| in_torsion?", pdeg_tr in tors_E4)
    # Wait: ALSO check ALL 8 cosets generated by tors_E4 and P_deg — AND which ones have T_E - 376475 = square (i.e. middle entry == 1, needed for x^2 = const/(T_E - 376475) to be a SQUARE!!)!
    all8 = []
    for t in tors_E4:
        all8.append(("T", t))
        all8.append(("T+Pdeg", tuple(sqfree_int(t[i]*pdeg_tr[i]) for i in range(3))))
    print("  ALL 8 cosets of E_4(Q)/2E_4(Q) [remember middle entry = sqfree(T_E - 376475) MUST be 1 for x in Q!!]:")
    for lbl, tr in all8:
        print(f"    {lbl:8s}: {tr}  {'<-- ALLOWED (x in Q)!!' if tr[1] == 1 else ''}")

    # WAIT A SECOND!! CHECK THE MAP TO K = Q(sqrt(-11)) ON X_{E1, E5}!!
    # Look at the 2-isogeny from E_4 to E_4' or directly: on C_01, ONLY cosets with tr[1] == 1 occur!
    # Look at ALL 4 cosets with tr[1] == 1 (Wait: how many have tr[1] == 1?!)
    # AND check x - 4*sqrt(-11) on E_4(Q) at x = 3 AND at 2*P_deg (or T + P_deg)!!
    from genus5_decomposition import ec_add
    a_e4 = r1 + r2; b_e4 = r1 * r2
    Pdeg_E4 = (Fraction(69647875, 9), Fraction(2035**2 * 185 * 176 * 4, 27))
    # Verify Pdeg_E4 on Y^2 = X*(X + r1)*(X + r2) = X^3 + a_e4*X^2 + b_e4*X:
    assert Pdeg_E4[1]**2 == Pdeg_E4[0] * (Pdeg_E4[0] + r1) * (Pdeg_E4[0] + r2)
    T1 = (Fraction(0), Fraction(0))
    T2 = (Fraction(-r1), Fraction(0))
    T3 = (Fraction(-r2), Fraction(0))
    print("\n  Checking ALL small multiples n*P_deg + T on E_4(11, 8) that have x in Q:")
    cur = None
    for n in range(1, 5):
        cur = Pdeg_E4 if cur is None else ec_add(cur, Pdeg_E4, a_e4, b_e4)
        for tname, T in [("O", None), ("T1", T1), ("T2", T2), ("T3", T3)]:
            Q = cur if T is None else ec_add(cur, T, a_e4, b_e4)
            if Q is None or Q[0] == -r1: continue
            x2_val = Fraction(2035 * 185 * 176) / (Q[0] + r1)
            if x2_val > 0:
                sn = math.isqrt(x2_val.numerator); sd = math.isqrt(x2_val.denominator)
                if sn*sn == x2_val.numerator and sd*sd == x2_val.denominator:
                    xv = Fraction(sn, sd)
                    # Evaluate mu = sqfree(x - 4*sqrt(-11)) in K = Q(sqrt(-11))!
                    for sgn in (+1, -1):
                        px, qx = sgn * xv.numerator, xv.denominator
                        el = K11m.sub((px, 0), K11m.mul((qx, 0), rk_num))
                        mu = K11m.sqfree(K11m.mul((qx, 0), el))
                        # Also check Q_2(x) = 2*x^2 - 9 = sq?
                        q2 = 2 * xv * xv - 9
                        q2_sq = (q2 > 0 and math.isqrt(q2.numerator)**2 == q2.numerator and math.isqrt(q2.denominator)**2 == q2.denominator)
                        print(f"    {n}*P_deg + {tname:2s}: x = {sgn*xv} | mu(Q(sqrt(-11))) = {mu} | Q2=sq? {q2_sq}")


def test_Qsqrt185_h2():
    """Test K = Q(sqrt(185)) [class number h = 2, P_2 = (2, omega) non-principal of norm 2, O_K[1/2] = PID!]
    Wait: check ALL 8 mu's of (11, 8) X_{E1, E5} over Q(sqrt(-11)) first (including the 2 unprinted ones)!
    """
    print("\n" + "=" * 92)
    print("TEST A2: FULL TABLE OF ALL 8 mu's ON (11, 8) X_{E1, E5} / Q(sqrt(-11)) AND X_{E0, E5} / Q(sqrt(11))")
    print("=" * 92, flush=True)
    # Re-run ONLY (11,8) X_{E1,E5} K(-11) and X_{E0,E5} K(11) printing EVERY SINGLE mu!
    from sweep_cubic_ufd_covers_frontier import quad_2isog_selmer_ub
    sextics = dict((n, (C, f)) for n, C, f in get_all_10_sextics(11, 8))
    for sname, ds, k_idx, Dk in [("X_{E1,E5}", (11, 185, 1), 1, -11), ("X_{E0,E5}", (1, 185, 1), 1, 11)]:
        _, facs = sextics[sname]
        K = QuadUFD(Dk)
        ak, bk = facs[k_idx]; dk = ds[k_idx]
        m_rt = math.isqrt((-ak * bk) // Dk)
        rk_num = (-m_rt, 2 * m_rt) if (Dk % 4 == 1) else (0, m_rt)
        bad_rat_p = set([2]) | set(sp.factorint(abs(ak * dk * m_rt * Dk)).keys())
        all_gens = K.unit_gens + [Pi for p in sorted(bad_rat_p) for Pi, _ in K.primes_above(p)]
        target_N = sqfree_int(ak * dk)
        gen_norms = [sqfree_int(K.norm(g)) for g in all_gens]
        mus = set()
        for bits in itertools.product((0, 1), repeat=len(all_gens)):
            nm = 1
            for gn, bit in zip(gen_norms, bits):
                if bit: nm = sqfree_int(nm * gn)
            if nm != target_N: continue
            mu = (1, 0)
            for g, bit in zip(all_gens, bits):
                if bit: mu = K.mul(mu, g)
            mu = K.sqfree(mu)
            if Dk > 0:
                sD = math.sqrt(Dk)
                m1 = mu[0] + mu[1]*sD; m2 = mu[0] - mu[1]*sD
                if m1 > 0 and m2 < 0: continue
            # Conic filter:
            u0 = (2*mu[0]+mu[1]) if Dk % 4 == 1 else 2*mu[0]
            u1 = mu[1] if Dk % 4 == 1 else 2*mu[1]
            if u1 == 0:
                ok_c = True
            else:
                Ac, Bc, Cc = 1, -4*K.norm(mu), 8*m_rt*u1
                if (Ac>0 and Bc>0 and Cc>0) or (Ac<0 and Bc<0 and Cc<0): ok_c = False
                else:
                    bp = set([2]) | set(sp.factorint(abs(Bc)).keys()) | set(sp.factorint(abs(Cc)).keys())
                    ok_c = all(hilbert_symbol_qp(-Ac*Cc, -Bc*Cc, p) == 1 for p in bp)
            if ok_c: mus.add(mu)
        print(f"\n  (11, 8) {sname} drop Q{k_idx} over Q(sqrt({Dk})): {len(mus)} surviving mus:")
        other_js = [j for j in range(3) if j != k_idx]
        for mu in sorted(mus):
            pubs = []
            for j in other_js:
                aj, bj = facs[j]; dj = ds[j]
                md = K.mul(mu, (dj, 0))
                A_K = K.mul((2*aj, 0), K.mul(rk_num, md))
                B_K = K.mul((aj*ak*(ak*bj - aj*bk), 0), K.mul(md, md))
                ub, s1, s2 = quad_2isog_selmer_ub(K, A_K, B_K)
                pubs.append((j, ub, s1, s2))
            print(f"    mu={str(mu):14s} (N={K.norm(mu):6d}) -> {pubs}", flush=True)


if __name__ == "__main__":
    check_11_8_E4_filter()
    test_Qsqrt185_h2()
