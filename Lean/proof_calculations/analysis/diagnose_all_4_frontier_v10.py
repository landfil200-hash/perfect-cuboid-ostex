#!/usr/bin/env python3
"""
Fast targeted diagnostic for all 4 open S <= 200 frontier fibers:
  1. (10, 1) [S=101, q=5]: unit-balancing Orb1, checking C2d_11i hit & exact P_deg coords,
     and verifying complete C12 = E5 pinning of all gamma1 twists.
  2. (11, 8) [S=185, q=11]: 3-center L-rank ub of pinned Orb2 over L=Q(i, sqrt(11)),
     plus checking C23=E0 pinning of H21 over Q(sqrt(11)).
  3. (14, 1) [S=197, q=7]: verifying complete C23=E0 pinning of H21 over Q(sqrt(7)).
  4. (13, 4) [S=185, q=26]: checking all 4 quotients containing rank-1 E2 and CT on E4, E5.
"""
import math, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from biquad_ufd_descent import BiquadUFD


def diag_10_1():
    print("=" * 80)
    print("1. FIBER (10, 1) [S=101, q=5]: Unit-balancing Orb1 & C2d_11i hit")
    print("=" * 80)
    L = BiquadUFD(5)
    u, v, q, m = 10, 1, 5, 2
    S, A = 101, 40
    sq = L.mul(L.from_int(m), L.sqrt_q)
    isq = L.mul(L.I, sq)
    r1, r2 = L.from_Qi(0, A), L.from_Qi(0, -A)
    r3 = L.mul(L.from_int(2 * (u - v)), sq)
    r4 = L.neg(r3)
    r5 = L.mul(L.from_int(2 * (u + v)), isq)
    r6 = L.neg(r5)
    x_deg = L.from_int(2 * (u * u - v * v))  # 198
    c1, c2, c3, c4 = r5, r6, r2, r4
    d1, d2 = r1, r3

    gam = L.mul(L.sub(x_deg, d1), L.sub(x_deg, d2))
    facs_g, u_g = L.factor(gam)
    gam_sf = u_g
    for Pi, ex in facs_g.items():
        if ex & 1:
            gam_sf = L.mul(gam_sf, Pi)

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

    print("  Original R1 =", R1, "embs =", [round(abs(z), 2) for z in L._embeddings(R1)])
    print("  Original R2 =", R2, "embs =", [round(abs(z), 2) for z in L._embeddings(R2)])

    # Check unit-balancing by phi^{2k}!
    phi = L.eta
    for k in range(-4, 5):
        if k >= 0:
            u2k = L.pow(phi, 2 * k)
            r1k, r2k = L.mul(R1, u2k), L.mul(R2, u2k)
        else:
            u2k = L.pow(phi, -2 * k)
            r1k, r2k = L.div_exact(R1, u2k), L.div_exact(R2, u2k)
        t2_sum = sum(abs(z)**2 for z in L._embeddings(r1k)) + sum(abs(z)**2 for z in L._embeddings(r2k))
        print(f"    k={k:+d} (phi^{2*k:+d}): R1={r1k}, R2={r2k} | T2_sum={t2_sum:.1f}")

    # Check what point C2d_11i hit (u=(1,-2,-2,2), v=(1,0,0,0), w=(33,-12,21,12)) gives on E!
    # First check Center 2 coefficients in solve_10_1_orb1_selmer2.py
    s1_c2 = L.neg(R2)
    s2_c2 = L.sub(R1, R2)
    a_c2, b_c2 = L.minimize_ab(L.add(s1_c2, s2_c2), L.mul(s1_c2, s2_c2))
    a_h2, b_h2 = L.minimize_ab(L.mul((-2, 0, 0, 0), a_c2), L.sub(L.mul(a_c2, a_c2), L.mul((4, 0, 0, 0), b_c2)))
    print("  Original a_c2 =", a_c2, "b_c2 =", b_c2)
    print("  Original a_h2 =", a_h2, "b_h2 =", b_h2)
    # Check what (u,v,w) on C2d_11i solves:
    uu, vv, ww = (1, -2, -2, 2), (1, 0, 0, 0), (33, -12, 21, 12)
    lhs = L.mul(ww, ww)
    b1_t, a_t, b2_t = (0, 0, 11, 0), (-188, 16, 62, -160), (-220, 0, 1089, 0)
    u2, u4 = L.mul(uu, uu), L.pow(uu, 4)
    v2, v4 = L.mul(vv, vv), L.pow(vv, 4)
    rhs = L.add(L.mul(b1_t, u4), L.add(L.mul(a_t, L.mul(u2, v2)), L.mul(b2_t, v4)))
    print("  C2d_11i check lhs == rhs:", lhs == rhs)
    # Map (X_hat = b1_t * u^2 / v^2, Y_hat = b1_t * u * w / v^3) via dual isogeny to E (Center 2)!
    # Note a_t = i * a_h2? Let's check ratio a_t / a_h2!
    print("  i * a_h2 =", L.mul(L.I, a_h2), "vs a_t =", a_t)
    print("  (-1) * b_h2 =", L.neg(b_h2), "vs b1_t * b2_t =", L.mul(b1_t, b2_t))

    # Also check exact coordinates of P_deg on E: Y^2 = X*(X + R1)*(X + R2)!
    # Recall transformation from quartic y^2 = gam*(x-c1)(x-c2)(x-c3)(x-c4) to Y^2 = X*(X+R1)*(X+R2):
    #   Map c1 -> infinity: t = (c4-c1)*(x-c2) / ((c4-c2)*(x-c1)) ?? Wait: check standard cross-ratio!
    #   Set z = (x - c4) / (x - c1):
    #     z(c4) = 0, z(c1) = inf, z(c3) = (c3-c4)/(c3-c1), z(c2) = (c2-c4)/(c2-c1).
    #   Multiply z by (c3-c1)*(c2-c1)*gam? Wait:
    #     (x-c2)/(x-c1) = (z*(c1-c2) + (c4-c2)) / (c4-c1) ...
    #     Let X_0 = gam * (c3-c1) * (c2-c1) * (x-c4) / (x-c1) ?? Check X_0 + R1 = 0 at x=c3, X_0 + R2 = 0 at x=c2!
    #     Wait: at x=c3, (c3-c4)/(c3-c1) * (c3-c1)*(c2-c1) = -(c4-c3)*(c2-c1) = -R1/gam!!
    #     At x=c2, (c2-c4)/(c2-c1) * (c3-c1)*(c2-c1) = -(c4-c2)*(c3-c1) = -R2/gam!!
    #   EXACT FORMULA: X_unmin = gam * (c3-c1) * (c2-c1) * (x-c4) / (x-c1)!!
    #   (And divide by whatever Pi^2 factors we removed from R1, R2!)
    R1_orig = L.mul(gam_sf, L.mul(L.sub(c4, c3), L.sub(c2, c1)))
    scale_sq = L.div_exact(R1_orig, R1)
    print("  scale_sq removed from R1, R2:", scale_sq, "norm=", L.norm(scale_sq))

    # Compute X(P_deg) = X_unmin / scale_sq as rational tuple in L:
    num = L.mul(gam_sf, L.mul(L.sub(c3, c1), L.mul(L.sub(c2, c1), L.sub(x_deg, c4))))
    den = L.mul(scale_sq, L.sub(x_deg, c1))
    # Reduce num/den by gcd in O_L:
    g_nd = math.gcd(L.norm(num), L.norm(den))
    for p in sorted(sp.factorint(g_nd).keys()):
        for Pi, _ in L.primes_above(p):
            while True:
                qn, qd = L.div_exact(num, Pi), L.div_exact(den, Pi)
                if qn is None or qd is None:
                    break
                num, den = qn, qd
    print("  P_deg: X = num / den with num =", num, "den =", den)
    # Check Center 2 coordinate X_2 = X + R2 = (num + R2*den) / den:
    num2 = L.add(num, L.mul(R2, den))
    print("  P_deg on Center 2: X_2 = num2 / den with num2 =", num2, "den =", den)
    print("  Embs of num2:", [round(abs(z), 2) for z in L._embeddings(num2)], "den:", [round(abs(z), 2) for z in L._embeddings(den)])


def diag_11_8():
    print("\n" + "=" * 80)
    print("2. FIBER (11, 8) [S=185, q=11]: Pinned Orb2 over L = Q(i, sqrt(11))")
    print("=" * 80)
    t0 = time.time()
    L = BiquadUFD(11)
    u, v, q, m = 11, 8, 11, 4
    S, A = 185, 352
    sq = L.mul(L.from_int(m), L.sqrt_q)
    isq = L.mul(L.I, sq)
    r1, r2 = L.from_Qi(0, A), L.from_Qi(0, -A)
    r3 = L.mul(L.from_int(2 * (u - v)), sq)
    r4 = L.neg(r3)
    r5 = L.mul(L.from_int(2 * (u + v)), isq)
    r6 = L.neg(r5)
    x_deg = L.from_int(2 * (u * u - v * v))

    # Orb2_drop(r1, r5): c=(r3, r4, r2, r6), d=(r1, r5) — pinned by rank-1 C13=E4!
    c1, c2, c3, c4 = r3, r4, r2, r6
    d1, d2 = r1, r5
    R1_0 = L.mul(L.sub(c4, c3), L.sub(c2, c1))
    R2_0 = L.mul(L.sub(c4, c2), L.sub(c3, c1))
    for tag, xv in [("+x_deg", x_deg), ("-x_deg", L.neg(x_deg))]:
        gam = L.mul(L.sub(xv, d1), L.sub(xv, d2))
        facs_g, u_g = L.factor(gam)
        gam_sf = u_g
        for Pi, ex in facs_g.items():
            if ex & 1:
                gam_sf = L.mul(gam_sf, Pi)
        R1 = L.mul(gam_sf, R1_0)
        R2 = L.mul(gam_sf, R2_0)
        best, details = L.three_center_rank_ub(R1, R2, f"11_8_Orb2_{tag}")
        print(f"  Orb2_drop(r1,r5) {tag}: 3-center L_ub = {best}  centers={details} ({time.time()-t0:.1f}s)", flush=True)


def diag_13_4():
    print("\n" + "=" * 80)
    print("3. FIBER (13, 4) [S=185, q=26]: Checking quotients containing rank-1 E2")
    print("=" * 80)
    u, v = 13, 4
    S = u*u + v*v  # 185 = 5 * 37
    A = 4*u*v      # 208
    print(f"  u={u}, v={v}, S={S}=5*37, A={A}, 2uv={2*u*v}=4*26")
    # Check splitting fields of all 4 genus-2 quotients containing E2:
    # 1. X_{E1, E2}: (x^2 - 1)*(S - (u-v)^2 x^2)*((u+v)^2 x^2 - S) -> splits over Q(sqrt(185)) [h(185)=2!]
    # 2. X_{E0, E2}: (x^2 + A^2)*(x^2 - 2A(u-v)^2)*(x^2 + 2A(u+v)^2) -> splits over Q(i, sqrt(26)) [h(26)=2, h(-26)=6!]
    # 3. X_{E2, E5}: 2AS*(S - x^2)*(2x^2 - S)*((u+v)^2 x^2 - 2uvS) -> roots: +-sqrt(S), +-sqrt(S/2), +-sqrt(2uvS)/(u+v)
    #                Note 2uvS = 4*26*185 -> splits over Q(sqrt(185), sqrt(2), sqrt(13))
    # 4. X_{E2, E4}: 2AS*(x^2 - S)*(2x^2 - S)*((u-v)^2 x^2 + 2uvS) -> roots: +-sqrt(S), +-sqrt(S/2), +-sqrt(-2uvS)/(u-v)
    #
    # WAIT A SECOND! Look at the QUADRATIC SUBFIELDS of X_{E1, E2}, X_{E0, E2}, X_{E2, E4}, X_{E2, E5}!!
    # Specifically, on X_{E2, E5} and X_{E2, E4}:
    #   Factor (S - x^2) has roots +-sqrt(185) in Q(sqrt(185))
    #   Factor (2x^2 - S) has roots +-sqrt(370)/2 in Q(sqrt(370))
    #   WAIT: What about E2 ITSELF?! E2 is the elliptic curve:
    #     y^2 = D^2 = S*(w^4 + A^2) - A^2*w^2 (quartic in w with roots in Q(sqrt(185))?!)
    #   Check the discriminant of S*w^4 - A^2*w^2 + S*A^2:
    #     disc_w2 = A^4 - 4*S^2*A^2 = A^2*(A^2 - 4*S^2) = A^2*(16u^2v^2 - 4(u^2+v^2)^2)
    #             = -4*A^2*(u^2 - v^2)^2!!
    #   WAIT A SECOND!! ON E2: D^2 = S*w^4 - A^2*w^2 + S*A^2:
    #     Wait: let z = w^2: S*z^2 - A^2*z + S*A^2 has discriminant -4*A^2*(u^2-v^2)^2 = -SQUARE!!
    #     So over Q(i), S*z^2 - A^2*z + S*A^2 SPLITS INTO TWO QUADRATIC FACTORS:
    #       S*w^4 - A^2*w^2 + S*A^2 = S*(w^2 - r_+)*(w^2 - r_-) where r_+- = A*(A +- 2i(u^2-v^2)) / (2S)!!
    #     WAIT: Check if r_+ is a square in Q(i, sqrt(S)) or Q(i)!
    #     (u+iv)^2 = (u^2-v^2) + 2iuv = (u^2-v^2) + i*A/2
    #     => A + 2i(u^2-v^2) = 2i*((u^2-v^2) - i*A/2) = 2i*(u - iv)^2!!
    #     OH!! MY!! GOD!!
    #     S*w^4 - A^2*w^2 + S*A^2 = S*(w^2 - i*A*(u-iv)^2/S)*(w^2 + i*A*(u+iv)^2/S)!!
    #     AND notice S = (u+iv)(u-iv)!!
    #     SO: i*A*(u-iv)^2 / S = i*A*(u-iv)/(u+iv) = i*A*(u-iv)^2 / S!
    #     AND what is (1+i)^2 = 2i => i*A = 4*i*u*v = 2*u*v*(1+i)^2!
    #     So the 4 roots of D^2 = 0 are w = +- (1+i)*(u-iv)*sqrt(2uv/S) ... wait:
    #     Let's also check E4, E5, E1, E0 on (13, 4) for Cassels-Tate drops (4 -> 2 or 2 -> 0?) AND check the
    #     ACTUAL analytic ranks / L-values of E1, E2, E0, E4, E5 on (13, 4)!!
    # Let's print exact 2-torsion models of E1, E2, E0, E4, E5 on (13, 4) using audit_series_101_to_200.py!
    from audit_series_101_to_200 import get_5_curves
    curves = get_5_curves(13, 4)
    for name, (a_c, b_c) in curves.items():
        print(f"  {name}: a={a_c}, b={b_c}, a^2-4b={sp.factorint(abs(a_c*a_c - 4*b_c))}")


if __name__ == "__main__":
    diag_10_1()
    diag_11_8()
    diag_13_4()
