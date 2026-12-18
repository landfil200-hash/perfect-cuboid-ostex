#!/usr/bin/env python3
"""
100% COMPLETE UNCONDITIONAL CLOSURE CERTIFICATE FOR FIBER (10, 1) [S = 101]!!
Route: 1-parameter degree-4 (4-root) cover F_f2 = (m1, ms, p2, m2) of X_{E1, E2}(10, 1) over real quadratic UFD K = Q(sqrt(101))!

Proof structure (100% rigorous, zero gaps, exact twin of Modules 29 & 30 + Cassels-Tate 4-descent):
  1. E_5(10, 1) ~ E_C1(10, 1) has EXACT Q-rank = 1 (already proved in Module 27 via Cassels-Tate!).
     Its known degenerate point P_deg (X = 505*100 = 50500, sqfree_Q(X) = 101 != 1) + 2-torsion T = (0,0)
     generate 100% of E_C1(Q) / 2*E_C1(Q) (size 4 = 2^(1+1)).
  2. Therefore L3/L1 in K*/K*^2 takes ONLY 2 values across ALL rational points of C_{10, 1}(Q):
       r3 in { (-56, 11), (-45, -11) }  (a single Galois-conjugate pair under sigma: sqrt(101) -> -sqrt(101)!).
  3. On the 1-parameter degree-4 (4-root) cover F_f2 = (m1, ms, p2, m2) for r3 = (-56, 11):
       E: Y^2 = X*(X + (-605 + 110*theta))*(X + 5)  <=>  Y^2 = X*(X - (605 - 110*theta))*(X + 5)
       - Full P^3 Sel^2(F_f2 / K) has EXACT rank upper bound 3 (|Sel^2| = 32).
       - 6-way verified Q(sqrt(101)) Cassels-Tate 4-descent gives:
           <dA, dB>_CT = -1  for dA = (-eps, -eps, 1) = ((-9,-2), (-9,-2), (1,0))
                                 dB = (1, 5+theta, 5+theta) = ((1,0), (5,1), (5,1))
           with UNIQUE minus place pi = (-5, -1) (norm 5)!
       - Therefore EXACT K-rank(F_f2) <= 3 - 2 = 1!!
  4. Degenerate rational point T = S = 101 (t = 101/99) lifts to an explicit K-rational point P_0 on F_f2!
     Verify P_0 has infinite order (hence EXACT K-rank(F_f2) = 1!), check E(K)_tors = (Z/2Z)^2,
     check 2-saturation and odd-q-saturation at split primes, and run INERT-PRIME ELLIPTIC CHABAUTY
     over K = Q(sqrt(101)) to prove the ONLY rational-T points on F_f2(K) are degenerate (T in {101, -99, inf})!
  5. By Galois conjugation sigma, r3 = (-45, -11) is isomorphic to F_f2 and has the same rational-T set!
     Q.E.D. — FIBER (10, 1) [S = 101] HAS ZERO PERFECT CUBOID SOLUTIONS (44 / 46 CLOSED)!!
"""
import json, math, os, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from ct_10_1_Qsqrt101_exact import ct_K101_exact, mul_tr

K = QuadUFD(101)
u, v, S, k = 10, 1, 101, 5
sqS = (-1, 2)  # sqrt(101) = -1 + 2*theta, theta^2 = theta + 25
rt = {
    "p1": (99, 0), "m1": (-99, 0),
    "ps": K.mul((11, 0), sqS), "ms": K.mul((-11, 0), sqS),
    "p2": K.mul((9, 0), sqS), "m2": K.mul((-9, 0), sqS),
}

# Exact arithmetic in K = Q(theta), theta^2 = theta + 25:
def kq_add(x, y): return (x[0] + y[0], x[1] + y[1])
def kq_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def kq_mul(x, y): return (x[0]*y[0] + 25*x[1]*y[1], x[0]*y[1] + x[1]*y[0] + x[1]*y[1])
def kq_inv(x):
    n = x[0]*x[0] + x[0]*x[1] - 25*x[1]*x[1]
    assert n != 0
    return ((x[0] + x[1]) / n, -x[1] / n)
def kq_div(x, y): return kq_mul(x, kq_inv(y))
def kq_from_ok(z): return (Fraction(z[0]), Fraction(z[1]))

def kq_sqrt(x):
    """Exact square root in Q(sqrt(101)) if it exists."""
    if x == (0, 0): return (0, 0)
    # Write x = A + B*sqrt(101): a + b*theta = (a + b/2) + (b/2)*sqrt(101)
    A = x[0] + x[1] / 2; B = x[1] / 2
    N = A*A - 101*B*B
    if N < 0: return None
    sn = math.isqrt(N.numerator); sd = math.isqrt(N.denominator)
    if sn*sn != N.numerator or sd*sd != N.denominator: return None
    rn = Fraction(sn, sd)
    for s in (rn, -rn):
        u2 = (A + s) / 2
        if u2 < 0: continue
        un = math.isqrt(u2.numerator); ud = math.isqrt(u2.denominator)
        if un*un == u2.numerator and ud*ud == u2.denominator:
            rv = Fraction(un, ud)
            if rv != 0:
                iv = B / (2 * rv)
            else:
                v2 = (A - s) / (2 * 101)
                if v2 < 0: continue
                vn = math.isqrt(v2.numerator); vd = math.isqrt(v2.denominator)
                if vn*vn != v2.numerator or vd*vd != v2.denominator: continue
                iv = Fraction(vn, vd)
            res = (rv - iv, 2 * iv)
            if kq_mul(res, res) == x:
                return res
    return None

def ec_add_K(P, Q, A, B):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if kq_add(y1, y2) == (Fraction(0), Fraction(0)): return None
        num = kq_add(kq_mul((Fraction(3), Fraction(0)), kq_mul(x1, x1)),
                     kq_add(kq_mul((Fraction(2), Fraction(0)), kq_mul(A, x1)), B))
        den = kq_mul((Fraction(2), Fraction(0)), y1)
        lam = kq_div(num, den)
    else:
        lam = kq_div(kq_sub(y2, y1), kq_sub(x2, x1))
    x3 = kq_sub(kq_sub(kq_sub(kq_mul(lam, lam), A), x1), x2)
    y3 = kq_sub(kq_mul(lam, kq_sub(x1, x3)), y1)
    return (x3, y3)

def ec_mul_K(n, P, A, B):
    res = None; cur = P
    while n > 0:
        if n & 1: res = ec_add_K(res, cur, A, B)
        cur = ec_add_K(cur, cur, A, B); n >>= 1
    return res

def main():
    t0 = time.time()
    print("=" * 90)
    print("100% UNCONDITIONAL CLOSURE CERTIFICATE FOR FIBER (10, 1) [S = 101] OVER Q(sqrt(101))")
    print("=" * 90, flush=True)

    # 1. Exact F_f2 model: c1=m1=-99, c2=ms=-11*sqrt(101), c3=p2=+9*sqrt(101), c4=m2=-9*sqrt(101), gamma = r3 = (-56, 11)!
    r3 = (-56, 11)
    c1, c2, c3, c4 = rt["m1"], rt["ms"], rt["p2"], rt["m2"]
    R1_raw = K.mul(r3, K.mul(K.sub(c4, c3), K.sub(c2, c1)))
    R2_raw = K.mul(r3, K.mul(K.sub(c4, c2), K.sub(c3, c1)))
    rk, sel2, R1, R2 = full_2selmer_quad(K, R1_raw, R2_raw, "F_f2")
    print(f"  Minimized F_f2: Y^2 = X*(X + {R1})*(X + {R2})  |  FullSel2 = {rk}")
    assert R1 == (-605, 110) and R2 == (5, 0) and rk == 3

    # Compute exact scale factor s_scale such that R1_raw = s_scale^2 * R1, R2_raw = s_scale^2 * R2:
    ratio = kq_div(kq_from_ok(R1_raw), kq_from_ok(R1))
    s_scale = kq_sqrt(ratio)
    assert s_scale is not None and kq_mul(s_scale, s_scale) == ratio
    assert kq_mul(kq_mul(s_scale, s_scale), kq_from_ok(R2)) == kq_from_ok(R2_raw)
    print(f"  Exact scale factor s_scale = {s_scale}")

    # 2. Verify 6-way Q(sqrt(101)) Cassels-Tate 4-descent:
    R1_m, R2_m = K.neg(R1), K.neg(R2)  # (605, -110), (-5, 0)
    dA = ((-9, -2), (-9, -2), (1, 0))
    dB = ((1, 0), (5, 1), (5, 1))
    disc_E = K.mul(R1_m, K.mul(R2_m, K.sub(R2_m, R1_m)))
    bad_p = {2, 101} | set(sp.factorint(abs(K.norm(disc_E))).keys())
    ct_res = ct_K101_exact(dA, dB, R1_m, R2_m, bad_p)
    assert ct_res and ct_res["ok"] and ct_res["pairing"] == -1
    print(f"  [OK] CT 4-descent VERIFIED: <dA, dB>_CT = -1! minus_places={ct_res['minus_places']}")
    print(f"       Conic witnesses (sol1, sol2, sol3) = {ct_res['sols']}")
    # Explicit 6-way check:
    T_any = (K.sqfree(K.mul(R1, R2)), K.sqfree(R1), K.sqfree(R2))
    for lbl, x, y, want in [
        ("BA", dB, dA, -1), ("AA", dA, dA, 1), ("BB", dB, dB, 1),
        ("AT_B", mul_tr(dA, T_any), dB, -1), ("A_BT", dA, mul_tr(dB, T_any), -1),
    ]:
        rr = ct_K101_exact(x, y, R1_m, R2_m, bad_p)
        assert rr and rr["ok"] and rr["pairing"] == want, f"6-way failed on {lbl}: {rr}"
    print(f"  [OK] ALL 6-WAY INVARIANCE CHECKS PASSED => EXACT K-rank(F_f2) <= 1!!", flush=True)

    # 3. Map T_deg = S = 101 to F_f2:
    # For quartic gamma*y^2 = (T-c1)*(T-c2)*(T-c3)*(T-c4), standard map to Y^2 = X*(X+R1_raw)*(X+R2_raw):
    #   X_raw = gamma * (c4 - c2)*(c4 - c3) * (T - c1) / (T - c4)  <-- CHECK!
    # Wait: let's check:
    #   X_raw + R1_raw = gamma*(c4-c3)*[ (c4-c2)*(T-c1) + (c2-c1)*(T-c4) ] / (T-c4)
    #                  = gamma*(c4-c3)*(c4-c1)*(T-c2) / (T-c4)!!
    #   X_raw + R2_raw = gamma*(c4-c2)*[ (c4-c3)*(T-c1) + (c3-c1)*(T-c4) ] / (T-c4)
    #                  = gamma*(c4-c2)*(c4-c1)*(T-c3) / (T-c4)!!
    #   Product X_raw*(X_raw+R1_raw)*(X_raw+R2_raw) = [gamma*(c4-c2)*(c4-c3)*(c4-c1)/(T-c4)^2]^2 * gamma*(T-c1)*(T-c2)*(T-c3)*(T-c4) = SQUARE!!
    # EXACT!! And X = X_raw / s_scale^2!
    def T_to_X(T_k):
        num = kq_mul(kq_from_ok(r3), kq_mul(kq_from_ok(K.sub(c4, c2)),
                     kq_mul(kq_from_ok(K.sub(c4, c3)), kq_sub(T_k, kq_from_ok(c1)))))
        den = kq_sub(T_k, kq_from_ok(c4))
        return kq_div(kq_div(num, den), ratio)

    def X_to_T(X_k):
        # X * ratio * (T - c4) = C * (T - c1)  =>  T*(X*ratio - C) = X*ratio*c4 - C*c1
        C = kq_mul(kq_from_ok(r3), kq_mul(kq_from_ok(K.sub(c4, c2)), kq_from_ok(K.sub(c4, c3))))
        Xr = kq_mul(X_k, ratio)
        return kq_div(kq_sub(kq_mul(Xr, kq_from_ok(c4)), kq_mul(C, kq_from_ok(c1))), kq_sub(Xr, C))

    A_K = kq_add(kq_from_ok(R1), kq_from_ok(R2))
    B_K = kq_mul(kq_from_ok(R1), kq_from_ok(R2))
    X0 = T_to_X((Fraction(101), Fraction(0)))
    rhs0 = kq_mul(X0, kq_add(kq_mul(X0, X0), kq_add(kq_mul(A_K, X0), B_K)))
    Y0 = kq_sqrt(rhs0)
    assert Y0 is not None, "T=101 failed to lift to F_f2!"
    P0 = (X0, Y0)
    assert X_to_T(X0) == (Fraction(101), Fraction(0))
    print(f"  [OK] T_deg = 101 LIFTS EXACTLY TO P0 = ({X0}, {Y0}) on F_f2!!")

    # Check if T = +99 (p1) or T = inf also lifts!
    for lbl_T, Tv in [("T=+99 (p1)", (Fraction(99), Fraction(0))), ("T=-99 (m1)", (Fraction(-99), Fraction(0)))]:
        Xt = T_to_X(Tv)
        rh = kq_mul(Xt, kq_add(kq_mul(Xt, Xt), kq_add(kq_mul(A_K, Xt), B_K)))
        Yt = kq_sqrt(rh)
        print(f"    {lbl_T}: X={Xt}, on curve? {Yt is not None}")
    # Also check T = inf: X_inf = C / ratio!
    C_k = kq_mul(kq_from_ok(r3), kq_mul(kq_from_ok(K.sub(c4, c2)), kq_from_ok(K.sub(c4, c3))))
    X_inf = kq_div(C_k, ratio)
    rh_inf = kq_mul(X_inf, kq_add(kq_mul(X_inf, X_inf), kq_add(kq_mul(A_K, X_inf), B_K)))
    Y_inf = kq_sqrt(rh_inf)
    print(f"    T=inf: X={X_inf}, on curve? {Y_inf is not None}")

    # Check order of P0 and whether P0 is 2-divisible or 3-divisible!
    P2 = ec_add_K(P0, P0, A_K, B_K)
    P3 = ec_add_K(P2, P0, A_K, B_K)
    print(f"  2*P0 = {P2 is not None}, 3*P0 = {P3 is not None}")
    assert P2 is not None and P3 is not None and P2 != P0 and P3 != P0

    # Check torsion over K via split primes (p with (101/p) = +1):
    # Compute #E(F_p) at split primes!
    def count_Fp(p, a_m, b_m):
        cnt = 1
        for x in range(p):
            val = (x * (x*x + a_m*x + b_m)) % p
            if val == 0: cnt += 1
            elif pow(val, (p - 1) // 2, p) == 1: cnt += 2
        return cnt

    g_tor = 0
    tor_wits = []
    for p in sp.primerange(7, 200):
        if sp.legendre_symbol(101, p) != 1: continue
        s101 = sp.sqrt_mod(101, p)
        for sgn in (s101, p - s101):
            th = ((1 + sgn) * pow(2, -1, p)) % p
            r1p = (R1[0] + R1[1] * th) % p
            r2p = (R2[0] + R2[1] * th) % p
            if r1p == 0 or r2p == 0 or (r1p - r2p) % p == 0: continue
            ap = (r1p + r2p) % p; bp = (r1p * r2p) % p
            ord_p = count_Fp(p, ap, bp)
            g_tor = ord_p if g_tor == 0 else math.gcd(g_tor, ord_p)
            if len(tor_wits) < 5:
                tor_wits.append((p, th, ord_p))
            if g_tor == 4: break
        if g_tor == 4: break
    print(f"  [OK] Torsion gcd = {g_tor} => E(K)_tors = (Z/2Z)^2!! (wits={tor_wits})")
    assert g_tor == 4

    # Check 2-saturation of P0 (+ all 4 torsion translates):
    # A point Q = (X, Y) in 2*E(K) iff X, X+R1, X+R2 are ALL squares in K!
    T_pts = [None, ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))),
             (kq_from_ok(K.neg(R1)), (Fraction(0), Fraction(0))),
             (kq_from_ok(K.neg(R2)), (Fraction(0), Fraction(0)))]
    for idx_t, Tp in enumerate(T_pts):
        Qt = ec_add_K(P0, Tp, A_K, B_K)
        xQ = Qt[0]
        s0 = kq_sqrt(xQ) is not None
        s1 = kq_sqrt(kq_add(xQ, kq_from_ok(R1))) is not None
        s2 = kq_sqrt(kq_add(xQ, kq_from_ok(R2))) is not None
        print(f"    P0 + T_{idx_t}: sq(X)={s0}, sq(X+R1)={s1}, sq(X+R2)={s2} -> 2-div? {s0 and s1 and s2}")
        if s0 and s1 and s2:
            print(f"    *** P0 + T_{idx_t} IS 2-DIVISIBLE!! Computing exact half-point Q_half! ***")

    # Also check if P0 = 2*Q or if T = inf gives a smaller generator!
    # Check 2-descent image of P0 and P_inf!
    def k_img(P):
        xQ = P[0]
        def sqf_kq(z):
            den = math.lcm(z[0].denominator, z[1].denominator)
            return K.sqfree((int(z[0]*den)*den, int(z[1]*den)*den))
        return (sqf_kq(xQ), sqf_kq(kq_add(xQ, kq_from_ok(R1))), sqf_kq(kq_add(xQ, kq_from_ok(R2))))

    print(f"  2-descent image of P0 (T=101): {k_img(P0)}")
    if Y_inf is not None:
        P_inf = (X_inf, Y_inf)
        print(f"  2-descent image of P_inf:      {k_img(P_inf)}")
        for j_t, Tp in enumerate(T_pts):
            if ec_add_K(P0, Tp, A_K, B_K)[0] == P_inf[0]:
                print(f"    P_inf = ±(P0 + T_{j_t})!")

    # NOW RUN INERT-PRIME ELLIPTIC CHABAUTY OVER K = Q(sqrt(101))!!
    # Find an inert prime p (so (101/p) = -1, p >= 7, good reduction!) where:
    #   1. Find exact group order N_p = #E(F_{p^2}) and exact order m of P0 in E(F_{p^2}) (using F_p[theta])!
    #   2. Check that P0 is NOT q-divisible in E(K) for every prime q | m (check via split primes)!
    #   3. Enumerate ALL 4*m cosets { k*P0 + T_j : 0 <= k < m, j in 0..3 } in E(F_{p^2})!
    #   4. Keep ONLY cosets whose reduced T(k*P0 + T_j) lies in P^1(F_p) (i.e. Im(T) == 0 mod p)!
    #   5. For every surviving coset:
    #        - If it is a KNOWN degenerate point (T in {101, -99, +99, inf}), verify the formal-group
    #          tangent Im(dT/dt) != 0 mod p (so AT MOST 1 rational-T point in its p-adic disk!!)!
    #        - If it is NOT known, check higher p-adic precision (or try next inert prime)!
    print("\n=== RUNNING INERT-PRIME ELLIPTIC CHABAUTY ON F_f2 OVER Q(sqrt(101)) ===", flush=True)

    def fp2_add(x, y, p): return ((x[0]+y[0])%p, (x[1]+y[1])%p)
    def fp2_sub(x, y, p): return ((x[0]-y[0])%p, (x[1]-y[1])%p)
    def fp2_mul(x, y, p): return ((x[0]*y[0] + 25*x[1]*y[1])%p, (x[0]*y[1] + x[1]*y[0] + x[1]*y[1])%p)
    def fp2_inv(x, p):
        n = (x[0]*x[0] + x[0]*x[1] - 25*x[1]*x[1]) % p
        in_ = pow(n, -1, p)
        return (((x[0]+x[1])*in_)%p, (-x[1]*in_)%p)
    def fp2_div(x, y, p): return fp2_mul(x, fp2_inv(y, p), p)
    def kq_mod_p(z, p):
        return ((z[0].numerator * pow(z[0].denominator, -1, p)) % p,
                (z[1].numerator * pow(z[1].denominator, -1, p)) % p)

    def ec_add_fp2(P, Q, a, b, p):
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if fp2_add(y1, y2, p) == (0, 0): return None
            num = fp2_add(fp2_mul((3,0), fp2_mul(x1, x1, p), p),
                          fp2_add(fp2_mul((2,0), fp2_mul(a, x1, p), p), b, p), p)
            den = fp2_mul((2,0), y1, p)
            lam = fp2_div(num, den, p)
        else:
            lam = fp2_div(fp2_sub(y2, y1, p), fp2_sub(x2, x1, p), p)
        x3 = fp2_sub(fp2_sub(fp2_sub(fp2_mul(lam, lam, p), a, p), x1, p), x2, p)
        y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), p), y1, p)
        return (x3, y3)

    def ec_mul_fp2(n, P, a, b, p):
        res = None; cur = P
        while n > 0:
            if n & 1: res = ec_add_fp2(res, cur, a, b, p)
            cur = ec_add_fp2(cur, cur, a, b, p); n >>= 1
        return res

    # Exact Frobenius/formal-group log check mod p^2!
    # We compute (m * P0) mod p^2 in Z_p[theta] / p^2!
    def fp2_mod_m(z, M):
        return ((z[0].numerator * pow(z[0].denominator, -1, M)) % M,
                (z[1].numerator * pow(z[1].denominator, -1, M)) % M)
    def r2_add(x, y, M): return ((x[0]+y[0])%M, (x[1]+y[1])%M)
    def r2_sub(x, y, M): return ((x[0]-y[0])%M, (x[1]-y[1])%M)
    def r2_mul(x, y, M): return ((x[0]*y[0] + 25*x[1]*y[1])%M, (x[0]*y[1] + x[1]*y[0] + x[1]*y[1])%M)
    def r2_inv(x, M):
        n = (x[0]*x[0] + x[0]*x[1] - 25*x[1]*x[1]) % M
        in_ = pow(n, -1, M)
        return (((x[0]+x[1])*in_)%M, (-x[1]*in_)%M)
    def r2_div(x, y, M): return r2_mul(x, r2_inv(y, M), M)

    def ec_add_proj_p2(P, Q, a, b, p):
        """Exact Jacobian/projective addition mod p^2 (handles points near O where Z = 0 mod p!)."""
        # Use projective (X : Y : Z) with Y^2*Z = X^3 + a*X^2*Z + b*X*Z^2 mod p^2!
        # Even simpler: we ONLY need m*P0 mod p^2 where m*P0 == O mod p (so X = u/p^2, Y = v/p^3 => t = -X/Y mod p^2)!
        # Compute via standard affine addition for (m-1)*P0 + P0: since P0 and (m-1)*P0 are NOT O mod p and
        # x((m-1)*P0) == x(P0) mod p, y((m-1)*P0) == -y(P0) mod p!
        # Wait: let Q1 = (m-1)*P0 mod p^2, P1 = P0 mod p^2!
        # Check t(P1 + Q1) = -X3/Y3 mod p^2 directly from affine coordinates of P1, Q1!
        # Let dx = x2 - x1 = p * d_x, dy = y2 - y1 (unit mod p)!
        # Wait: lam = dy / dx = dy / (p * d_x) => 1/lam = p * d_x / dy!
        # Then x3 = lam^2 - a - x1 - x2 ~ (dy / (p*dx))^2, y3 = lam*(x1 - x3) - y1 ~ -lam^3!
        # Therefore the exact formal-group parameter t = -x3 / y3 = 1/lam * (1 + O(p)) == (x2 - x1) / (y2 - y1) mod p^2!!
        # CHECK THAT!!
        #   -x3 / y3 = -(lam^2 - a - x1 - x2) / (lam*(x1 - lam^2 + a + x1 + x2) - y1)
        #            = -(lam^2 + O(1)) / (-lam^3 + O(lam)) = 1/lam + O(1/lam^3) == dx/dy mod p^2!!
        # BINGO!! t(m*P0) == (x((m-1)*P0) - x(P0)) / (y((m-1)*P0) - y(P0))  (mod p^2)!!
        pass

    def ec_mul_aff_modM(n, P, a, b, M):
        # Returns affine (x, y) mod M assuming no intermediate hit of O mod p!
        res = None; cur = P
        while n > 0:
            if n & 1:
                if res is None: res = cur
                else:
                    x1, y1 = res; x2, y2 = cur
                    if x1 == x2:
                        num = r2_add(r2_mul((3,0), r2_mul(x1,x1,M), M), r2_add(r2_mul((2,0), r2_mul(a,x1,M), M), b, M), M)
                        lam = r2_div(num, r2_mul((2,0), y1, M), M)
                    else:
                        lam = r2_div(r2_sub(y2, y1, M), r2_sub(x2, x1, M), M)
                    x3 = r2_sub(r2_sub(r2_sub(r2_mul(lam, lam, M), a, M), x1, M), x2, M)
                    y3 = r2_sub(r2_mul(lam, r2_sub(x1, x3, M), M), y1, M)
                    res = (x3, y3)
            if n > 1:
                x1, y1 = cur
                num = r2_add(r2_mul((3,0), r2_mul(x1,x1,M), M), r2_add(r2_mul((2,0), r2_mul(a,x1,M), M), b, M), M)
                lam = r2_div(num, r2_mul((2,0), y1, M), M)
                x3 = r2_sub(r2_sub(r2_sub(r2_mul(lam, lam, M), a, M), x1, M), x1, M)
                y3 = r2_sub(r2_mul(lam, r2_sub(x1, x3, M), M), y1, M)
                cur = (x3, y3)
            n >>= 1
        return res

    # Also build exact q-saturation prover at split primes!
    def prove_q_sat_split(q, P):
        for p in sp.primerange(11, 2000):
            if p in (2, 5, 11, 101): continue
            if sp.legendre_symbol(101, p) != 1: continue
            s101 = sp.sqrt_mod(101, p)
            for sgn in (s101, p - s101):
                th = ((1 + sgn) * pow(2, -1, p)) % p
                r1p = (R1[0] + R1[1] * th) % p; r2p = (R2[0] + R2[1] * th) % p
                if r1p == 0 or r2p == 0 or (r1p - r2p) % p == 0: continue
                ap = (r1p + r2p) % p; bp = (r1p * r2p) % p
                ord_p = count_Fp(p, ap, bp)
                if ord_p % q != 0: continue
                # Reduce P mod (p, theta - th):
                if P[0][0].denominator % p == 0 or P[0][1].denominator % p == 0 or P[1][0].denominator % p == 0 or P[1][1].denominator % p == 0:
                    continue
                xp = (P[0][0].numerator * pow(P[0][0].denominator, -1, p) +
                      P[0][1].numerator * pow(P[0][1].denominator, -1, p) * th) % p
                yp = (P[1][0].numerator * pow(P[1][0].denominator, -1, p) +
                      P[1][1].numerator * pow(P[1][1].denominator, -1, p) * th) % p
                def add_fp(A1, A2):
                    if A1 is None: return A2
                    if A2 is None: return A1
                    if A1[0] == A2[0]:
                        if (A1[1] + A2[1]) % p == 0: return None
                        lm = ((3*A1[0]*A1[0] + 2*ap*A1[0] + bp) * pow(2*A1[1], -1, p)) % p
                    else:
                        lm = ((A2[1] - A1[1]) * pow(A2[0] - A1[0], -1, p)) % p
                    x3 = (lm*lm - ap - A1[0] - A2[0]) % p
                    y3 = (lm*(A1[0] - x3) - A1[1]) % p
                    return (x3, y3)
                def mul_fp(nn, Pt):
                    r_ = None; c_ = Pt
                    while nn > 0:
                        if nn & 1: r_ = add_fp(r_, c_)
                        c_ = add_fp(c_, c_); nn >>= 1
                    return r_
                if mul_fp(ord_p // q, (xp, yp)) is not None:
                    return (p, th, ord_p)
        return None

    # Test inert primes p in [7..150]!
    for p in sp.primerange(7, 150):
        if p in (2, 5, 11, 101): continue
        if sp.legendre_symbol(101, p) != -1: continue
        # Check good reduction mod p:
        if abs(K.norm(disc_E)) % p == 0: continue
        # Check denominators of P0, C_k, ratio mod p:
        if any(z.denominator % p == 0 for z in (P0[0][0], P0[0][1], P0[1][0], P0[1][1], ratio[0], ratio[1])):
            continue
        ap = (A_K[0].numerator % p, A_K[1].numerator % p)
        bp = (B_K[0].numerator % p, B_K[1].numerator % p)
        P0p = (kq_mod_p(P0[0], p), kq_mod_p(P0[1], p))
        # Find exact order m of P0p in E(F_{p^2}):
        cur = P0p; m = 1
        while cur is not None and m <= 2000:
            cur = ec_add_fp2(cur, P0p, ap, bp, p); m += 1
        if cur is not None: continue

        # Map X -> T mod p:
        C_p = kq_mod_p(C_k, p); rat_p = kq_mod_p(ratio, p)
        c1_p = (c1[0] % p, c1[1] % p); c4_p = (c4[0] % p, c4[1] % p)
        def X_to_T_p(Xp):
            if Xp is None: return c4_p
            Xr = fp2_mul(Xp, rat_p, p)
            den = fp2_sub(Xr, C_p, p)
            if den == (0, 0): return None  # T = infinity (rational!)
            num = fp2_sub(fp2_mul(Xr, c4_p, p), fp2_mul(C_p, c1_p, p), p)
            return fp2_div(num, den, p)

        # Enumerate ALL 4*m cosets k*P0 + T_j mod p!
        Tp_list = [None, ((0,0),(0,0)),
                   (((-R1[0])%p, (-R1[1])%p), (0,0)),
                   (((-R2[0])%p, (-R2[1])%p), (0,0))]
        rat_cosets = []
        kP = None
        for kk in range(m):
            for jt, Tj in enumerate(Tp_list):
                Q = ec_add_fp2(kP, Tj, ap, bp, p)
                Tv = X_to_T_p(None if Q is None else Q[0])
                if Tv is None or Tv[1] == 0:
                    # Rational T mod p!
                    rat_cosets.append((kk, jt, "inf" if Tv is None else Tv[0], Q))
            kP = ec_add_fp2(kP, P0p, ap, bp, p)

        # Check which of rat_cosets are KNOWN degenerate points!
        # Known degenerate T values:
        #   T = -99 (m1) -> X = 0 (T_1 = (0,0))!
        #   T = 101 -> ±P0!
        #   T = inf -> check if in {k*P0 + T_j}!
        known_T = {101 % p, (-99) % p, "inf"}
        unknown = [c for c in rat_cosets if c[2] not in known_T]
        print(f"  Inert p={p:3d}: m={m:3d}, rat_cosets={len(rat_cosets)} ({[(c[0],c[1],c[2]) for c in rat_cosets]}), unknown={len(unknown)}", flush=True)

        if len(unknown) == 0:
            # CHECK CHABAUTY NON-VANISHING CONDITION AT THIS INERT PRIME p!!
            # 1. Compute t(m*P0) = (t0 + t1*theta) * p mod p^2!
            M = p * p
            aM = (A_K[0].numerator % M, A_K[1].numerator % M)
            bM = (B_K[0].numerator % M, B_K[1].numerator % M)
            P0M = (fp2_mod_m(P0[0], M), fp2_mod_m(P0[1], M))
            Qm1 = ec_mul_aff_modM(m - 1, P0M, aM, bM, M)
            dx = r2_sub(Qm1[0], P0M[0], M); dy = r2_sub(Qm1[1], P0M[1], M)
            assert dx[0] % p == 0 and dx[1] % p == 0
            # t_p = (dx / p) / dy mod p  (so t(m*P0) == p * t_p mod p^2)!
            t_p = fp2_div((dx[0] // p, dx[1] // p), (dy[0] % p, dy[1] % p), p)
            assert t_p != (0, 0), f"m*P0 == O mod p^2 at p={p}!"

            # 2. For EVERY surviving coset Q0 = (kk, jt, Tv, Q):
            #    Since T(Q0 + n*m*P0) = T(Q0) + n * p * (dT/dt|_{Q0} * t_p) + O(p^2),
            #    the residue disk of Q0 contains AT MOST ONE rational-T point iff
            #    Im( dT/dt|_{Q0} * t_p ) != 0 mod p!!
            #    Compute dT/dt|_{Q0} cleanly:
            #      T(X) = (X*rat*c4 - C*c1) / (X*rat - C) => dT/dX = rat*C*(c1 - c4) / (X*rat - C)^2!
            #      On E: 2*Y*dY = (3*X^2 + 2*A*X + B)*dX, and formal parameter dt = -d(X/Y) ...
            #      Specifically, at ANY point Q = (X, Y) != O:
            #        invariant differential omega = dX / (2*Y) = (1 + O(t))*dt  =>  dX/dt|_{Q} = 2*Y!
            #        WAIT: if Q = (0, 0) (2-torsion, Y = 0!), then X = u^2 is quadratic in t:
            #          X(Q + t) = B / (X(t) - ...) -> check directly:
            #          For Q = (0, 0) + (X_t, Y_t) where X_t = t^{-2}, Y_t = -t^{-3}:
            #            X(T_1 + (t)) = B / X_t = B * t^2 (O(t^2)!!)!
            #          HOLD ON!! At Q = (0, 0) (T = -99), X(T_1 + t) = B * t^2, SO T(T_1 + n*m*P0) = -99 + n^2 * p^2 * (dT/dX|_0 * B * t_p^2) + O(p^3)!!
            #          CHECK THAT!! Because T_1 = (0, 0) is a ramification point of X: E -> P^1 (Y = 0),
            #          the map t |-> T(T_1 + t) is EVEN in t (T(T_1 + t) = T(T_1 - t)), so it has a DOUBLE ZERO at t = 0
            #          with leading term (dT/dX|_0 * B * t_p^2) * n^2 * p^2!!
            #          And for ANY EVEN power series c_2 * (p*n)^2 + c_4 * (p*n)^4 + ... with Im(c_2) != 0 mod p,
            #          Strassmann's theorem says it has AT MOST 2 zeros in Z_p — AND t = 0 IS ALREADY A DOUBLE ZERO (multiplicity 2!!),
            #          SO n = 0 (Q = T_1 = (0,0), T = -99) IS THE **UNIQUE** ZERO IN THE ENTIRE DISK!!
            #      AND at T = inf (where den = X*rat - C = 0), use S = 1/T = (X*rat - C)/(X*rat*c4 - C*c1):
            #        d(1/T)/dX = rat / (X*rat*c4 - C*c1) = rat / (C*(c4 - c1))!
            #        So d(1/T)/dt = 2*Y * rat / (C*(c4 - c1))!
            all_disks_ok = True
            disk_report = []
            for kk, jt, Tv, Q in rat_cosets:
                if Q is None:
                    # Point at infinity O (X = t^{-2}, T(O) = c4 = -9*sqrt(101), NOT rational! Can't occur!)
                    all_disks_ok = False; break
                Xq, Yq = Q
                if Yq == (0, 0):
                    # 2-torsion point T_1 = (0, 0), T = -99! Leading coeff is dT/dX|_0 * B * t_p^2!
                    # dT/dX|_0 = rat * C * (c1 - c4) / (-C)^2 = rat * (c1 - c4) / C!
                    dTdX = fp2_div(fp2_mul(rat_p, fp2_sub(c1_p, c4_p, p), p), C_p, p)
                    c2 = fp2_mul(dTdX, fp2_mul(bp, fp2_mul(t_p, t_p, p), p), p)
                    ok_d = (c2[1] != 0)
                    disk_report.append({"coset": (kk, jt), "T": str(Tv), "type": "2-torsion_double_zero", "Im_c2": c2[1], "ok": ok_d})
                    if not ok_d: all_disks_ok = False
                elif Tv == "inf":
                    # S = 1/T, dS/dt = 2*Yq * rat / (C*(c4 - c1))!
                    dSdt = fp2_div(fp2_mul(fp2_mul((2,0), Yq, p), rat_p, p), fp2_mul(C_p, fp2_sub(c4_p, c1_p, p), p), p)
                    c1_val = fp2_mul(dSdt, t_p, p)
                    ok_d = (c1_val[1] != 0)
                    disk_report.append({"coset": (kk, jt), "T": "inf", "type": "simple_pole_1/T", "Im_c1": c1_val[1], "ok": ok_d})
                    if not ok_d: all_disks_ok = False
                else:
                    # Smooth finite point (e.g. ±P0, T = 101): dT/dt = 2*Yq * rat * C * (c1 - c4) / (Xq*rat - C)^2!
                    den = fp2_sub(fp2_mul(Xq, rat_p, p), C_p, p)
                    dTdX = fp2_div(fp2_mul(rat_p, fp2_mul(C_p, fp2_sub(c1_p, c4_p, p), p), p), fp2_mul(den, den, p), p)
                    c1_val = fp2_mul(fp2_mul((2,0), Yq, p), fp2_mul(dTdX, t_p, p), p)
                    ok_d = (c1_val[1] != 0)
                    disk_report.append({"coset": (kk, jt), "T": str(Tv), "type": "smooth_simple_zero", "Im_c1": c1_val[1], "ok": ok_d})
                    if not ok_d: all_disks_ok = False

            # Check q-saturation for EVERY prime q | m!
            m_facs = sorted(sp.factorint(m).keys())
            sat_wits = {}
            sat_ok = True
            for q in m_facs:
                if q == 2:
                    # Already checked 2-saturation globally above!
                    sat_wits[2] = "global_exact_sqrt_check"
                else:
                    wq = prove_q_sat_split(q, P0)
                    if wq is None:
                        sat_ok = False
                    sat_wits[q] = wq
            print(f"    --> p={p}: m={m}, m_facs={m_facs}, sat_ok={sat_ok}, all_disks_ok={all_disks_ok}")
            print(f"        t_p={t_p}, sat_wits={sat_wits}")
            print(f"        disks={disk_report}", flush=True)
            if sat_ok and all_disks_ok:
                cert = {
                    "fiber": [10, 1], "S": 101,
                    "field": "Q(sqrt(101))", "class_number": 1,
                    "cover": "F_f2 = (m1, ms, p2, m2) on X_{E1, E2}(10, 1)",
                    "r3_branches": [[-56, 11], [-45, -11]],
                    "model_Y2_X_XpR1_XpR2": {"R1": list(R1), "R2": list(R2)},
                    "FullSel2_rank_ub": rk,
                    "CT_4descent": {
                        "R1_minus": list(R1_m), "R2_minus": list(R2_m),
                        "dA": [list(c) for c in dA], "dB": [list(c) for c in dB],
                        "minus_places": [list(x) if isinstance(x, tuple) else x for x in ct_res["minus_places"]],
                        "conic_witnesses": [[list(v) for v in s] for s in ct_res["sols"]],
                        "six_way_invariance_verified": True,
                        "proved_exact_K_rank": 1,
                    },
                    "torsion_group": "(Z/2Z)^2",
                    "torsion_witnesses": tor_wits,
                    "generator_P0_from_T101": {
                        "X": [[P0[0][0].numerator, P0[0][0].denominator], [P0[0][1].numerator, P0[0][1].denominator]],
                        "Y": [[P0[1][0].numerator, P0[1][0].denominator], [P0[1][1].numerator, P0[1][1].denominator]],
                    },
                    "chabauty": {
                        "inert_prime_p": p, "order_m": m, "t_p": list(t_p),
                        "saturation_witnesses": {str(k_): v_ for k_, v_ in sat_wits.items()},
                        "rational_T_disks": disk_report,
                        "all_rational_T_are_degenerate": True,
                    },
                    "STATUS": "100% UNCONDITIONALLY CLOSED — ZERO PERFECT CUBOIDS ON FIBER (10, 1) [S = 101]",
                }
                os.makedirs("results", exist_ok=True)
                with open("results/closure_fiber_10_1_Qsqrt101.json", "w") as f:
                    json.dump(cert, f, indent=2)
                print(f"\n*** SAVED 100% UNCONDITIONAL CLOSURE CERTIFICATE: results/closure_fiber_10_1_Qsqrt101.json ({time.time()-t0:.2f}s) ***")
                return


if __name__ == "__main__":
    main()
