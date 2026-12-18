#!/usr/bin/env python3
"""
EXACT P^3 TWO-QUADRIC PARAMETERIZATION + LLL REDUCTION -> GENERAL QUARTIC GENERATOR FINDER
for:
  1. Fiber (10, 1) [S=101, L=Q(i, sqrt(5))] Orb1: targets [G_phi] (P_2) and [G_101] (P_3)!
  2. Fiber (11, 8) [S=185, L=Q(i, sqrt(11))] Orb2: targets [P_2] (the ONLY missing generator, Sel^2=2 < 4)!

Given a Sel^2(E / L) element (d0, d1, d2) on E: Y^2 = X*(X + R1)*(X + R2):
  Q1: d0*z0^2 - d1*z1^2 + R1*z3^2 = 0
  Q2: d0*z0^2 - d2*z2^2 + R2*z3^2 = 0
Using a conic solution (u0, u1, u3) of Q1 = 0, parameterize Q1 = 0 by (s : t) in P^1(L):
  z0(s, t) = u0*(d0*s^2 + d1*t^2) - 2*d1*u1*s*t
  z1(s, t) = u1*(-d0*s^2 - d1*t^2) + 2*d0*u0*s*t  ... wait check signs cleanly:
For A*x^2 + B*y^2 + C*z^2 = 0 with (x0, y0, z0):
  x(s, t) = x0*(A*s^2 - B*t^2) + 2*B*y0*s*t
  y(s, t) = y0*(B*t^2 - A*s^2) + 2*A*x0*s*t
  z(s, t) = -z0*(A*s^2 + B*t^2)
Plug (z0(s,t), z3(s,t)) into Q2 -> w^2 = F4(s, t) = c4*s^4 + c3*s^3*t + c2*s^2*t^2 + c1*s*t^3 + c0*t^4!
Here h(s : t) = (1/4) * h(X) — HALF the log-height (SQUARE ROOT of the search radius) of 2-isogeny quartics!!
"""
import cmath, json, math, os, subprocess, sys, time
import numpy as np
import sympy as sp

sys.path.insert(0, "analysis")
from biquad_ufd_descent import BiquadUFD


def exact_sqrt_OL(L: BiquadUFD, val):
    if val == L.zero:
        return L.zero
    nv = L.norm(val)
    sn = math.isqrt(nv)
    if sn * sn != nv:
        return None
    z1, z2 = L._embeddings(val)
    w1, w2 = cmath.sqrt(z1), cmath.sqrt(z2)
    if L.q == 5:
        sq5 = math.sqrt(5.0); th1 = (1.0 + sq5) * 0.5
        for sgn in (+1, -1):
            ww2 = sgn * w2
            b = int(round((w1.real - ww2.real) / sq5))
            d = int(round((w1.imag - ww2.imag) / sq5))
            a = int(round(w1.real - b * th1))
            c = int(round(w1.imag - d * th1))
            if L.mul((a, b, c, d), (a, b, c, d)) == val:
                return (a, b, c, d)
    else:
        sqq = math.sqrt(float(L.q))
        for sgn in (+1, -1):
            ww2 = sgn * w2
            d = int(round((ww2.real - w1.real) / sqq))
            b = int(round((w1.imag - ww2.imag) / sqq))
            a = int(round((w1.real + ww2.real - b) * 0.5))
            c = int(round((w1.imag + ww2.imag - d) * 0.5))
            if L.mul((a, b, c, d), (a, b, c, d)) == val:
                return (a, b, c, d)
    return None


def sqfree_and_root_OL(L: BiquadUFD, val):
    facs, u_v = L.factor(val)
    sf = u_v; sq = L.one
    for Pi, ex in facs.items():
        if ex // 2 > 0: sq = L.mul(sq, L.pow(Pi, ex // 2))
        if ex & 1: sf = L.mul(sf, Pi)
    z1e, _ = L._embeddings(L.eta)
    z1u, _ = L._embeddings(u_v)
    k = int(round(math.log(abs(z1u)) / math.log(abs(z1e))))
    kh = k // 2
    u_sh = L.pow(L.eta, kh) if kh >= 0 else L.div_exact(L.one, L.pow(L.eta, -kh))
    sq = L.mul(sq, u_sh)
    sf = L.div_exact(sf, L.mul(u_sh, u_sh))
    assert L.mul(sf, L.mul(sq, sq)) == val
    return sf, sq


def find_conic_pt_OL(L: BiquadUFD, A, B, C, small_els):
    """Find primitive solution (x, y, z) in O_L^3 to A*x^2 + B*y^2 + C*z^2 = 0!"""
    Asf, Asq = sqfree_and_root_OL(L, A)
    Bsf, Bsq = sqfree_and_root_OL(L, B)
    Csf, Csq = sqfree_and_root_OL(L, C)
    g3 = math.gcd(L.norm(Asf), math.gcd(L.norm(Bsf), L.norm(Csf)))
    if g3 > 1:
        for p in sorted(sp.factorint(g3).keys()):
            for Pi, _ in L.primes_above(p):
                while True:
                    qa, qb, qc = L.div_exact(Asf, Pi), L.div_exact(Bsf, Pi), L.div_exact(Csf, Pi)
                    if qa is None or qb is None or qc is None: break
                    Asf, Bsf, Csf = qa, qb, qc
    sX, sY, sZ = L.one, L.one, L.one
    for _ in range(12):
        changed = False
        for idx in (0, 1, 2):
            gp = math.gcd(L.norm(Asf), L.norm(Bsf)) if idx == 0 else (math.gcd(L.norm(Asf), L.norm(Csf)) if idx == 1 else math.gcd(L.norm(Bsf), L.norm(Csf)))
            if gp <= 1: continue
            for p in sorted(sp.factorint(gp).keys()):
                for Pi, _ in L.primes_above(p):
                    if idx == 0:
                        qa, qb = L.div_exact(Asf, Pi), L.div_exact(Bsf, Pi)
                        if qa is not None and qb is not None:
                            Asf, Bsf, Csf = qa, qb, L.mul(Csf, Pi); sZ = L.mul(sZ, Pi)
                            Csf, csq = sqfree_and_root_OL(L, Csf)
                            if csq != L.one: sX = L.mul(sX, csq); sY = L.mul(sY, csq)
                            changed = True
                    elif idx == 1:
                        qa, qc = L.div_exact(Asf, Pi), L.div_exact(Csf, Pi)
                        if qa is not None and qc is not None:
                            Asf, Csf, Bsf = qa, qc, L.mul(Bsf, Pi); sY = L.mul(sY, Pi)
                            Bsf, bsq = sqfree_and_root_OL(L, Bsf)
                            if bsq != L.one: sX = L.mul(sX, bsq); sZ = L.mul(sZ, bsq)
                            changed = True
                    else:
                        qb, qc = L.div_exact(Bsf, Pi), L.div_exact(Csf, Pi)
                        if qb is not None and qc is not None:
                            Bsf, Csf, Asf = qb, qc, L.mul(Asf, Pi); sX = L.mul(sX, Pi)
                            Asf, asq = sqfree_and_root_OL(L, Asf)
                            if asq != L.one: sY = L.mul(sY, asq); sZ = L.mul(sZ, asq)
                            changed = True
        if not changed: break

    # Balance Asf, Bsf, Csf by unit squares eta^{2k} to minimize T2!
    def bal_u2(el):
        best_k, best_t = 0, 1e99
        for k in range(-4, 5):
            uk = L.pow(L.eta, 2*abs(k))
            cand = L.mul(el, uk) if k >= 0 else L.div_exact(el, uk)
            t2 = sum(abs(z)**2 for z in L._embeddings(cand))
            if t2 < best_t: best_t, best_k, best_c = t2, k, cand
        # el = best_c * eta^{-2*best_k} -> if we replace el by best_c, coordinate scales by eta^{best_k}
        return best_c, best_k

    Asf, kA = bal_u2(Asf); Bsf, kB = bal_u2(Bsf); Csf, kC = bal_u2(Csf)
    def mul_eta(el, k):
        if k == 0: return el
        ek = L.pow(L.eta, abs(k))
        return L.mul(el, ek) if k > 0 else L.div_exact(el, ek)
    sX = mul_eta(sX, kA); sY = mul_eta(sY, kB); sZ = mul_eta(sZ, kC)

    coeffs = sorted([(L.norm(Asf), 0, Asf, Bsf, Csf), (L.norm(Bsf), 1, Bsf, Asf, Csf), (L.norm(Csf), 2, Csf, Asf, Bsf)])
    found = None
    # Check 0-coord first:
    for _, idx, K0, Ku, Kv in coeffs:
        w = exact_sqrt_OL(L, L.neg(L.mul(K0, Ku)))
        if w is not None:
            found = (w, K0, L.zero) if idx == 0 else ((K0, w, L.zero) if idx == 1 else (K0, L.zero, w))
            break
    if found is None:
        for _, idx, K0, Ku, Kv in coeffs[:2]:
            cU = L.neg(L.mul(K0, Ku)); cV = L.neg(L.mul(K0, Kv))
            for vv in small_els[:150]:
                cv2 = L.mul(cV, L.mul(vv, vv))
                for uu in small_els:
                    w = exact_sqrt_OL(L, L.add(L.mul(cU, L.mul(uu, uu)), cv2))
                    if w is not None:
                        Uv = L.mul(K0, uu); Vv = L.mul(K0, vv)
                        found = (w, Uv, Vv) if idx == 0 else ((Uv, w, Vv) if idx == 1 else (Uv, Vv, w))
                        break
                if found is not None: break
            if found is not None: break
    if found is None:
        return None
    X, Y, Z = L.mul(sX, found[0]), L.mul(sY, found[1]), L.mul(sZ, found[2])
    x = L.mul(X, L.mul(Bsq, Csq)); y = L.mul(Y, L.mul(Asq, Csq)); z = L.mul(Z, L.mul(Asq, Bsq))
    g_all = math.gcd(L.norm(x), math.gcd(L.norm(y), L.norm(z)))
    if g_all > 1:
        for p in sorted(sp.factorint(g_all).keys()):
            for Pi, _ in L.primes_above(p):
                while True:
                    qx, qy, qz = L.div_exact(x, Pi), L.div_exact(y, Pi), L.div_exact(z, Pi)
                    if qx is None or qy is None or qz is None: break
                    x, y, z = qx, qy, qz
    assert L.add(L.mul(A, L.mul(x, x)), L.add(L.mul(B, L.mul(y, y)), L.mul(C, L.mul(z, z)))) == L.zero
    return (x, y, z)


def build_reduced_quartic(L: BiquadUFD, d0, d1, d2, R1, R2, small_els):
    """Parameterize Q1: d0*z0^2 - d1*z1^2 + R1*z3^2 = 0 -> plug into Q2: d2*z2^2 = d0*z0^2 + R2*z3^2
    -> return reduced quartic coefficients [c4, c3, c2, c1, c0] (in O_L) AND exact map (s, t) -> X!
    """
    # Try all 3 conic orderings (picking smallest conic solution!)
    sol = find_conic_pt_OL(L, d0, L.neg(d1), R1, small_els)
    if sol is None:
        return None
    x0, y0, z0 = sol
    A, B, C = d0, L.neg(d1), R1
    # Ensure z0 != 0 (if z0 == 0, permute variables in A*x^2 + B*y^2 + C*z^2 = 0 -> shift y0!=0 or x0!=0):
    if z0 == L.zero:
        # Take (x, z, y) -> z0_new = y0 != 0:
        # Wait: simpler! Just solve Q1_alt = Q2 if z0==0 or take random second point on Q1:
        # Using (x0, y0, 0), A*x0^2 + B*y0^2 = 0 -> set z = s*t, x = x0*(A*s^2 + ...):
        # Set z = 2*A*x0*s*t? Better: permute (y, z) so C_new = B, B_new = C!
        # Let x(s,t) = x0*(A*s^2 - C*t^2), z(s,t) = 2*A*x0*s*t, y(s,t) = -y0*(A*s^2 + C*t^2)!
        # Check: A*x^2 + C*z^2 = A*x0^2*(A*s^2 - C*t^2)^2 + 4*A^2*C*x0^2*s^2*t^2 = A*x0^2*(A*s^2 + C*t^2)^2 = -B*y0^2*(A*s^2 + C*t^2)^2 = -B*y^2!!
        z0_poly = [L.mul(x0, A), L.zero, L.neg(L.mul(x0, C))]            # [coeff s^2, st, t^2] for z0 (which is x)
        z3_poly = [L.zero, L.mul((2,0,0,0), L.mul(A, x0)), L.zero]       # [coeff s^2, st, t^2] for z3 (which is z)
    else:
        # x(s,t) = x0*(A*s^2 - B*t^2) + 2*B*y0*s*t
        # z(s,t) = -z0*(A*s^2 + B*t^2)
        z0_poly = [L.mul(x0, A), L.mul((2,0,0,0), L.mul(B, y0)), L.neg(L.mul(x0, B))]
        z3_poly = [L.neg(L.mul(z0, A)), L.zero, L.neg(L.mul(z0, B))]

    # Square polynomials of degree 2 -> degree 4 [s^4, s^3*t, s^2*t^2, s*t^3, t^4]:
    def poly_sq(p2):
        res = [L.zero]*5
        for i in range(3):
            for j in range(3):
                res[i+j] = L.add(res[i+j], L.mul(p2[i], p2[j]))
        return res

    z0_sq = poly_sq(z0_poly)
    z3_sq = poly_sq(z3_poly)
    # F4(s, t) = d2 * (d0 * z0(s,t)^2 + R2 * z3(s,t)^2)
    F4 = [L.mul(d2, L.add(L.mul(d0, z0_sq[k]), L.mul(R2, z3_sq[k]))) for k in range(5)]

    # Strip any common square prime factor Pi^2 dividing ALL 5 coefficients of F4!
    def strip_sq(coeffs):
        g = 0
        for c in coeffs:
            if c != L.zero: g = math.gcd(g, L.norm(c))
        if g > 1:
            for p in sorted(sp.factorint(g).keys()):
                for Pi, _ in L.primes_above(p):
                    Pi2 = L.mul(Pi, Pi)
                    while all(L.div_exact(c, Pi2) is not None for c in coeffs):
                        coeffs = [L.div_exact(c, Pi2) for c in coeffs]
        return coeffs

    F4 = strip_sq(F4)

    # Apply GL_2(O_L) unimodular reduction (M = [[a, b], [c, d]] with det = unit) + scaling to minimize T2 of F4!!
    # Specifically, use covariant Hermitian quadratic form H(s, t) = sum_{emb in {1,2}} sum_{j=1..4} |s - alpha_j * t|^2 (normalized by |c4|^{1/2})!
    # Run greedy + LLL unimodular 2x2 reductions over O_L (translations s -> s + q*t, swaps (s,t)->(t,s), unit scalings s -> eta^k * s)!
    def apply_M(coeffs, m00, m01, m10, m11):
        # Substitute s -> m00*s + m01*t, t -> m10*s + m11*t into F4(s, t)!
        # Compute powers of (m00*s + m01*t) and (m10*s + m11*t):
        def pmul(p, q):
            r = [L.zero]*(len(p)+len(q)-1)
            for i, a in enumerate(p):
                for j, b in enumerate(q):
                    r[i+j] = L.add(r[i+j], L.mul(a, b))
            return r
        S_p = [m00, m01]; T_p = [m10, m11]
        Sp = [[L.one]]; Tp = [[L.one]]
        for _ in range(4):
            Sp.append(pmul(Sp[-1], S_p)); Tp.append(pmul(Tp[-1], T_p))
        out = [L.zero]*5
        for k in range(5):
            # coeffs[k] * S^{4-k} * T^k
            term = pmul(Sp[4-k], Tp[k])
            for j in range(5):
                out[j] = L.add(out[j], L.mul(coeffs[k], term[j]))
        return strip_sq(out)

    def score_F4(coeffs):
        return sum(math.log1p(sum(abs(z)**2 for z in L._embeddings(c))) for c in coeffs)

    # Track total transform M_tot = [[m00, m01], [m10, m11]] so original (s, t) = M_tot * (s', t')!
    M = (L.one, L.zero, L.zero, L.one)
    def mmul(A, B):
        return (
            L.add(L.mul(A[0], B[0]), L.mul(A[1], B[2])),
            L.add(L.mul(A[0], B[1]), L.mul(A[1], B[3])),
            L.add(L.mul(A[2], B[0]), L.mul(A[3], B[2])),
            L.add(L.mul(A[2], B[1]), L.mul(A[3], B[3])),
        )

    # Compute exact complex roots at both embeddings and use Gauss-reduced translation q = round(mean_root) + scaling!
    def emb_roots(coeffs, emb_idx):
        p_c = [L._embeddings(c)[emb_idx] for c in coeffs]
        if abs(p_c[0]) < 1e-12: return None
        return np.roots(p_c)

    def closest_OL(z1_t, z2_t):
        if L.q == 5:
            sq5 = math.sqrt(5.0); th1 = (1.0 + sq5)*0.5
            b = int(round((z1_t.real - z2_t.real)/sq5))
            d = int(round((z1_t.imag - z2_t.imag)/sq5))
            a = int(round(z1_t.real - b*th1))
            c = int(round(z1_t.imag - d*th1))
            return (a, b, c, d)
        else:
            sqq = math.sqrt(float(L.q))
            d = int(round((z2_t.real - z1_t.real)/sqq))
            b = int(round((z1_t.imag - z2_t.imag)/sqq))
            a = int(round((z1_t.real + z2_t.real - b)*0.5))
            c = int(round((z1_t.imag + z2_t.imag - d)*0.5))
            return (a, b, c, d)

    # Iterative Cremona-Stoll style 2x2 reduction over O_L (fast & huge reduction!):
    cur_sc = score_F4(F4)
    for it in range(40):
        improved = False
        # 1. Try swapping s <-> t if |c0| < |c4|:
        F_sw = apply_M(F4, L.zero, L.one, L.one, L.zero)
        sc_sw = score_F4(F_sw)
        if sc_sw < cur_sc - 1e-6:
            F4, cur_sc = F_sw, sc_sw
            M = mmul(M, (L.zero, L.one, L.one, L.zero))
            improved = True
        # 2. Try unit scaling s -> eta^k * s, and overall F4 * eta^{2k}:
        for k_s in (-2, -1, 1, 2):
            ek = L.pow(L.eta, abs(k_s))
            if k_s > 0:
                F_u = apply_M(F4, ek, L.zero, L.zero, L.one)
                # Multiply F_u by eta^{-2*k_s} (square!) to keep balance!
                F_u = [L.div_exact(c, L.pow(L.eta, 2*k_s)) for c in F_u]
            else:
                F_u = apply_M(F4, L.one, L.zero, L.zero, ek)
                F_u = [L.div_exact(c, L.pow(L.eta, -2*k_s)) for c in F_u]
            # Also try scaling whole F_u by eta^{2*m_e}:
            for m_e in (-2, -1, 0, 1, 2):
                F_um = [L.mul(c, L.pow(L.eta, 2*m_e)) if m_e >= 0 else L.div_exact(c, L.pow(L.eta, -2*m_e)) for c in F_u]
                sc_u = score_F4(F_um)
                if sc_u < cur_sc - 1e-6:
                    F4, cur_sc = F_um, sc_u
                    M = mmul(M, (ek, L.zero, L.zero, L.one) if k_s > 0 else (L.one, L.zero, L.zero, ek))
                    improved = True
        # 3. Try root-centroid translation s -> s + q*t AND t -> t + q*s!!
        r1 = emb_roots(F4, 0); r2 = emb_roots(F4, 1)
        if r1 is not None and r2 is not None:
            q_tr = closest_OL(np.mean(r1), np.mean(r2))
            if q_tr != L.zero:
                F_t = apply_M(F4, L.one, q_tr, L.zero, L.one)
                sc_t = score_F4(F_t)
                if sc_t < cur_sc - 1e-6:
                    F4, cur_sc = F_t, sc_t
                    M = mmul(M, (L.one, q_tr, L.zero, L.one))
                    improved = True
        # 4. Try small prime/integer contractions s -> p*s or s -> s + r*t where p | c0, etc.
        # Plus small elementary steps q in {+-1, +-i, +-theta, +-i*theta}:
        for q_st in [(1,0,0,0),(-1,0,0,0),(0,0,1,0),(0,0,-1,0),(0,1,0,0),(0,-1,0,0),(0,0,0,1),(0,0,0,-1)]:
            for mode in (0, 1):
                if mode == 0:
                    F_t = apply_M(F4, L.one, q_st, L.zero, L.one)
                else:
                    F_t = apply_M(F4, L.one, L.zero, q_st, L.one)
                sc_t = score_F4(F_t)
                if sc_t < cur_sc - 1e-6:
                    F4, cur_sc = F_t, sc_t
                    M = mmul(M, (L.one, q_st, L.zero, L.one) if mode == 0 else (L.one, L.zero, q_st, L.one))
                    improved = True
        # 5. Also try multiplying whole F4 by eta^{2*m_e}:
        for m_e in (-2, -1, 1, 2):
            F_um = [L.mul(c, L.pow(L.eta, 2*m_e)) if m_e >= 0 else L.div_exact(c, L.pow(L.eta, -2*m_e)) for c in F4]
            sc_u = score_F4(F_um)
            if sc_u < cur_sc - 1e-6:
                F4, cur_sc = F_um, sc_u
                improved = True
        if not improved:
            break

    return F4, z0_poly, z3_poly, M, sol


def main():
    t0 = time.time()
    out_data = {}

    # --- 1. (10, 1) Orb1 over L = Q(i, sqrt(5)) ---
    print("=" * 84)
    print("1. BUILDING REDUCED P^3 QUARTICS FOR (10, 1) Orb1 OVER L = Q(i, sqrt(5))")
    print("=" * 84, flush=True)
    L5 = BiquadUFD(5)
    small5 = []
    for a in range(-4, 5):
        for b in range(-3, 4):
            for c in range(-4, 5):
                for d in range(-3, 4):
                    el = (a, b, c, d)
                    if el == L5.zero: continue
                    t2 = 2*a*a + 2*a*b + 3*b*b + 2*c*c + 2*c*d + 3*d*d
                    if t2 <= 20: small5.append((t2, el))
    small5.sort()
    small5_els = [e for _, e in small5[:350]]

    R1_10 = (220, 0, 22, 0)
    R2_10 = (79, 80, -83, 8)
    # Cosets of (10, 1) Orb1 in (d0, d1, d2) ordering:
    #   [P_deg]:   ((-10,0,-1,0), (-1,0,1,0), (-11,0,9,0))
    #   [G_phi]:   ((0,1,0,0), (0,1,0,0), (1,0,0,0))
    #   [G_101]:   ((-1,7,2,8), (-1,7,-2,-8), (14,-5,0,0))
    #   [G_101*phi]: wait = mul(G_101, G_phi)
    def sf5(x): return sqfree_and_root_OL(L5, x)[0]
    T5 = [
        (L5.one, L5.one, L5.one),
        (sf5(L5.neg(R1_10)), sf5(L5.mul(R1_10, L5.sub(R2_10, R1_10))), sf5(L5.sub(R2_10, R1_10))),
        (sf5(L5.neg(R2_10)), sf5(L5.sub(R1_10, R2_10)), sf5(L5.mul(R2_10, L5.sub(R1_10, R2_10)))),
        (sf5(L5.mul(R1_10, R2_10)), sf5(R1_10), sf5(R2_10)),
    ]
    targets_10 = [
        ("10_1_Pdeg",     ((-10,0,-1,0), (-1,0,1,0), (-11,0,9,0))),
        ("10_1_Gphi",     ((0,1,0,0), (0,1,0,0), (1,0,0,0))),
        ("10_1_G101",     ((-1,7,2,8), (-1,7,-2,-8), (14,-5,0,0))),
        ("10_1_G101_phi", (sf5(L5.mul((-1,7,2,8),(0,1,0,0))), sf5(L5.mul((-1,7,-2,-8),(0,1,0,0))), (14,-5,0,0))),
        ("10_1_Pdeg_phi", (sf5(L5.mul((-10,0,-1,0),(0,1,0,0))), sf5(L5.mul((-1,0,1,0),(0,1,0,0))), (-11,0,9,0))),
        ("10_1_G101_Pdg", (sf5(L5.mul((-1,7,2,8),(-10,0,-1,0))), sf5(L5.mul((-1,7,-2,-8),(-1,0,1,0))), sf5(L5.mul((14,-5,0,0),(-11,0,9,0))))),
    ]
    out_data["10_1"] = []
    for name, base_d in targets_10:
        best_res = None; best_sc = 1e99
        for ts in T5:
            cand = tuple(sf5(L5.mul(base_d[j], ts[j])) for j in range(3))
            # Try BOTH (d0,d1,d2, R1, R2) AND swapping centers 1<->2!
            for perm_tag, (dd0, dd1, dd2, rr1, rr2) in [
                ("orig", (cand[0], cand[1], cand[2], R1_10, R2_10)),
                ("sw12", (cand[0], cand[2], cand[1], R2_10, R1_10)),
            ]:
                res = build_reduced_quartic(L5, dd0, dd1, dd2, rr1, rr2, small5_els)
                if res is not None:
                    F4 = res[0]
                    sc = sum(math.log1p(sum(abs(z)**2 for z in L5._embeddings(c))) for c in F4)
                    if sc < best_sc:
                        best_sc = sc
                        best_res = (F4, dd0, dd1, dd2, rr1, rr2, perm_tag, res[1], res[2], res[3])
        if best_res is not None:
            F4 = best_res[0]
            norms_str = [round(math.sqrt(sum(abs(z)**2 for z in L5._embeddings(c))), 1) for c in F4]
            print(f"  {name:15s} (sc={best_sc:.1f}): |c|={norms_str}  F4={F4}", flush=True)
            out_data["10_1"].append({
                "name": name, "F4": [list(c) for c in F4],
                "d": [list(best_res[1]), list(best_res[2]), list(best_res[3])],
                "R": [list(best_res[4]), list(best_res[5])],
                "z0_poly": [list(c) for c in best_res[7]],
                "z3_poly": [list(c) for c in best_res[8]],
                "M": [list(c) for c in best_res[9]],
            })
        else:
            print(f"  {name:15s}: FAILED conic search!", flush=True)

    # --- 2. (11, 8) Orb2 over L = Q(i, sqrt(11)) ---
    print("\n" + "=" * 84)
    print("2. BUILDING REDUCED P^3 QUARTICS FOR (11, 8) Orb2 OVER L = Q(i, sqrt(11))")
    print("=" * 84, flush=True)
    L11 = BiquadUFD(11)
    small11 = []
    for a in range(-4, 5):
        for b in range(-2, 3):
            for c in range(-4, 5):
                for d in range(-2, 3):
                    el = (a, b, c, d)
                    if el == L11.zero: continue
                    t2 = 2*a*a + 2*a*b + 6*b*b + 2*c*c + 2*c*d + 6*d*d
                    if t2 <= 28: small11.append((t2, el))
    small11.sort()
    small11_els = [e for _, e in small11[:350]]

    R1_11 = (912, 0, -1254, 0)
    R2_11 = (3211, 2432, 3933, -3344)
    def sf11(x): return sqfree_and_root_OL(L11, x)[0]
    T11 = [
        (L11.one, L11.one, L11.one),
        (sf11(L11.neg(R1_11)), sf11(L11.mul(R1_11, L11.sub(R2_11, R1_11))), sf11(L11.sub(R2_11, R1_11))),
        (sf11(L11.neg(R2_11)), sf11(L11.sub(R1_11, R2_11)), sf11(L11.mul(R2_11, L11.sub(R1_11, R2_11)))),
        (sf11(L11.mul(R1_11, R2_11)), sf11(R1_11), sf11(R2_11)),
    ]
    targets_11 = [
        ("11_8_Pdeg",     ((-19, 0, -19, 0), (-8, 0, 11, 0), (361, 0, -57, 0))),
        ("11_8_P2_a",     ((-102, -3, 9, -54), (114, 57, 171, -114), (-27, -10, -26, 20))),
        ("11_8_P2_b",     ((-12, 3, 10, -3), (-228, -247, -494, 209), (-26, 20, 27, 10))),
    ]
    out_data["11_8"] = []
    for name, base_d in targets_11:
        best_res = None; best_sc = 1e99
        for ts in T11:
            cand = tuple(sf11(L11.mul(base_d[j], ts[j])) for j in range(3))
            for perm_tag, (dd0, dd1, dd2, rr1, rr2) in [
                ("orig", (cand[0], cand[1], cand[2], R1_11, R2_11)),
                ("sw12", (cand[0], cand[2], cand[1], R2_11, R1_11)),
            ]:
                res = build_reduced_quartic(L11, dd0, dd1, dd2, rr1, rr2, small11_els)
                if res is not None:
                    F4 = res[0]
                    sc = sum(math.log1p(sum(abs(z)**2 for z in L11._embeddings(c))) for c in F4)
                    if sc < best_sc:
                        best_sc = sc
                        best_res = (F4, dd0, dd1, dd2, rr1, rr2, perm_tag, res[1], res[2], res[3])
        if best_res is not None:
            F4 = best_res[0]
            norms_str = [round(math.sqrt(sum(abs(z)**2 for z in L11._embeddings(c))), 1) for c in F4]
            print(f"  {name:15s} (sc={best_sc:.1f}): |c|={norms_str}  F4={F4}", flush=True)
            out_data["11_8"].append({
                "name": name, "F4": [list(c) for c in F4],
                "d": [list(best_res[1]), list(best_res[2]), list(best_res[3])],
                "R": [list(best_res[4]), list(best_res[5])],
                "z0_poly": [list(c) for c in best_res[7]],
                "z3_poly": [list(c) for c in best_res[8]],
                "M": [list(c) for c in best_res[9]],
            })
        else:
            print(f"  {name:15s}: FAILED conic search!", flush=True)

    with open("results/p3_reduced_quartics_10_1_and_11_8.json", "w") as f:
        json.dump(out_data, f, indent=2)
    print(f"\nSaved to results/p3_reduced_quartics_10_1_and_11_8.json ({time.time()-t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
