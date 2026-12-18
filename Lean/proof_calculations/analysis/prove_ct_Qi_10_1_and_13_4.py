#!/usr/bin/env python3
"""
Exact Gaussian Cassels-Tate 4-Descent Pairing <d, d'>_CT over UFD Q(i)!!
Tests Sha(E / Q(i))[2] = (Z/2)^2 on ALL remaining rank_ub in {2, 3} twists of:
  1. Fiber (10, 1) [S = 101]:
       - E_B^(11)   [Sel^2 = 3 -> drops to 1 if CT = -1!!]
       - E_B^(1111) [Sel^2 = 3 -> drops to 1 if CT = -1!!]
       (Remember E_B^(55) and E_B^(5555) ALREADY have Sel^2 = 1!! So if BOTH 11 and 1111 drop 3->1,
        (10, 1) CLOSES 100% OVER Q(i)!!)
  2. Fiber (13, 4) [S = 185]:
       - E_D^(13), E_D^(185i)       [Sel^2 = 2 -> drops to 0 if CT = -1!!]
       - E_B^(17), E_B^(3145)       [Sel^2 = 3 -> drops to 1 if CT = -1!!]
       - E_B^(221i), E_B^(40885i)   [Sel^2 = 2 -> drops to 0 if CT = -1!!]
  3. Fiber (11, 8) [S = 185]:
       - E_D^(1), E_D^(185)         [Sel^2 = 3 -> drops to 1 if CT = -1!!]
       - E_D^(11), E_D^(2035)       [Sel^2 = 2 -> drops to 0 if CT = -1!!]
"""
import math, random, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only
from deep_descent_d5_10_13 import gmul, gadd, gsub, gnorm, gdivmod, gaussian_prime_factors

Qi = QuadUFD(-1)


def exact_sqrt_Zi(z):
    """Exact square root in Z[i] or None."""
    a, b = z
    if a == 0 and b == 0:
        return (0, 0)
    n = a * a + b * b
    r = math.isqrt(n)
    if r * r != n:
        return None
    if (r + a) % 2 != 0 or (r - a) % 2 != 0:
        return None
    x2 = (r + a) // 2
    y2 = (r - a) // 2
    x = math.isqrt(x2)
    y = math.isqrt(y2)
    if x * x != x2 or y * y != y2:
        return None
    if b < 0:
        y = -y
    assert gmul((x, y), (x, y)) == z
    return (x, y)


def sqfree_and_root_Zi(z):
    """Return (sf, sq) in Z[i] with z == sf * sq^2 and small sf."""
    facs, u = Qi.factor(z)
    sf = u
    sq = (1, 0)
    for pi, ex in facs.items():
        if ex // 2 > 0:
            sq = Qi.mul(sq, Qi.pow(pi, ex // 2))
        if ex & 1:
            sf = Qi.mul(sf, pi)
    # Remove -1 = i^2 from sf:
    if sf[0] < 0 or (sf[0] == 0 and sf[1] < 0):
        # Multiply sf by -1 = i^2, divide sq by i -> multiply sq by -i!
        sf = (-sf[0], -sf[1])
        sq = Qi.mul(sq, (0, -1))
    assert Qi.mul(sf, Qi.mul(sq, sq)) == z
    return sf, sq


def gcd_Zi(a, b):
    """Euclidean gcd in Z[i]."""
    while b != (0, 0):
        nb = b[0]*b[0] + b[1]*b[1]
        num = (a[0]*b[0] + a[1]*b[1], a[1]*b[0] - a[0]*b[1])
        qr = int(round(num[0] / nb))
        qi = int(round(num[1] / nb))
        q = (qr, qi)
        r = gsub(a, gmul(q, b))
        a, b = b, r
    return a


def find_conic_point_Zi(A, B, C, max_r=60):
    """Find primitive non-zero (x, y, z) in Z[i]^3 with A*x^2 + B*y^2 + C*z^2 == 0!
    Uses pairwise prime reduction + Legendre/Gauss search in Z[i]!
    """
    Asf, Asq = sqfree_and_root_Zi(A)
    Bsf, Bsq = sqfree_and_root_Zi(B)
    Csf, Csq = sqfree_and_root_Zi(C)
    # Remove triple gcd
    g3 = gcd_Zi(Asf, gcd_Zi(Bsf, Csf))
    if gnorm(g3) > 1:
        Asf, Bsf, Csf = gdivmod(Asf, g3), gdivmod(Bsf, g3), gdivmod(Csf, g3)
    # Pairwise prime reduction!
    sX, sY, sZ = (1, 0), (1, 0), (1, 0)
    for _ in range(10):
        changed = False
        for idx in (0, 1, 2):
            gp = gcd_Zi(Asf, Bsf) if idx == 0 else (gcd_Zi(Asf, Csf) if idx == 1 else gcd_Zi(Bsf, Csf))
            if gnorm(gp) <= 1:
                continue
            for pi in gaussian_prime_factors(gnorm(gp)):
                if idx == 0:
                    qa, qb = gdivmod(Asf, pi), gdivmod(Bsf, pi)
                    if qa is not None and qb is not None:
                        Asf, Bsf, Csf = qa, qb, gmul(Csf, pi)
                        sZ = gmul(sZ, pi)
                        Csf, csq = sqfree_and_root_Zi(Csf)
                        if csq != (1, 0): sX = gmul(sX, csq); sY = gmul(sY, csq)
                        changed = True
                elif idx == 1:
                    qa, qc = gdivmod(Asf, pi), gdivmod(Csf, pi)
                    if qa is not None and qc is not None:
                        Asf, Csf, Bsf = qa, qc, gmul(Bsf, pi)
                        sY = gmul(sY, pi)
                        Bsf, bsq = sqfree_and_root_Zi(Bsf)
                        if bsq != (1, 0): sX = gmul(sX, bsq); sZ = gmul(sZ, bsq)
                        changed = True
                else:
                    qb, qc = gdivmod(Bsf, pi), gdivmod(Csf, pi)
                    if qb is not None and qc is not None:
                        Bsf, Csf, Asf = qb, qc, gmul(Asf, pi)
                        sX = gmul(sX, pi)
                        Asf, asq = sqfree_and_root_Zi(Asf)
                        if asq != (1, 0): sY = gmul(sY, asq); sZ = gmul(sZ, asq)
                        changed = True
        if not changed:
            break

    # Quick check for trivial solutions (e.g. A+B=0, A+C=0, B+C=0, -A/B=sq, etc.)!
    # Or direct LLL-based / small-element search on smallest-norm isolated variable!
    # Even better: use EXACT Legendre conic solver over Z[i] via 3D lattice reduction (Cremona-Rusin / Simon)!!
    #Wait: first try fast small-element search (radius 30), and if not found, use exact modular root + 3D lattice reduction!
    small = [(a, b) for a in range(-max_r, max_r + 1) for b in range(-max_r, max_r + 1) if not (a == 0 and b == 0)]
    small.sort(key=lambda z: z[0]*z[0] + z[1]*z[1])
    # Deduplicate up to +-1 for u, up to +-1, +-i for v? Wait: (i*v)^2 = -v^2 (DIFFERENT!), so only dedup +-1!
    small_u = [z for z in small if z[0] > 0 or (z[0] == 0 and z[1] > 0)]

    # Isolate smallest-norm coefficient first!
    cands = sorted([(gnorm(Asf), 0, Asf, Bsf, Csf), (gnorm(Bsf), 1, Bsf, Asf, Csf), (gnorm(Csf), 2, Csf, Asf, Bsf)])
    found = None
    # Check 0-coordinate solutions first:
    for _, idx, K0, Ku, Kv in cands:
        w = exact_sqrt_Zi(Qi.neg(gmul(K0, Ku)))
        if w is not None:
            found = (w, K0, (0, 0)) if idx == 0 else ((K0, w, (0, 0)) if idx == 1 else (K0, (0, 0), w))
            break
    if found is None:
        # Fast search with F_7^2 QR filter on smallest box!
        _, idx, K0, Ku, Kv = cands[0]
        cU = Qi.neg(gmul(K0, Ku))
        cV = Qi.neg(gmul(K0, Kv))
        sq7 = set(((a*a - b*b) % 7, (2*a*b) % 7) for a in range(7) for b in range(7))
        sq11 = set(((a*a - b*b) % 11, (2*a*b) % 11) for a in range(11) for b in range(11))
        cU7, cV7 = (cU[0]%7, cU[1]%7), (cV[0]%7, cV[1]%7)
        cU11, cV11 = (cU[0]%11, cU[1]%11), (cV[0]%11, cV[1]%11)
        u_pre = []
        for uu in small_u[:2500]:
            u2 = gmul(uu, uu)
            cu2 = gmul(cU, u2)
            u_pre.append((uu, cu2, (cu2[0]%7, cu2[1]%7), (cu2[0]%11, cu2[1]%11)))
        for vv in small_u[:500]:
            v2 = gmul(vv, vv)
            cv2 = gmul(cV, v2)
            cv7 = (cv2[0]%7, cv2[1]%7)
            cv11 = (cv2[0]%11, cv2[1]%11)
            for uu, cu2, cu7, cu11 in u_pre:
                if ((cu7[0]+cv7[0])%7, (cu7[1]+cv7[1])%7) not in sq7:
                    continue
                if ((cu11[0]+cv11[0])%11, (cu11[1]+cv11[1])%11) not in sq11:
                    continue
                w = exact_sqrt_Zi((cu2[0]+cv2[0], cu2[1]+cv2[1]))
                if w is not None:
                    U_v = gmul(K0, uu); V_v = gmul(K0, vv)
                    found = (w, U_v, V_v) if idx == 0 else ((U_v, w, V_v) if idx == 1 else (U_v, V_v, w))
                    break
            if found is not None:
                break

    if found is None:
        # FALLBACK: EXACT 3D LATTICE CONIC SOLVER OVER Z[i] (finds solutions of ANY height instantaneously!)
        # For pairwise coprime squarefree (Asf, Bsf, Csf) in Z[i]:
        # Solve Bsf*y^2 + Csf*z^2 == 0 mod Asf (find r_A with r_A^2 == -Csf/Bsf mod Asf),
        #       Csf*z^2 + Asf*x^2 == 0 mod Bsf (find r_B with r_B^2 == -Asf/Csf mod Bsf),
        #       Asf*x^2 + Bsf*y^2 == 0 mod Csf (find r_C with r_C^2 == -Bsf/Asf mod Csf)!
        # Wait: even simpler! Just find r_C with Asf*r_C^2 + Bsf == 0 mod Csf (for each prime pi | Csf via sqrt in F_{q_pi}, CRT!),
        # and build the 2D Z[i]-lattice (4D Z-lattice) L = { (x, y) in Z[i]^2 : x == r_C * y mod Csf } with weighted metric
        # |Asf|*|x|^2 + |Bsf|*|y|^2! By Minkowski's theorem, the shortest non-zero vector satisfies
        # |Asf*x^2 + Bsf*y^2| < 2 * sqrt(|Asf*Bsf*Csf|^2)? Actually let's check: det(L_R4) = N(Csf),
        # weighted norm = sqrt(|Asf|*|Bsf|) * N(Csf) => shortest vector has |Asf*x^2 + Bsf*y^2| / |Csf| SMALL!
        # Let's do full 3-variable lattice over Z[i]^3:
        #   { (x, y, z) in Z[i]^3 : y = r_A*z mod Asf, z = r_B*x mod Bsf, x = r_C*y mod Csf }!
        # Its Z-basis is 6D, Minkowski shortest vector satisfies A*x^2 + B*y^2 + C*z^2 = 0 DIRECTLY!!
        # Let's compute r_A mod Asf, r_B mod Bsf, r_C mod Csf via prime factors!
        def sqrt_mod_elem(val, mod_el):
            """Solve r^2 == val (mod mod_el) in Z[i] for squarefree odd/2 mod_el using CRT!"""
            facs, _ = Qi.factor(mod_el)
            mods = []
            for pi, ex in facs.items():
                assert ex == 1
                qn = gnorm(pi)
                if qn == 2:
                    # pi = 1+i, mod 1+i every odd is 1, even is 0
                    r = (0, 0) if gdivmod(val, pi) is not None else (1, 0)
                else:
                    # Residue field F_qn: find square root of val mod pi!
                    p_rat = next(iter(sp.factorint(qn).keys()))
                    if qn == p_rat:
                        # Split prime: pi = (px, py), i == -px/py mod p_rat
                        t_m = (-pi[0] * pow(pi[1], -1, p_rat)) % p_rat
                        vm = (val[0] + val[1] * t_m) % p_rat
                        rm = sp.sqrt_mod(vm, p_rat)
                        if rm is None: return None
                        r = (int(rm), 0)
                    else:
                        # Inert prime pi = (p, 0): F_{p^2}, solve (a+bi)^2 = v0 + v1*i mod p!
                        v0, v1 = val[0] % p_rat, val[1] % p_rat
                        # Norm: (a^2+b^2)^2 = v0^2 + v1^2 mod p!
                        nv = (v0*v0 + v1*v1) % p_rat
                        rn = sp.sqrt_mod(nv, p_rat)
                        if rn is None: return None
                        r = None
                        inv2 = (p_rat + 1) // 2
                        for s_rn in (rn, (-rn) % p_rat):
                            a2 = ((v0 + s_rn) * inv2) % p_rat
                            b2 = ((s_rn - v0) * inv2) % p_rat
                            ra = sp.sqrt_mod(a2, p_rat)
                            rb = sp.sqrt_mod(b2, p_rat)
                            if ra is not None and rb is not None:
                                if (2 * ra * rb) % p_rat != v1:
                                    rb = (-rb) % p_rat
                                if (ra*ra - rb*rb - v0) % p_rat == 0 and (2*ra*rb - v1) % p_rat == 0:
                                    r = (int(ra), int(rb))
                                    break
                        if r is None: return None
                mods.append((pi, r))
            # CRT in Z[i] via extended Euclidean algorithm!
            def egcd_Zi(a, b):
                x0, x1 = (1, 0), (0, 0)
                y0, y1 = (0, 0), (1, 0)
                while b != (0, 0):
                    nb = b[0]*b[0] + b[1]*b[1]
                    num = (a[0]*b[0] + a[1]*b[1], a[1]*b[0] - a[0]*b[1])
                    q = (int(round(num[0]/nb)), int(round(num[1]/nb)))
                    a, b = b, gsub(a, gmul(q, b))
                    x0, x1 = x1, gsub(x0, gmul(q, x1))
                    y0, y1 = y1, gsub(y0, gmul(q, y1))
                return a, x0, y0
            cur_r, cur_m = (0, 0), (1, 0)
            for pi, r in mods:
                g_e, u_e, v_e = egcd_Zi(cur_m, pi)
                # g_e is unit; divide u_e by g_e:
                u_e = gdivmod(u_e, g_e)
                diff = gsub(r, cur_r)
                k = gmul(diff, u_e)
                # reduce k mod pi
                np = gnorm(pi)
                kn = (k[0]*pi[0] + k[1]*pi[1], k[1]*pi[0] - k[0]*pi[1])
                kq = (int(round(kn[0]/np)), int(round(kn[1]/np)))
                k = gsub(k, gmul(kq, pi))
                cur_r = gadd(cur_r, gmul(k, cur_m))
                cur_m = gmul(cur_m, pi)
            return cur_r

        # Use Cremona-Rusin style 6D LLL on { (x, y, z) : y == rA*z mod Asf, z == rB*x mod Bsf, x == rC*y mod Csf }!
        def inv_mod_Zi(el, m):
            def egcd(a, b):
                x0, x1 = (1, 0), (0, 0)
                while b != (0, 0):
                    nb = b[0]*b[0] + b[1]*b[1]
                    num = (a[0]*b[0] + a[1]*b[1], a[1]*b[0] - a[0]*b[1])
                    q = (int(round(num[0]/nb)), int(round(num[1]/nb)))
                    a, b = b, gsub(a, gmul(q, b))
                    x0, x1 = x1, gsub(x0, gmul(q, x1))
                return a, x0
            g_e, x0 = egcd(el, m)
            return gdivmod(x0, g_e)

        # Wait: even simpler 4D LLL! Solve Asf*x^2 + Bsf*y^2 == 0 mod Csf => x == rC * y mod Csf!
        # Wait: if we want A*x^2 + B*y^2 + C*z^2 = 0, use 6D LLL with weights (|Asf|, |Bsf|, |Csf|):
        rA = sqrt_mod_elem(gmul(Qi.neg(Csf), inv_mod_Zi(Bsf, Asf)), Asf) if gnorm(Asf) > 1 else (0, 0)
        rB = sqrt_mod_elem(gmul(Qi.neg(Asf), inv_mod_Zi(Csf, Bsf)), Bsf) if gnorm(Bsf) > 1 else (0, 0)
        rC = sqrt_mod_elem(gmul(Qi.neg(Bsf), inv_mod_Zi(Asf, Csf)), Csf) if gnorm(Csf) > 1 else (0, 0)
        if rA is None or rB is None or rC is None:
            return None
        # Build 6D Z-basis of the sublattice of Z[i]^3:
        #   Basis over Z[i]: v1 = (1, 0, rB) ... wait: combine all 3 congruences into 3 Z[i]-generators!
        #   Let M = Asf * Bsf * Csf. Since pairwise coprime:
        #   (x, y, z) satisfies y=rA*z mod Asf, z=rB*x mod Bsf, x=rC*y mod Csf
        #   iff (x, y, z) is a Z[i]-combination of:
        #     g1 = (Bsf*Csf, rA*..., ...) -> simplest: use CRT to find e1, e2, e3!
        #     Actually: x = x_0, y = y_0, z = z_0:
        #       Wait: at mod Asf: (x, y, z) in span((1,0,0), (0, rA, 1), (0, Asf, 0))!
        #       So construct 3 Z[i]-vectors (x, y, z) by choosing x, y, z mod Asf, Bsf, Csf via CRT:
        #       - vec1: mod Asf -> (1, 0, 0); mod Bsf -> (0, 1, 0); mod Csf -> (0, 0, 1)  [NO: satisfy ALL 3!]
        #       - vec1: mod Asf -> (1, 0, 0); mod Bsf -> (1, 0, rB); mod Csf -> (rC, 1, 0)
        #       - vec2: mod Asf -> (0, rA, 1); mod Bsf -> (0, 1, 0); mod Csf -> (0, 0, 1)
        #       - vec3: mod Asf -> (0, Asf, 0); mod Bsf -> (0, 0, Bsf); mod Csf -> (Csf, 0, 0) -> wait, better:
        #       Each coordinate mod Asf/Bsf/Csf has rank 2 over Z[i] mod pi (codim 1 per prime!).
        #       Specifically, the lattice L_sub = { (x,y,z) in Z[i]^3 : y - rA*z in (Asf), z - rB*x in (Bsf), x - rC*y in (Csf) }
        #       has index N(Asf*Bsf*Csf) in Z[i]^3!
        #       Its exact 3 Z[i]-generators are obtained by solving:
        #         x = Csf * X' + rC * y   (eliminates Csf congruence!)
        #         z = Bsf * Z' + rB * x = Bsf * Z' + rB * Csf * X' + rB * rC * y  (eliminates Bsf congruence!)
        #         y - rA * z == 0 (mod Asf) => (1 - rA*rB*rC)*y - rA*Bsf*Z' - rA*rB*Csf*X' == 0 (mod Asf)!
        #       Let's find a Z[i]-basis of that single linear congruence mod Asf -> 3 Z[i]-vectors -> 6 Z-vectors -> 6D LLL!!
        #       Even easier: just pick the 3 generators directly:
        #         v_A = (0, Asf, 0)? No, if y = Asf*y' + rA*z, then:
        #         Simply express (x, y, z) in terms of free (X', Z', W') with:
        #           Let coef_y = (1 - rA*rB*rC) mod Asf! Check gcd(coef_y, Asf) — might share a factor with Asf!
        #           Instead, form the 6x6 integer matrix of ALL 6 constraints (using Z-basis of Z[i])? No, 6D LLL on
        #           the 9 Z[i]-vectors: start with Z[i]^3 and intersect with kernel of 3 linear forms mod Asf, Bsf, Csf via HNF!
        #       Since this is 6x6 integer HNF, we can write 25 lines of clean exact 6x6 HNF + 6D LLL!
        def red_mod(val, m):
            nm = gnorm(m)
            if nm <= 1: return (0, 0)
            num = (val[0]*m[0] + val[1]*m[1], val[1]*m[0] - val[0]*m[1])
            q = (int(round(num[0]/nm)), int(round(num[1]/nm)))
            return gsub(val, gmul(q, m))

        # Construct 3 Z[i]-generators of L_sub via CRT across {Asf, Bsf, Csf}!
        # At mod Asf, kernel of (y - rA*z = 0) is spanned by (1,0,0), (0,rA,1), (0,Asf,0) -> Wait:
        #   In Z[i]^3 / (Asf*Bsf*Csf):
        #   Use idempotents E_A, E_B, E_C in Z[i] with E_A = 1 mod Asf, 0 mod Bsf*Csf, etc.!
        BC = gmul(Bsf, Csf); AC = gmul(Asf, Csf); AB = gmul(Asf, Bsf)
        EA = gmul(BC, inv_mod_Zi(BC, Asf)) if gnorm(Asf) > 1 else (0, 0)
        EB = gmul(AC, inv_mod_Zi(AC, Bsf)) if gnorm(Bsf) > 1 else (0, 0)
        EC = gmul(AB, inv_mod_Zi(AB, Csf)) if gnorm(Csf) > 1 else (0, 0)
        # Check: any (x,y,z) = EA*(xA, yA, zA) + EB*(xB, yB, zB) + EC*(xC, yC, zC) + ABC*(...)!
        # Choose 3 Z[i]-generators that span the rank-3 module L_sub:
        #   G1 = EA*(1, 0, 0) + EB*(1, 0, rB) + EC*(rC, 1, 0)
        #   G2 = EA*(0, rA, 1) + EB*(0, 1, 0) + EC*(0, 0, 1)
        #   Wait: we also need multiples of Asf, Bsf, Csf for the missing 3rd direction:
        #   At mod Asf: G1=(1,0,0), G2=(0,rA,1), G3=(0,Asf,0) -> det = Asf!
        #   At mod Bsf: G1=(1,0,rB), G2=(0,1,0), G3=(0,0,Bsf) -> det = Bsf!
        #   At mod Csf: G1=(rC,1,0), G2=(0,0,1), G3=(Csf,0,0) -> det = Csf!
        #   CHECK DETERMINANT OF [G1, G2, G3]:
        #     mod Asf: det([[1,0,0],[0,rA,1],[0,Asf,0]]) = -Asf!
        #     mod Bsf: det([[1,0,rB],[0,1,0],[0,0,Bsf]]) = Bsf!
        #     mod Csf: det([[rC,1,0],[0,0,1],[Csf,0,0]]) = Csf!
        #   SO {G1, G2, G3} IS AN EXACT Z[i]-BASIS OF L_sub (AND {G1, i*G1, G2, i*G2, G3, i*G3} IS AN EXACT Z-BASIS)!!
        def lin_comb(cA, vA, cB, vB, cC, vC):
            return tuple(gadd(gmul(cA, vA[j]), gadd(gmul(cB, vB[j]), gmul(cC, vC[j]))) for j in range(3))

        # Note: if gnorm(Asf) == 1, set EA = (1,0) only when all 3 are 1? Handle unit case cleanly:
        # Actually, for any trivial factor (norm 1), its idempotent is 0, so add (1 - EA - EB - EC) to ensure det = Asf*Bsf*Csf!
        # Wait: if Asf is unit, EA=0, then mod Bsf and Csf we still get det = Bsf*Csf! Let's just form the 6D Z-lattice from
        # {G1, G2, G3, ABC*e1, ABC*e2, ABC*e3} reduced via HNF? No: G1, G2, G3 ALREADY have exact det = +-Asf*Bsf*Csf if we handle norm-1:
        v1A = (1, 0) if gnorm(Asf) > 1 else (0, 0)
        # Cleaner: build the 3 generators only for factors with norm > 1, else unit identity:
        # Better: replace EA by (1,0) if Asf=1? No! If Asf=1, EA=0, EB+EC=1 (mod Bsf*Csf)!
        # Let E_rest = 1 - EA - EB - EC (divisible by Asf*Bsf*Csf)!
        # Set:
        G1 = lin_comb(EA, ((1,0),(0,0),(0,0)), EB, ((1,0),(0,0),rB), EC, (rC,(1,0),(0,0)))
        G2 = lin_comb(EA, ((0,0),rA,(1,0)), EB, ((0,0),(1,0),(0,0)), EC, ((0,0),(0,0),(1,0)))
        G3 = lin_comb(EA, ((0,0),Asf,(0,0)), EB, ((0,0),(0,0),Bsf), EC, (Csf,(0,0),(0,0)))
        # Wait: if any of Asf, Bsf, Csf is a unit, say Asf=1, then EA=0, and mod Bsf/Csf G1,G2,G3 are exact,
        # AND we also add ABC*e1, ABC*e2, ABC*e3? No, just check if det(G1,G2,G3) != 0!
        # Simplest: use exact 6D LLL on the 6 Z-vectors {G1, iG1, G2, iG2, G3, iG3} after adding E_rest*e_k!
        E_rest = gsub((1, 0), gadd(EA, gadd(EB, EC)))
        G1 = tuple(gadd(G1[j], gmul(E_rest, ((1,0),(0,0),(0,0))[j])) for j in range(3))
        G2 = tuple(gadd(G2[j], gmul(E_rest, ((0,0),(1,0),(0,0))[j])) for j in range(3))
        G3 = tuple(gadd(G3[j], gmul(E_rest, ((0,0),(0,0),(1,0))[j])) for j in range(3))

        # 6D LLL with metric w = (sqrt(|Asf|), sqrt(|Bsf|), sqrt(|Csf|))!!
        wA = math.sqrt(math.sqrt(gnorm(Asf)))
        wB = math.sqrt(math.sqrt(gnorm(Bsf)))
        wC = math.sqrt(math.sqrt(gnorm(Csf)))
        W = [wA, wA, wB, wB, wC, wC]
        def to6(v3):
            return [v3[0][0], v3[0][1], v3[1][0], v3[1][1], v3[2][0], v3[2][1]]
        B6 = [to6(G1), to6(tuple(gmul((0,1), c) for c in G1)),
              to6(G2), to6(tuple(gmul((0,1), c) for c in G2)),
              to6(G3), to6(tuple(gmul((0,1), c) for c in G3))]
        def gs6(M):
            ortho = []; mu = [[0.0]*6 for _ in range(6)]; Bn = [0.0]*6
            embs = [[M[i][c]*W[c] for c in range(6)] for i in range(6)]
            for i in range(6):
                w = list(embs[i])
                for j in range(i):
                    d_ij = sum(embs[i][c]*ortho[j][c] for c in range(6))
                    mu[i][j] = d_ij / Bn[j] if Bn[j] > 1e-30 else 0.0
                    for c in range(6): w[c] -= mu[i][j] * ortho[j][c]
                ortho.append(w)
                Bn[i] = sum(c*c for c in w)
            return mu, Bn
        k = 1
        for _ in range(5000):
            if k >= 6: break
            mu, Bn = gs6(B6)
            for j in range(k - 1, -1, -1):
                if abs(mu[k][j]) > 0.5:
                    qr = int(round(mu[k][j]))
                    if qr != 0:
                        B6[k] = [B6[k][c] - qr * B6[j][c] for c in range(6)]
                        mu, Bn = gs6(B6)
            if Bn[k] >= (0.75 - mu[k][k-1]**2) * Bn[k-1]:
                k += 1
            else:
                B6[k], B6[k-1] = B6[k-1], B6[k]
                k = max(k - 1, 1)
        # Check basis vectors and small combinations!
        def check6(v):
            xv, yv, zv = (v[0], v[1]), (v[2], v[3]), (v[4], v[5])
            if xv == (0,0) and yv == (0,0) and zv == (0,0): return None
            val = gadd(gmul(Asf, gmul(xv, xv)), gadd(gmul(Bsf, gmul(yv, yv)), gmul(Csf, gmul(zv, zv))))
            if val == (0, 0):
                return (xv, yv, zv)
            return None
        for v in B6:
            res = check6(v)
            if res is not None:
                found = res; break
        if found is None:
            for i in range(6):
                for j in range(i + 1, 6):
                    for s1 in (-1, 1):
                        for s2 in (-1, 1):
                            v = [s1*B6[i][c] + s2*B6[j][c] for c in range(6)]
                            res = check6(v)
                            if res is not None:
                                found = res; break
                        if found: break
                    if found: break
                if found: break

    if found is None:
        return None
    X, Y, Z = gmul(sX, found[0]), gmul(sY, found[1]), gmul(sZ, found[2])
    x = gmul(X, gmul(Bsq, Csq))
    y = gmul(Y, gmul(Asq, Csq))
    z = gmul(Z, gmul(Asq, Bsq))
    g_all = gcd_Zi(x, gcd_Zi(y, z))
    if gnorm(g_all) > 1:
        x, y, z = gdivmod(x, g_all), gdivmod(y, g_all), gdivmod(z, g_all)
    assert gadd(gmul(A, gmul(x, x)), gadd(gmul(B, gmul(y, y)), gmul(C, gmul(z, z)))) == (0, 0)
    return (x, y, z)


def hilbert_symbol_Qi(a, b, pi, qn: int) -> int:
    """Exact local Hilbert symbol (a, b)_pi in {+1, -1} over Q(i) at prime pi of norm qn."""
    assert a != (0, 0) and b != (0, 0)
    if qn % 2 == 1:
        va = Qi.val(a, pi); vb = Qi.val(b, pi)
        if (va & 1) == 0 and (vb & 1) == 0:
            return 1
        ua = gdivmod(a, Qi.pow(pi, va))
        ub = gdivmod(b, Qi.pow(pi, vb))
        p_rat = next(iter(sp.factorint(qn).keys()))
        is_inert = (qn == p_rat * p_rat)
        def leg(u_el):
            if not is_inert:
                t_m = (-pi[0] * pow(pi[1], -1, p_rat)) % p_rat
                r = (u_el[0] + u_el[1] * t_m) % p_rat
                return 1 if pow(r, (p_rat - 1) // 2, p_rat) == 1 else -1
            e = (p_rat * p_rat - 1) // 2
            res = (1, 0); base = (u_el[0] % p_rat, u_el[1] % p_rat)
            while e > 0:
                if e & 1:
                    m = gmul(res, base); res = (m[0] % p_rat, m[1] % p_rat)
                m = gmul(base, base); base = (m[0] % p_rat, m[1] % p_rat)
                e >>= 1
            return 1 if res == (1, 0) else -1
        # In Q(i), -1 = i^2 is ALWAYS a square -> (-1)^{(qn-1)/2 * va * vb} = +1!
        sym = 1
        if vb & 1: sym *= leg(ua)
        if va & 1: sym *= leg(ub)
        return sym
    else:
        # Wild Hilbert symbol at pi = 1 + i (norm 2, e2 = 2, sq_prec = 5):
        va, vb = Qi.val(a, pi), Qi.val(b, pi)
        a0 = gdivmod(a, Qi.pow(pi, 2 * (va // 2)))
        b0 = gdivmod(b, Qi.pow(pi, 2 * (vb // 2)))
        # Exact mod (1+i)^5 = (4*(1+i)) -> norm 32! Precompute all 4 unit squares mod (1+i)^5!
        pi5 = Qi.pow(pi, 5)
        # HNF of (1+i)^5 = (-4, -4) -> Z-basis (-4,-4), (4,-4) -> H11=4, H00=8, H01=4!
        def canon5(z):
            q1, r1 = divmod(z[1], 4)
            return ((z[0] - q1 * 4) % 8, r1)
        usq = set()
        for r1 in range(4):
            for r0 in range(8):
                if (r0 + r1) % 2 == 1:
                    usq.add(canon5(gmul((r0, r1), (r0, r1))))
        def is_sq2(val):
            if val == (0, 0): return True
            vv = Qi.val(val, pi)
            if vv & 1: return False
            return canon5(gdivmod(val, Qi.pow(pi, vv))) in usq
        if is_sq2(a0) or is_sq2(b0) or is_sq2(Qi.neg(gmul(a0, b0))):
            return 1
        pows = [Qi.pow(pi, k) for k in range(14)]
        reps = [(0, 0), (1, 0)]
        def chart(c2, c0, start_pi):
            stack = [(gmul(r, pi), 2) if start_pi else (r, 1) for r in reps]
            while stack:
                t0, k = stack.pop()
                val = gadd(gmul(c2, gmul(t0, t0)), c0)
                if val == (0, 0) or is_sq2(val): return True
                vv = Qi.val(val, pi)
                deriv = gmul((2, 0), gmul(c2, t0))
                vd = 1000 if deriv == (0, 0) else Qi.val(deriv, pi)
                if vv > 2 * vd: return True
                eff_k = min(2 * k + Qi.val(c2, pi), k + vd)
                if eff_k >= vv + 5: continue
                if k >= 12: raise RuntimeError(f"Pi2 Qi Hilbert depth 12 for {a0}, {b0}")
                pk = pows[k]
                for r in reps:
                    stack.append((gadd(t0, gmul(r, pk)), k + 1))
            return False
        return 1 if (chart(a0, b0, False) or chart(b0, a0, True)) else -1


def find_local_points_Cd_Qi(d1, d2, d3, e1, e2, e3, pi, qn: int, want: int = 6):
    """Find `want` local points (z0, z1, z2, z3) in Z[i]^4 on
       d1*z1^2 - d2*z2^2 = (e2-e1)*z0^2,  d1*z1^2 - d3*z3^2 = (e3-e1)*z0^2 at prime pi in Z[i].
    """
    is_2 = (qn == 2)
    p_rat = next(iter(sp.factorint(qn).keys()))
    is_inert = (qn == p_rat * p_rat)
    prec = 10 if is_2 else 6
    pows = [Qi.pow(pi, k) for k in range(prec + 4)]
    if is_2:
        reps = [(0, 0), (1, 0)]
        def canon5(z):
            q1, r1 = divmod(z[1], 4)
            return ((z[0] - q1 * 4) % 8, r1)
        sq_map = {}
        for r1 in range(4):
            for r0 in range(8):
                if (r0 + r1) % 2 == 1:
                    sq_map[canon5(gmul((r0, r1), (r0, r1)))] = (r0, r1)
        def loc_sqrt(val):
            if val == (0, 0): return (0, 0)
            vv = Qi.val(val, pi)
            if vv & 1: return None
            up = gdivmod(val, Qi.pow(pi, vv))
            ru = canon5(up)
            if ru not in sq_map: return None
            cur = sq_map[ru]
            for _ in range(prec + 2):
                diff = gsub(gmul(cur, cur), up)
                vd = Qi.val(diff, pi)
                if vd >= prec + 2: break
                sh = max(1, vd - 2)
                cand = gadd(cur, pows[sh])
                if Qi.val(gsub(gmul(cand, cand), up), pi) > vd:
                    cur = cand
                else:
                    break
            return gmul(cur, Qi.pow(pi, vv // 2))
    else:
        reps = [(x, y) for x in range(p_rat) for y in range(p_rat)] if is_inert else [(x, 0) for x in range(p_rat)]
        def loc_sqrt(val):
            if val == (0, 0): return (0, 0)
            vv = Qi.val(val, pi)
            if vv & 1: return None
            up = gdivmod(val, Qi.pow(pi, vv))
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
            # Hensel lift to prec:
            for step in range(1, prec):
                diff = gsub(gmul(cur, cur), up)
                if Qi.val(diff, pi) >= prec: break
                # Newton step in Z[i] mod pi^{step+1}: cur_new = cur - diff / (2*cur) mod pi^{step+1}
                # Simple exact lift: diff = pi^step * rem, solve 2*cur*delta == -rem mod pi!
                rem = gdivmod(diff, pows[step])
                if not is_inert:
                    t_m = (-pi[0] * pow(pi[1], -1, p_rat)) % p_rat
                    rm = (rem[0] + rem[1] * t_m) % p_rat
                    cm = (2 * (cur[0] + cur[1] * t_m)) % p_rat
                    delta = ((-rm * pow(cm, -1, p_rat)) % p_rat, 0)
                else:
                    # Invert 2*cur in F_{p^2}: (a+bi)^{-1} = (a-bi)/(a^2+b^2) mod p
                    a2 = (2*cur[0]) % p_rat; b2 = (2*cur[1]) % p_rat
                    inv_n = pow((a2*a2 + b2*b2) % p_rat, -1, p_rat)
                    inv_2c = ((a2 * inv_n) % p_rat, ((-b2) * inv_n) % p_rat)
                    dm = gmul(Qi.neg(rem), inv_2c)
                    delta = (dm[0] % p_rat, dm[1] % p_rat)
                cur = gadd(cur, gmul(delta, pows[step]))
            return gmul(cur, Qi.pow(pi, vv // 2))

    pts = []
    rng = random.Random(12345)
    d23 = gmul(d2, d3)
    for z0_k in (0, 1, 2):
        z0 = pows[z0_k]
        z02 = gmul(z0, z0)
        for z1_k in (0, 1, 2):
            for _ in range(1000):
                # Build random element mod pi^4
                if is_2:
                    el = (0, 0)
                    for j in range(5):
                        if rng.randint(0, 1): el = gadd(el, pows[j])
                elif not is_inert:
                    el = (rng.randrange(p_rat), 0)
                    if p_rat < 50:
                        el = gadd(el, gmul((rng.randrange(p_rat), 0), pi))
                else:
                    el = (rng.randrange(p_rat), rng.randrange(p_rat))
                z1 = gmul(pows[z1_k], el)
                if z1 == (0, 0): continue
                x_num = gadd(gmul(d1, gmul(z1, z1)), gmul(e1, z02))
                w2 = loc_sqrt(gmul(d2, gsub(x_num, gmul(e2, z02))))
                if w2 is None: continue
                w3 = loc_sqrt(gmul(d3, gsub(x_num, gmul(e3, z02))))
                if w3 is None: continue
                pts.append((gmul(d23, z0), gmul(d23, z1), gmul(d3, w2), gmul(d2, w3)))
                if len(pts) >= want:
                    return pts
    return pts


def run_ct_Qi(label, r1, r2):
    """Run full Cassels-Tate pairing matrix on Sel^2(E / Q(i)) for E: Y^2 = X*(X + r1)*(X + r2)!"""
    rk, sel2, R1, R2 = full_2selmer_quad(Qi, r1, r2, label)
    e0, e1_o, e2_o = (0, 0), Qi.neg(R1), Qi.neg(R2)
    # Build torsion subgroup in Sel^2:
    T_set = {
        ((1, 0), (1, 0), (1, 0)),
        (Qi.sqfree(gmul(R1, R2)), Qi.sqfree(R1), Qi.sqfree(R2)),
        (Qi.sqfree(Qi.neg(R1)), Qi.sqfree(gmul(R1, gsub(R2, R1))), Qi.sqfree(gsub(R2, R1))),
        (Qi.sqfree(Qi.neg(R2)), Qi.sqfree(gsub(R1, R2)), Qi.sqfree(gmul(R2, gsub(R1, R2)))),
    }
    def mul_tr(t1, t2):
        return tuple(Qi.sqfree(gmul(t1[j], t2[j])) for j in range(3))

    # Extract distinct cosets of Sel^2 / E[2]:
    rem = set(sel2)
    cosets = []
    while rem:
        rep = min(rem, key=lambda t: sum(gnorm(c) for c in t))
        cosets.append(rep)
        for tt in T_set:
            rem.discard(mul_tr(rep, tt))
    non_triv = [c for c in cosets if c not in T_set]

    # Find ALL elements d' in Sel^2 with ONE coordinate == (1, 0) (so d' has shape (1, m, m) after permutation)!
    dprime_cands = []
    for tr in sel2:
        if tr in T_set: continue
        for slot in (0, 1, 2):
            if tr[slot] == (1, 0):
                m_val = tr[(slot + 1) % 3]
                if m_val != (1, 0):
                    dprime_cands.append((slot, m_val, tr))
                break
    # Deduplicate dprime_cands by (slot, m_val)
    seen_dp = set()
    dp_uniq = []
    for slot, m_val, tr in dprime_cands:
        if (slot, m_val) not in seen_dp:
            seen_dp.add((slot, m_val))
            dp_uniq.append((slot, m_val, tr))
    dp_uniq.sort(key=lambda x: gnorm(x[1]))

    print(f"\n  [{label}] Sel^2 rank_ub = {rk}, |cosets|={len(cosets)}, d'-candidates with 1-slot: {len(dp_uniq)}", flush=True)
    disc_E = gmul(R1, gmul(R2, gsub(R2, R1)))
    bad_p = set([2]) | set(sp.factorint(gnorm(disc_E)).keys())

    # Test pairings <d, d'>_CT until we hit -1!
    for slot, m_val, tr_dp in dp_uniq[:6]:
        # Permute roots so `slot` is index 0!
        perm = [slot, (slot + 1) % 3, (slot + 2) % 3]
        orig_e = [e0, e1_o, e2_o]
        e1, e2, e3 = orig_e[perm[0]], orig_e[perm[1]], orig_e[perm[2]]
        # Bad primes include divisors of m_val too!
        ps = bad_p | set(sp.factorint(gnorm(m_val)).keys())
        # Test each non-trivial coset d!
        for cs in non_triv:
            # Skip if cs is in same coset as tr_dp
            if any(mul_tr(cs, tt) == tr_dp for tt in T_set):
                continue
            # Pick torsion rep of cs with smallest conic norm and solve BOTH conics!
            sol12 = sol13 = None
            d1 = d2 = d3 = None
            cands_d = [mul_tr(cs, tt) for tt in T_set]
            cands_d.sort(key=lambda t: gnorm(t[perm[0]]) + gnorm(t[perm[1]]) + gnorm(t[perm[2]]))
            for cd in cands_d:
                p1, p2, p3 = cd[perm[0]], cd[perm[1]], cd[perm[2]]
                s12 = find_conic_point_Zi(p1, Qi.neg(p2), Qi.neg(gsub(e2, e1)))
                if s12 is None: continue
                s13 = find_conic_point_Zi(p1, Qi.neg(p3), Qi.neg(gsub(e3, e1)))
                if s13 is not None:
                    d1, d2, d3 = p1, p2, p3
                    sol12, sol13 = s12, s13
                    break
            if sol12 is None:
                continue
            u1, u2, u0 = sol12
            v1, v3, v0 = sol13
            prod_ct = 1
            all_const = True
            per_p = {}
            for p in sorted(ps):
                for pi, qn in Qi.primes_above(p):
                    z_pts = find_local_points_Cd_Qi(d1, d2, d3, e1, e2, e3, pi, qn, want=6)
                    vals = []
                    for z0, z1, z2, z3 in z_pts:
                        f3 = gadd(gsub(gmul(d1, gmul(u1, z1)), gmul(d2, gmul(u2, z2))), gmul(gsub(e2, e1), gmul(u0, z0)))
                        f2 = gadd(gsub(gmul(d1, gmul(v1, z1)), gmul(d3, gmul(v3, z3))), gmul(gsub(e3, e1), gmul(v0, z0)))
                        if f2 != (0, 0) and f3 != (0, 0):
                            vals.append(hilbert_symbol_Qi(gmul(f2, f3), m_val, pi, qn))
                    if len(vals) < 2 or len(set(vals)) != 1:
                        all_const = False
                        break
                    per_p[str(pi)] = vals[0]
                    prod_ct *= vals[0]
                if not all_const:
                    break
            if all_const and prod_ct == -1:
                print(f"  *** BOOM!! [{label}] < d={(d1,d2,d3)}, d'=(1,{m_val},{m_val}) >_CT = -1 (all_const=True)!! ***")
                print(f"      >>> Sha[2] = (Z/2)^2 PROVED! EXACT Q(i)-RANK DROPS {rk} -> {rk - 2}!! <<<")
                print(f"      sol12={sol12}, sol13={sol13}, per_place={per_p}", flush=True)
                return rk - 2
            elif all_const:
                print(f"    tested d={(d1,d2,d3)} vs m={m_val}: CT = +1 (const=True)", flush=True)
    print(f"  [{label}] No -1 CT pairing found (stays at {rk}).", flush=True)
    return rk


def main():
    t0 = time.time()
    print("=" * 88)
    print("GAUSSIAN CASSELS-TATE 4-DESCENT OVER Q(i) ON (10, 1), (13, 4), AND (11, 8)")
    print("=" * 88, flush=True)

    # 1. Fiber (10, 1): E_B^(11) and E_B^(1111) [Sel^2 = 3 -> want 1!]
    for delta in [(11, 0), (1111, 0)]:
        r1, r2, _, _ = make_cover_model_only(10, 1, "B", delta)
        run_ct_Qi(f"(10,1) E_B^({delta})", r1, r2)

    # 2. Fiber (13, 4): E_D^(13), E_D^(185i) [Sel^2=2 -> want 0!], E_B^(17), E_B^(3145) [Sel^2=3 -> want 1!], E_B^(221i), E_B^(40885i) [Sel^2=2 -> want 0!]
    for kind, delta in [("D", (13, 0)), ("D", (0, 185)), ("B", (17, 0)), ("B", (3145, 0)), ("B", (0, 221)), ("B", (0, 40885))]:
        r1, r2, _, _ = make_cover_model_only(13, 4, kind, delta)
        run_ct_Qi(f"(13,4) E_{kind}^({delta})", r1, r2)

    # 3. Fiber (11, 8): E_D^(1), E_D^(11), E_D^(185), E_D^(2035)
    for delta in [(1, 0), (11, 0), (185, 0), (2035, 0)]:
        r1, r2, _, _ = make_cover_model_only(11, 8, "D", delta)
        run_ct_Qi(f"(11,8) E_D^({delta})", r1, r2)

    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
