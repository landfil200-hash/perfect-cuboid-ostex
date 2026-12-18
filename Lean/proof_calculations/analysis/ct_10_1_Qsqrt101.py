#!/usr/bin/env python3
"""
EXACT Q(sqrt(101)) CASSELS-TATE 4-DESCENT ON FIBER (10, 1) [S = 101] DEGREE-4 (4-ROOT) COVERS!!
Uses PARI/GP rnfisnorm for 100%-complete conic solving over K = Q(sqrt(101)) (no box limits!),
high-precision local square roots & local points at ALL bad primes (including inert 2, ramified sqrt(101),
and both real places sigma_1, sigma_2!), and 6-way invariance verification (skew-symmetry, alternating,
torsion invariance)!

Targets on Fiber (10, 1) [S = 101]:
  - F_f2 (1-param cover, ONLY 1 conjugate pair for ENTIRE fiber (10,1)!): R1=(-605,110), R2=(5,0), Sel2=3, rn=-1!
  - F_f1 (1-param cover, ONLY 1 conjugate pair for ENTIRE fiber (10,1)!): R1=(495,110), R2=(500,110), Sel2=3, rn=-1!
  - F_d1 (1-param cover, ONLY 1 conjugate pair for ENTIRE fiber (10,1)!): R1=(-4510,-990), R2=(-55,0), Sel2=3, rn=-1!
  - G2(46,9) (2-param cover; its ONLY sibling G2(55,-9) ALREADY has Sel2=1!): R1=(-10010,-2200), R2=(-55,0), Sel2=3, rn=-1!
IF ANY OF THESE DROPS 3 -> 1, FIBER (10, 1) [S = 101] CLOSES 100.000% UNCONDITIONALLY!!
"""
import math, random, subprocess, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad

K = QuadUFD(101)


def solve_conic_K101_gp(a, b, c):
    """Solve a*x^2 + b*y^2 + c*z^2 = 0 in O_K = Z[(1+sqrt(101))/2] using PARI/GP rnfisnorm!
    Returns primitive (x, y, z) in O_K^3 with a*x^2 + b*y^2 + c*z^2 == 0, or None.
    """
    # Check trivial zero cases:
    if K.add(a, b) == (0, 0): return ((1, 0), (1, 0), (0, 0))
    if K.add(a, c) == (0, 0): return ((1, 0), (0, 0), (1, 0))
    if K.add(b, c) == (0, 0): return ((0, 0), (1, 0), (1, 0))
    # First check if -b/a, -c/a, or -c/b is a square in K!
    def check_sq(u, v):
        # Is u*v a square in K?
        pr = K.mul(u, v)
        if K.sqfree(pr) == (1, 0):
            # Find sqrt via GP!
            gp = f"nf=nfinit(y^2-y-25); w=Mod(y,y^2-y-25); r=nfroots(nf, x^2 - (({pr[0]})+({pr[1]})*w)); print(lift(r[1])); quit;"
            p = subprocess.run(["gp", "-q"], input=gp, text=True, capture_output=True, timeout=15)
            out = p.stdout.strip()
            if out:
                # Parse a + b*y
                expr = sp.sympify(out.replace("^", "**"))
                y = sp.Symbol("y")
                c0 = int(expr.subs(y, 0))
                c1 = int(sp.diff(expr, y))
                return (c0, c1)
        return None

    sr = check_sq(a, K.neg(b))
    if sr is not None: return (sr, a, (0, 0))
    sr = check_sq(a, K.neg(c))
    if sr is not None: return (sr, (0, 0), a)
    sr = check_sq(b, K.neg(c))
    if sr is not None: return ((0, 0), sr, b)

    # General case: solve (a*x)^2 + (a*b)*y^2 = (-a*c)*z^2  <=>  N_{L/K}(u + v*sqrt(-a*b)) = -a*c!
    D_rel = K.neg(K.mul(a, b))
    rhs = K.neg(K.mul(a, c))
    gp = f"""{{
K = bnfinit(y^2 - y - 25);
w = Mod(y, y^2 - y - 25);
D = ({D_rel[0]}) + ({D_rel[1]})*w;
R = ({rhs[0]}) + ({rhs[1]})*w;
T = rnfisnorminit(K, x^2 - D);
sol = rnfisnorm(T, R);
if(sol[2] == 1,
  u = lift(polcoeff(lift(sol[1]), 0));
  v = lift(polcoeff(lift(sol[1]), 1));
  print("OK");
  print(u);
  print(v);
,
  print("NO");
);
}}
quit;
"""
    p = subprocess.run(["gp", "-q"], input=gp, text=True, capture_output=True, timeout=30)
    lines = [ln.strip() for ln in p.stdout.strip().splitlines() if ln.strip()]
    if not lines or lines[0] != "OK":
        return None
    y = sp.Symbol("y")
    u_expr = sp.Rational(1) * sp.sympify(lines[1])
    v_expr = sp.Rational(1) * sp.sympify(lines[2])
    u0, u1 = sp.fraction(sp.together(u_expr.subs(y, 0))), sp.fraction(sp.together(sp.diff(u_expr, y)))
    v0, v1 = sp.fraction(sp.together(v_expr.subs(y, 0))), sp.fraction(sp.together(sp.diff(v_expr, y)))
    # Clear denominators: u = (u0n/u0d) + (u1n/u1d)*w, v = (v0n/v0d) + (v1n/v1d)*w
    den = math.lcm(int(u0[1]), int(u1[1]), int(v0[1]), int(v1[1]))
    U = (int(u0[0]) * (den // int(u0[1])), int(u1[0]) * (den // int(u1[1])))
    V = (int(v0[0]) * (den // int(v0[1])), int(v1[0]) * (den // int(v1[1])))
    # U^2 - D*V^2 = R * den^2  =>  U^2 + a*b*V^2 + a*c*den^2 = 0
    # Multiply by a: a*(U)^2 + b*(a*V)^2 + c*(a*den)^2 = 0? Check:
    #   a * U^2 + b * a^2 * V^2 + c * a^2 * den^2 = a * (U^2 + a*b*V^2 + a*c*den^2) = 0!!
    X, Y, Z = U, K.mul(a, V), K.mul(a, (den, 0))
    # Divide by common rational gcd to keep small
    g = math.gcd(abs(X[0]), math.gcd(abs(X[1]), math.gcd(abs(Y[0]), math.gcd(abs(Y[1]), math.gcd(abs(Z[0]), abs(Z[1]))))))
    if g > 1:
        X = (X[0]//g, X[1]//g); Y = (Y[0]//g, Y[1]//g); Z = (Z[0]//g, Z[1]//g)
    # Verify EXACTLY!
    chk = K.add(K.mul(a, K.mul(X, X)), K.add(K.mul(b, K.mul(Y, Y)), K.mul(c, K.mul(Z, Z))))
    assert chk == (0, 0), f"Conic check failed: {chk}"
    return (X, Y, Z)


# High-precision local square root in O_K completed at pi (for K = Q(sqrt(101)))!
# For p = 2 (inert, qn = 4): exact unit square roots mod 2^3 = 8, lifted via Newton mod 2^prec!
SQ2_MAP = {}
for r0 in range(8):
    for r1 in range(8):
        if r0 % 2 == 0 and r1 % 2 == 0: continue
        sq = K.mul((r0, r1), (r0, r1))
        SQ2_MAP[(sq[0] % 8, sq[1] % 8)] = (r0, r1)


def loc_sqrt_K101(val, pi, qn: int, prec: int = 16):
    if val == (0, 0): return (0, 0)
    vv = K.val(val, pi)
    if vv & 1: return None
    up = K.div_exact(val, K.pow(pi, vv))
    if qn == 4:  # pi = (2, 0), inert 2!
        ru = (up[0] % 8, up[1] % 8)
        if ru not in SQ2_MAP: return None
        cur = SQ2_MAP[ru]
        # Newton lift mod 2^k: if cur^2 == up mod 2^k (k >= 3), then (cur^2 - up)/2^k = r mod 2,
        # and (cur + 2^{k-1}*d)^2 = cur^2 + 2^k*cur*d + 2^{2k-2}*d^2 == cur^2 + 2^k*cur*d mod 2^{k+1}!
        # Wait: in F_4 = O_K/2O_K, every nonzero element cur has an inverse!
        c_inv = None
        for a in range(2):
            for b in range(2):
                pr = K.mul(cur, (a, b))
                if pr[0] % 2 == 1 and pr[1] % 2 == 0:
                    c_inv = (a, b); break
        for k in range(3, prec):
            diff = K.sub(K.mul(cur, cur), up)
            if diff == (0, 0): break
            if K.val(diff, (2, 0)) >= prec: break
            if K.val(diff, (2, 0)) > k: continue
            r0 = (diff[0] >> k) & 1; r1 = (diff[1] >> k) & 1
            d = K.mul((r0, r1), c_inv)
            d = (d[0] & 1, d[1] & 1)
            sh = 1 << (k - 1)
            cur = ((cur[0] + d[0]*sh) % (1 << prec), (cur[1] + d[1]*sh) % (1 << prec))
        assert K.val(K.sub(K.mul(cur, cur), up), (2, 0)) >= prec
        return K.mul(cur, (1 << (vv // 2), 0))
    else:
        p_rat = next(iter(sp.factorint(qn).keys()))
        is_inert = (qn == p_rat * p_rat)
        # Ramified 101: pi = (-1, 2) = sqrt(101), qn = 101, theta = (1 + sqrt(101))/2 == (1+0)/2 mod pi!
        # Split p != 2, 101: pi = (a, b) with N(pi) = ±p, theta == -a/b mod pi!
        if not is_inert:
            if p_rat == 101:
                t_m = (1 * pow(2, -1, 101)) % 101  # theta == 51 mod sqrt(101)
            else:
                t_m = (-pi[0] * pow(pi[1], -1, p_rat)) % p_rat
            vm = (up[0] + up[1] * t_m) % p_rat
            r0 = sp.sqrt_mod(vm, p_rat)
            if r0 is None: return None
            cur = (int(r0), 0)
            p_lift = 8
            pows = [K.pow(pi, k) for k in range(p_lift + 2)]
            for step in range(1, p_lift):
                diff = K.sub(K.mul(cur, cur), up)
                if diff == (0, 0) or K.val(diff, pi) >= p_lift: break
                if K.val(diff, pi) > step: continue
                rem = K.div_exact(diff, pows[step])
                rm = (rem[0] + rem[1] * t_m) % p_rat
                cm = (2 * (cur[0] + cur[1] * t_m)) % p_rat
                delta = ((-rm * pow(cm, -1, p_rat)) % p_rat, 0)
                cur = K.add(cur, K.mul(delta, pows[step]))
            return K.mul(cur, K.pow(pi, vv // 2))
        else:
            # Inert odd prime p: F_{p^2} = F_p[theta] / (theta^2 - theta - 25)
            # Write up == u0 + u1*theta mod p; sqrt in F_{p^2} via Tonelli / norm!
            # Better: change basis to sqrt(101) = -1 + 2*theta: up = A + B*sqrt(101) where
            #   u0 + u1*theta = (u0 + u1/2) + (u1/2)*sqrt(101)!
            inv2 = (p_rat + 1) // 2
            A = (up[0] + up[1] * inv2) % p_rat
            B = (up[1] * inv2) % p_rat
            # Norm N = A^2 - 101*B^2 mod p
            N = (A*A - 101*B*B) % p_rat
            rn = sp.sqrt_mod(N, p_rat)
            if rn is None: return None
            cur = None
            for s_rn in (rn, (-rn) % p_rat):
                x2 = ((A + s_rn) * inv2) % p_rat
                rx = sp.sqrt_mod(x2, p_rat)
                if rx is not None:
                    # 2*rx*ry = B (if rx != 0), else 101*ry^2 = (s_rn - A)/2 = -A
                    if rx != 0:
                        ry = (B * pow(2 * rx, -1, p_rat)) % p_rat
                    else:
                        ry = sp.sqrt_mod(((s_rn - A) * inv2 * pow(101, -1, p_rat)) % p_rat, p_rat)
                    if ry is not None and (rx*rx + 101*ry*ry - A) % p_rat == 0 and (2*rx*ry - B) % p_rat == 0:
                        # Convert rx + ry*sqrt(101) = (rx - ry) + 2*ry*theta
                        cur = ((rx - ry) % p_rat, (2 * ry) % p_rat)
                        break
            if cur is None: return None
            p_lift = 6
            pows = [K.pow(pi, k) for k in range(p_lift + 2)]
            for step in range(1, p_lift):
                diff = K.sub(K.mul(cur, cur), up)
                if diff == (0, 0) or K.val(diff, pi) >= p_lift: break
                if K.val(diff, pi) > step: continue
                rem = K.div_exact(diff, pows[step])
                # Invert 2*cur in F_p[theta]: N(a + b*theta) = a^2 + a*b - 25*b^2; conj = (a+b, -b)!
                a2 = (2*cur[0]) % p_rat; b2 = (2*cur[1]) % p_rat
                n2 = (a2*a2 + a2*b2 - 25*b2*b2) % p_rat
                invn = pow(n2, -1, p_rat)
                inv2c = (((a2 + b2) * invn) % p_rat, ((-b2) * invn) % p_rat)
                dm = K.mul(K.neg(rem), inv2c)
                delta = (dm[0] % p_rat, dm[1] % p_rat)
                cur = K.add(cur, K.mul(delta, pows[step]))
            return K.mul(cur, K.pow(pi, vv // 2))


def find_local_pts_K101(d1, d2, d3, R1, R2, pi, qn: int, want: int = 8):
    is_2 = (qn == 4)
    p_rat = next(iter(sp.factorint(qn).keys()))
    is_inert = (qn == p_rat * p_rat)
    prec = 18 if is_2 else 8
    pows = [K.pow(pi, k) for k in range(10)]
    pts = []
    rng = random.Random(2026)
    d23 = K.mul(d2, d3)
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
                w2 = loc_sqrt_K101(K.mul(d2, K.add(x_num, K.mul(R1, z02))), pi, qn, prec)
                if w2 is None: continue
                w3 = loc_sqrt_K101(K.mul(d3, K.add(x_num, K.mul(R2, z02))), pi, qn, prec)
                if w3 is None: continue
                pt = (K.mul(d23, z0), K.mul(d23, z1), K.mul(d3, w2), K.mul(d2, w3))
                q1_r = K.add(K.sub(K.mul(d1, K.mul(pt[1], pt[1])), K.mul(d2, K.mul(pt[2], pt[2]))), K.mul(R1, K.mul(pt[0], pt[0])))
                q2_r = K.add(K.sub(K.mul(d1, K.mul(pt[1], pt[1])), K.mul(d3, K.mul(pt[3], pt[3]))), K.mul(R2, K.mul(pt[0], pt[0])))
                min_v = 14 if is_2 else 5
                if K.val(q1_r, pi) >= min_v and K.val(q2_r, pi) >= min_v:
                    pts.append(pt)
                    if len(pts) >= want:
                        return pts
    return pts


def emb101(z, sgn):
    th = (1.0 + sgn * math.sqrt(101.0)) / 2.0
    return z[0] + z[1] * th


def find_real_pts_K101(d1, d2, d3, R1, R2, sgn, want=8):
    a1, a2, a3 = emb101(d1, sgn), emb101(d2, sgn), emb101(d3, sgn)
    r1, r2 = emb101(R1, sgn), emb101(R2, sgn)
    rng = random.Random(101 + sgn)
    pts = []
    for _ in range(5000):
        z0 = rng.uniform(-3.0, 3.0); z1 = rng.uniform(-3.0, 3.0)
        x = a1 * z1 * z1
        v2 = (x + r1 * z0 * z0) / a2
        v3 = (x + r2 * z0 * z0) / a3
        if v2 > 1e-9 and v3 > 1e-9:
            pts.append((z0, z1, math.sqrt(v2) * rng.choice([-1, 1]), math.sqrt(v3) * rng.choice([-1, 1])))
            if len(pts) >= want: break
    return pts


def hilb_real(x, y):
    return -1 if (x < 0 and y < 0) else 1


def ct_K101(dA, dB, R1, R2, bad_p_base, want_pts=6):
    d1, d2, d3 = dA
    b1, b2, b3 = dB
    sol1 = solve_conic_K101_gp(d2, K.neg(d3), K.neg(K.sub(R1, R2)))
    sol2 = solve_conic_K101_gp(d3, K.neg(d1), K.neg(R2))
    sol3 = solve_conic_K101_gp(d1, K.neg(d2), R1)
    if sol1 is None or sol2 is None or sol3 is None:
        return None
    u2, u3, u0 = sol1; v3, v1, v0 = sol2; w1, w2, w0 = sol3

    ps = set(bad_p_base)
    for el in (d1, d2, d3, b1, b2, b3):
        n = abs(K.norm(el))
        if n > 1: ps |= set(sp.factorint(n).keys())

    prod_all = 1
    minus_places = []

    # 1. Both REAL places sigma_+ and sigma_-!
    for sgn in (+1, -1):
        rpts = find_real_pts_K101(d1, d2, d3, R1, R2, sgn, want=want_pts)
        vals = []
        a1, a2, a3 = emb101(d1, sgn), emb101(d2, sgn), emb101(d3, sgn)
        r1, r2 = emb101(R1, sgn), emb101(R2, sgn)
        eb1, eb2, eb3 = emb101(b1, sgn), emb101(b2, sgn), emb101(b3, sgn)
        eu2, eu3, eu0 = emb101(u2, sgn), emb101(u3, sgn), emb101(u0, sgn)
        ev3, ev1, ev0 = emb101(v3, sgn), emb101(v1, sgn), emb101(v0, sgn)
        ew1, ew2, ew0 = emb101(w1, sgn), emb101(w2, sgn), emb101(w0, sgn)
        for z0, z1, z2, z3 in rpts:
            L1 = a2*eu2*z2 - a3*eu3*z3 - (r1 - r2)*eu0*z0
            L2 = a3*ev3*z3 - a1*ev1*z1 - r2*ev0*z0
            L3 = a1*ew1*z1 - a2*ew2*z2 + r1*ew0*z0
            if abs(L1) < 1e-9 or abs(L2) < 1e-9 or abs(L3) < 1e-9: continue
            vals.append(hilb_real(L1, eb1) * hilb_real(L2, eb2) * hilb_real(L3, eb3))
        if len(vals) < 2 or len(set(vals)) != 1:
            return {"ok": False, "bad_pi": f"real_{sgn:+d}", "vals": vals}
        if vals[0] == -1: minus_places.append(f"real_{sgn:+d}")
        prod_all *= vals[0]

    # 2. All finite primes pi above ps!
    for p in sorted(ps):
        for pi, qn in K.primes_above(p):
            z_pts = find_local_pts_K101(d1, d2, d3, R1, R2, pi, qn, want=want_pts)
            vals = []
            for z0, z1, z2, z3 in z_pts:
                L1 = K.sub(K.sub(K.mul(d2, K.mul(u2, z2)), K.mul(d3, K.mul(u3, z3))), K.mul(K.sub(R1, R2), K.mul(u0, z0)))
                L2 = K.sub(K.sub(K.mul(d3, K.mul(v3, z3)), K.mul(d1, K.mul(v1, z1))), K.mul(R2, K.mul(v0, z0)))
                L3 = K.add(K.sub(K.mul(d1, K.mul(w1, z1)), K.mul(d2, K.mul(w2, z2))), K.mul(R1, K.mul(w0, z0)))
                if L1 == (0, 0) or L2 == (0, 0) or L3 == (0, 0): continue
                if qn == 4 and max(K.val(L1, (2, 0)), K.val(L2, (2, 0)), K.val(L3, (2, 0))) >= 12: continue
                h = (K.hilbert_symbol(L1, b1, pi, qn) *
                     K.hilbert_symbol(L2, b2, pi, qn) *
                     K.hilbert_symbol(L3, b3, pi, qn))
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
    T_set = {
        ((1, 0), (1, 0), (1, 0)),
        (K.sqfree(K.mul(R1, R2)), K.sqfree(R1), K.sqfree(R2)),
        (K.sqfree(K.neg(R1)), K.sqfree(K.mul(R1, K.sub(R2, R1))), K.sqfree(K.sub(R2, R1))),
        (K.sqfree(K.neg(R2)), K.sqfree(K.sub(R1, R2)), K.sqfree(K.mul(R2, K.sub(R1, R2)))),
    }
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
    print(f"\n=== [{name}] FullSel2={rk}, |non_triv|={len(reps)} (R1={R1}, R2={R2}) ===", flush=True)
    tested = 0
    for i in range(len(reps)):
        for j in range(i + 1, len(reps)):
            dA, dB = reps[i], reps[j]
            res = ct_K101(dA, dB, R1, R2, bad_p)
            if res is None or not res["ok"]:
                if res: print(f"    [fail at {res['bad_pi']} vals={res['vals'][:6]} for ({i},{j})]", flush=True)
                continue
            tested += 1
            if res["pairing"] == -1:
                sym = ct_K101(dB, dA, R1, R2, bad_p)
                altA = ct_K101(dA, dA, R1, R2, bad_p)
                altB = ct_K101(dB, dB, R1, R2, bad_p)
                t_any = next(t for t in T_set if t != ((1,0),(1,0),(1,0)))
                torA = ct_K101(mul_tr(dA, t_any), dB, R1, R2, bad_p)
                torB = ct_K101(dA, mul_tr(dB, t_any), R1, R2, bad_p)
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
    # Targets on Fiber (10, 1) [S = 101]:
    # 1. F_f2 (1-param cover! ONLY 1 conjugate pair for ENTIRE fiber (10,1)!): R1=(-605,110), R2=(5,0), Sel2=3, rn=-1!
    # 2. F_f1 (1-param cover! ONLY 1 conjugate pair for ENTIRE fiber (10,1)!): R1=(495,110), R2=(500,110), Sel2=3, rn=-1!
    # 3. F_d1 (1-param cover!): R1=(-4510,-990), R2=(-55,0), Sel2=3, rn=-1!
    # 4. G2(46,9) (2-param cover; sibling G2(55,-9) ALREADY has Sel2=1!): R1=(-10010,-2200), R2=(-55,0), Sel2=3, rn=-1!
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
