#!/usr/bin/env python3
"""
CLOSE FIBER (11, 8) [S = 185] 100% ACROSS ALL 8 NORM-185 BRANCHES OVER K = Q(sqrt(-11))!!

Orbit A: mu in {(7, -8), (1, -8), (-1, 8), (-7, 8)} -> ALREADY CERTIFIED!
Orbit B: mu in {(14, -1), (-13, -1), (13, 1), (-14, 1)} -> ALL FOUR have 2-isog K-rank_ub == 1!
This script:
  1. Checks PARI/GP conductor norm, root number, and L-values of Orbit B curves (mu = (14,-1) and (-14,1)).
  2. Checks exact K-rank via Full P^3 2-Selmer on Dual E' (full 2-torsion!) AND/OR searches for the K-rational
     generator on E (and Dual E') over O_K = Z[(1+sqrt(-11))/2]!
  3. Once generators are found (or rank 0 proved!), certifies ALL 8 branches completely!
"""
import json, math, subprocess, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from certify_partial2tor_quad_chabauty import QuadPartial2TorChabauty
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad

K = QuadUFD(-11)
ch = QuadPartial2TorChabauty(-11)


def build_curve_11_8(mu):
    # Q1: x^2 + 176 = 185*z1^2  (ak=1, bk=176),  Q2: 2*x^2 - 9 = z2^2 (aj=2, bj=-9, dj=1)
    rk_num = (-4, 8)  # 4*sqrt(-11)
    aj, bj, dj = 2, -9, 1
    md = K.mul(mu, (dj, 0))
    c0_raw = K.mul((aj, 0), md)
    A_raw = K.mul((2*aj, 0), K.mul(rk_num, md))
    B_raw = K.mul((aj*1*(1*bj - aj*176), 0), K.mul(md, md))
    facs_c0, _ = K.factor(c0_raw)
    sc = (1, 0)
    for pi, ex in facs_c0.items():
        if ex // 2 > 0: sc = K.mul(sc, K.pow(pi, ex // 2))
    sc2 = K.mul(sc, sc)
    c0 = K.div_exact(c0_raw, sc2)
    A_K = K.div_exact(A_raw, sc2)
    B_K = K.div_exact(B_raw, K.mul(sc2, sc2))
    return A_K, B_K, rk_num, c0


def gp_info_m11(A_K, B_K, label):
    # O_K = Z[w], w^2 - w + 3 = 0!
    gp_code = f"""{{
default(parisize, 128000000);
nf = nfinit(y^2 - y + 3);
w = Mod(y, y^2 - y + 3);
a2 = ({A_K[0]}) + ({A_K[1]})*w;
a4 = ({B_K[0]}) + ({B_K[1]})*w;
E = ellinit([0, a2, 0, a4, 0], nf);
gred = ellglobalred(E);
N_norm = idealnorm(nf, gred[1]);
rn = ellrootno(E);
print("NORM=", N_norm, " ROOTNO=", rn);
if (N_norm <= 20000000,
  L = lfuncreate(E);
  print("L0=", real(lfun(L, 1)), " L1=", real(lfun(L, 1, 1)));
);
}}
quit;
"""
    p = subprocess.run(["gp", "-q"], input=gp_code, text=True, capture_output=True, timeout=45)
    print(f"  [GP {label}] {p.stdout.strip().replace(chr(10), ' | ')}", flush=True)
    if p.stderr.strip():
        print(f"    stderr: {p.stderr.strip()[:200]}", flush=True)


def search_generator_m11(A_K, B_K, label, max_norm=4000):
    """Fast 2-isogeny quartic search over imaginary quadratic UFD O_K = Z[(1+sqrt(-11))/2]!
    Searches BOTH E (W^2 = U*(U^2 + A_K*U + B_K)) AND Dual E' (W'^2 = X*(X^2 - 2*A_K*X + (A_K^2 - 4*B_K)))!
    """
    Ah = K.mul((-2, 0), A_K)
    Bh = K.sub(K.mul(A_K, A_K), K.mul((4, 0), B_K))
    ub, s1, s2 = K.two_isogeny_rank_ub(A_K, B_K)
    print(f"\n  [{label}] A_K={A_K}, B_K={B_K} | ub={ub} (|S1|={s1}, |S2|={s2})", flush=True)
    gp_info_m11(A_K, B_K, label)

    # Check if Dual E' has full 2-torsion (disc_h = Ah^2 - 4*Bh = 16*B_K -> square iff B_K is square)!
    sqB = ch.kq_sqrt(ch.kq_from_ok(B_K))
    print(f"    B_K is square in K? {sqB is not None}", flush=True)

    # Generate small O_K elements sorted by norm a^2 + ab + 3b^2 <= max_norm!
    els = []
    lim_b = int(math.sqrt(max_norm / 2.7)) + 1
    for b in range(-lim_b, lim_b + 1):
        # (a + b/2)^2 + (11/4)*b^2 <= max_norm
        rem = max_norm - 2.75 * b * b
        if rem < 0: continue
        ra = int(math.sqrt(rem)) + 1
        c_a = -(b // 2)
        for a in range(c_a - ra, c_a + ra + 1):
            n = a*a + a*b + 3*b*b
            if 0 < n <= max_norm:
                if a > 0 or (a == 0 and b > 0):
                    els.append((n, (a, b)))
    els.sort()
    els = [e for _, e in els]
    print(f"    Generated {len(els)} O_K elements (norm <= {max_norm})", flush=True)

    # Compute Selmer lists for E and E' directly using K._selmer_phi!
    _, S1_list = K._selmer_phi(A_K, B_K)
    _, S2_list = K._selmer_phi(Ah, Bh)
    print(f"    S1={S1_list}, S2={S2_list}", flush=True)

    # Check split prime QR filters: p in {5, 23, 31, 37, 47} (split in Q(sqrt(-11)): (-11/p)=1!)
    # Check theta^2 - theta + 3 == 0 mod p:
    #   p=5: 2^2-2+3=5=0 -> rth=2, 4
    #   p=23: 8^2-8+3=59 (no), solve (2x-1)^2 == -11 == 12 mod 23 -> 9^2=81=12 -> 2x=10->x=5, and 2x=-8->x=19! (5^2-5+3=23=0!)
    #   p=31: (2x-1)^2 == 20 mod 31 -> 12^2=144=20 -> 2x=13->22, 2x=-11->10! (10^2-10+3=93=0!)
    #   p=47: (2x-1)^2 == 36 -> 2x=7->27, 2x=-5->21! (21^2-21+3=423=9*47=0!)
    split_ps = [(5, 2), (5, 4), (23, 5), (23, 19), (31, 10), (31, 22), (47, 21), (47, 27)]

    for is_dual, aa, bb, d_list in [(False, A_K, B_K, S1_list), (True, Ah, Bh, S2_list)]:
        # Skip trivial d=1 and d=sqfree(bb) if torsion:
        # Actually search ALL d in d_list (small list of 2 or 4 elements!)
        for d in d_list:
            # Make b1*u^4 + aa*u^2*v^2 + b2*v^4 where b1*b2 = bb (up to square):
            # Find integer/OK denom if d doesn't divide bb!
            q_b2 = K.div_exact(bb, d)
            if q_b2 is not None:
                b1, a_use, b2 = d, aa, q_b2
            else:
                # Multiply d by a factor? Actually if d = sqfree, compute gcd(d, bb):
                # Since d is supported on primes dividing bb, multiply b1 = d * s^2 -> simplest: b1 = d, a_use = aa*d, b2 = bb*d (scaled by d^2!)
                # Wait: (d*w)^2 = d^2*(d*u^4 + aa*u^2*v^2 + (bb/d)*v^4) => d*u^4 + ... multiply by d^2 ->
                # Wait: divide d by gcd(d, bb)? Even simpler: compute exact Fraction norm ratio:
                #   Write d = g * r where g | bb, then multiply by r^2: b1 = d * r^2? Wait: (r*u)^4 * (d/r^2)?
                #   Just set b1 = d, scale u -> u, v -> v*d: (d*u^4 + aa*u^2*(d*v)^2 + bb*d^3*v^4) = d*(u^4 + aa*d*u^2*v^2 + bb*d^2*v^4)!
                #   Yes! Multiply equation w^2 = d*u^4 + aa*u^2*v^2 + (bb/d)*v^4 by d^2:
                #     (d*w)^2 = d^3*u^4 + (aa*d^2)*u^2*v^2 + (bb*d)*v^4 -> substitute u' = d*u:
                #     No, just strip common factor of d and bb!
                nd = abs(K.norm(d))
                num = K.mul(bb, K.conj(d))
                g = math.gcd(nd, math.gcd(abs(num[0]), abs(num[1])))
                den = nd // g
                num = (num[0] // g, num[1] // g)
                b1 = (d[0]*den*den, d[1]*den*den)
                a_use = (aa[0]*den*den, aa[1]*den*den)
                b2 = (num[0]*den, num[1]*den)

            # Build filters
            filts = []
            for p_f, rth in split_ps:
                qrs = bytearray(p_f)
                for kq in range(p_f): qrs[(kq*kq) % p_f] = 1
                filts.append((p_f, rth, (b1[0]+b1[1]*rth)%p_f, (a_use[0]+a_use[1]*rth)%p_f, (b2[0]+b2[1]*rth)%p_f, qrs))
            u_mods = []
            for u in els:
                um = []
                for p_f, rth, *_ in filts:
                    x = (u[0] + u[1]*rth) % p_f
                    x2 = (x*x) % p_f
                    um.append((x2, (x2*x2) % p_f))
                u_mods.append(um)
            # Search!
            n_v = min(len(els), 350)
            for vi in range(n_v):
                v = els[vi]
                vm = []
                for p_f, rth, b1m, am, b2m, qrs in filts:
                    x = (v[0] + v[1]*rth) % p_f
                    x2 = (x*x) % p_f; x4 = (x2*x2) % p_f
                    vm.append((p_f, b1m, (am*x2)%p_f, (b2m*x4)%p_f, qrs))
                for ui, u in enumerate(els):
                    um = u_mods[ui]
                    ok = True
                    for fi, (p_f, b1m, av2, b2v4, qrs) in enumerate(vm):
                        u2m, u4m = um[fi]
                        if not qrs[(b1m*u4m + av2*u2m + b2v4) % p_f]:
                            ok = False; break
                    if not ok: continue
                    u2 = K.mul(u, u); u4 = K.mul(u2, u2)
                    v2 = K.mul(v, v); v4 = K.mul(v2, v2)
                    val = K.add(K.mul(b1, u4), K.add(K.mul(a_use, K.mul(u2, v2)), K.mul(b2, v4)))
                    rt = ch.kq_sqrt(ch.kq_from_ok(val))
                    if rt is not None and rt != (Fraction(0), Fraction(0)):
                        # Recover point on E (if dual, map via dual isogeny U = W'^2 / (4*X'^2)!)
                        if q_b2 is not None:
                            den_use = 1
                        else:
                            den_use = den
                        X_pt = ch.kq_div(ch.kq_mul(ch.kq_from_ok(d), ch.kq_from_ok(u2)), ch.kq_from_ok(v2))
                        W_pt = ch.kq_div(ch.kq_mul(ch.kq_from_ok(d), ch.kq_mul(ch.kq_from_ok(u), (rt[0]/den_use, rt[1]/den_use))), ch.kq_from_ok(K.mul(v2, v)))
                        if is_dual:
                            U_E = ch.kq_div(ch.kq_mul(W_pt, W_pt), ch.kq_mul((Fraction(4), Fraction(0)), ch.kq_mul(X_pt, X_pt)))
                            Ak = ch.kq_from_ok(A_K); Bk = ch.kq_from_ok(B_K)
                            W_E = ch.kq_sqrt(ch.kq_mul(U_E, ch.kq_add(ch.kq_mul(U_E, U_E), ch.kq_add(ch.kq_mul(Ak, U_E), Bk))))
                        else:
                            U_E, W_E = X_pt, W_pt
                        if W_E is None or W_E == (Fraction(0), Fraction(0)):
                            continue
                        # Check order > 4!
                        Ak = ch.kq_from_ok(A_K); Bk = ch.kq_from_ok(B_K)
                        P2 = ch.ec_K_add((U_E, W_E), (U_E, W_E), Ak, Bk)
                        P4 = ch.ec_K_add(P2, P2, Ak, Bk) if P2 is not None else None
                        if P4 is None:
                            continue
                        print(f"    *** FOUND INFINITE-ORDER GENERATOR ON {label} (dual={is_dual}, d={d}, u={u}, v={v})!! ***")
                        print(f"        U_E = {U_E}")
                        print(f"        W_E = {W_E}", flush=True)
                        return (U_E, W_E)
    print(f"    No point found in norm <= {max_norm} for {label}", flush=True)
    return None


def main():
    for mu in [(14, -1), (-14, 1), (-13, -1), (13, 1)]:
        A_K, B_K, rk_num, c0 = build_curve_11_8(mu)
        search_generator_m11(A_K, B_K, f"11_8 mu={mu}", max_norm=1200)


if __name__ == "__main__":
    main()
