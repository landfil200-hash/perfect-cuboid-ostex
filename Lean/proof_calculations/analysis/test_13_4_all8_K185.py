#!/usr/bin/env python3
"""
Test ALL 8 norm-(-4*4810) admissible mu values on (13, 4) X_{E2, E5} over K = Q(sqrt(185)) [h = 2]
using the EXACT Q_1 curve where sweep_13_4_K185 ALREADY hit ub = 1!!
"""
import math, sys
import sympy as sp
sys.path.insert(0, "analysis")
from test_13_4_h2_descent import QuadH2PID2
from sweep_all_10_sextics_ufd_quad import get_all_10_sextics

K = QuadH2PID2(185)
sextics = dict((n, (C, f)) for n, C, f in get_all_10_sextics(13, 4))
_, facs_25 = sextics["X_{E2,E5}"]  # [(-1, 185), (2, -185), (289, -19240)]
ak, bk, dk = -1, 185, 4810
rk_num = (-1, 2)  # sqrt(185)

# All 8 elements mu_26 of norm +26:
p13s = K.prime_ideals_above(13)
mus_26 = []
for p13 in p13s:
    g = p13["gen"]
    if K.norm(g) == -26:
        g = K.mul(g, K.eps)
    for el in (g, K.conj(g), K.neg(g), K.neg(K.conj(g))):
        if el not in mus_26:
            mus_26.append(el)

# Remember: -p - q*sqrt(185) = -185*P - q*sqrt(185) = -sqrt(185) * (q + P*sqrt(185)) = -sqrt(185) * 2 * mu_26 * w^2!!
# Check at P=1, q=17: -sqrt(185) * 2 * (8, 1) = (-(-1, 2)) * (16, 2) = (1, -2)*(16, 2) = (16 - 4*46, 2 - 32 - 4) = (-168, -34)!!
# EXACT MATCH WITH sweep_13_4_K185!!
print("=== ALL 8 ADMISSIBLE mu_raw = -sqrt(185) * 2 * mu_26 ON (13, 4) X_{E2, E5} / Q(sqrt(185)) ===", flush=True)
neg_sq185 = (1, -2)
for mu26 in mus_26:
    mu = K.mul(neg_sq185, K.mul((2, 0), mu26))
    # Reduce mu by unit square eps^{2k} to keep small coefficients!
    best = None
    eps = K.eps
    eps_inv = K.neg(K.conj(eps))
    for k in range(-2, 3):
        uk = K.pow(eps, 2*k) if k >= 0 else K.pow(eps_inv, -2*k)
        mk = K.mul(mu, uk)
        sc = sum(abs(z) for z in K.real_embs(mk))
        if best is None or sc < best[0]:
            best = (sc, mk)
    mu_bal = best[1]
    assert K.norm(mu_bal) == -4 * 4810
    pubs = []
    for j in (1, 2):
        aj, bj = facs_25[j]; dj = 185
        md = K.mul(mu_bal, (dj, 0))
        A_K = K.mul((2*aj, 0), K.mul(rk_num, md))
        B_K = K.mul((aj*ak*(ak*bj - aj*bk), 0), K.mul(md, md))
        g = math.gcd(abs(A_K[0]), math.gcd(abs(A_K[1]), math.gcd(abs(B_K[0]), abs(B_K[1]))))
        for pf in sorted(sp.factorint(g).keys()):
            while A_K[0]%(pf*pf)==0 and A_K[1]%(pf*pf)==0 and B_K[0]%(pf**4)==0 and B_K[1]%(pf**4)==0:
                A_K = (A_K[0]//(pf*pf), A_K[1]//(pf*pf)); B_K = (B_K[0]//(pf**4), B_K[1]//(pf**4))
        ub, s1, s2 = K.two_isogeny_rank_ub_h2(A_K, B_K)
        pubs.append((j, ub, s1, s2))
    tag = " *** JACKPOT <= 1!! ***" if min(x[1] for x in pubs) <= 1 else ""
    print(f"  mu26={str(mu26):12s} -> mu={str(mu_bal):14s} | {pubs}{tag}", flush=True)
