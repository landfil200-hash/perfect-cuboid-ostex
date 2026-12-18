#!/usr/bin/env python3
"""
Exact 2-isogeny descent over the Eisenstein field K = Q(sqrt(-3)) (UFD Z[w], w=(1+sqrt(-3))/2)
for fiber (6, 1) [d = 37], where s = w - 24/w satisfies:
  Z1^2 = s^2 + 96
  Z2^2 = 37*(s^2 + 48) = 37*(s - 4*sqrt(-3))*(s + 4*sqrt(-3))
  Z3^2 = 37*s^2 + 1200
AND check exact 2-Selmer of E5(6,1)/Q to pin down ALL possible twists gamma of (s - 4*sqrt(-3))!
"""
import math
import sympy as sp
import sys
sys.path.insert(0, "analysis")
from genus5_decomposition import two_isogeny_descent

# Represent Eisenstein integers as (a, b) = a + b*w where w = (1 + sqrt(-3))/2, w^2 = w - 1!
# Note: sqrt(-3) = 2*w - 1 = (-1, 2).
# Norm N(a + b*w) = a^2 + a*b + b^2.
# Conjugate conj(a + b*w) = (a + b) - b*w = (a + b, -b).

def eadd(x, y): return (x[0] + y[0], x[1] + y[1])
def esub(x, y): return (x[0] - y[0], x[1] - y[1])
def eneg(x): return (-x[0], -x[1])
def emul(x, y):
    # (a + bw)(c + dw) = ac + (ad+bc)w + bd(w-1) = (ac - bd) + (ad + bc + bd)w
    return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] + x[1]*y[1])
def econj(x): return (x[0] + x[1], -x[1])
def enorm(x): return x[0]*x[0] + x[0]*x[1] + x[1]*x[1]
def edivmod(x, y):
    ny = enorm(y)
    num = emul(x, econj(y))
    if num[0] % ny == 0 and num[1] % ny == 0:
        return (num[0] // ny, num[1] // ny)
    return None

def eval_pi(x, pi):
    if x == (0, 0): return 1000, (0, 0)
    v = 0
    cur = x
    while True:
        q = edivmod(cur, pi)
        if q is None: return v, cur
        cur = q; v += 1

def eisenstein_prime_factors(N):
    """Return unique Eisenstein prime factors (up to units) dividing positive integer N."""
    if N == 0: return []
    facs = sp.factorint(abs(N))
    primes = []
    for p in sorted(facs.keys()):
        if p == 3:
            # 3 = -w^2 * (2*w - 1)^2, so prime above 3 is pi = (-1, 2) = sqrt(-3) with norm 3!
            primes.append((-1, 2))
        elif p % 3 == 2:
            # Inert prime p (norm p^2)
            primes.append((p, 0))
        else:
            # Split prime p ≡ 1 mod 3: find a^2 + ab + b^2 = p
            found = None
            lim = int(math.isqrt(2 * p)) + 2
            for b in range(1, lim):
                # a^2 + b*a + (b^2 - p) = 0 -> disc = 4p - 3b^2
                disc = 4 * p - 3 * b * b
                if disc < 0: break
                sd = math.isqrt(disc)
                if sd * sd == disc and (sd - b) % 2 == 0:
                    a = (sd - b) // 2
                    if a > 0 and enorm((a, b)) == p:
                        found = (a, b)
                        break
            assert found is not None, f"Failed to split p={p} in Z[w]"
            primes.append(found)
            primes.append(econj(found))
    return primes

def is_eisenstein_local_square(x, pi):
    if x == (0, 0): return True
    v, u = eval_pi(x, pi)
    if v % 2 != 0: return False
    np_ = enorm(pi)
    if np_ == 4:
        # Inert prime 2 (norm 4, unramified over Q_2, residue field F_4)!
        # In unramified extension Q_2(w) of Q_2, a unit u is a square IFF u is a square mod 8!
        # Even simpler: check if there exists z in Z[w]/8Z[w] with z^2 ≡ u mod 8!
        # Actually over Z_2[w], Hensel radius for z^2 - u is 2*v_2(2) + 1 = 3 => mod 8 is 100% EXACT!
        u8 = (u[0] % 8, u[1] % 8)
        for a in range(8):
            for b in range(8):
                sq = emul((a, b), (a, b))
                if (sq[0] % 8, sq[1] % 8) == u8:
                    return True
        return False
    elif pi[1] == 0:
        # Odd inert prime p ≡ 2 mod 3: unit u in F_{p^2}* is square iff u^((p^2-1)/2) == 1 mod p!
        p = pi[0]
        def epow_mod(base, exp):
            res, b = (1, 0), (base[0] % p, base[1] % p)
            while exp > 0:
                if exp & 1:
                    t = emul(res, b); res = (t[0] % p, t[1] % p)
                t = emul(b, b); b = (t[0] % p, t[1] % p)
                exp >>= 1
            return res
        return epow_mod(u, (p * p - 1) // 2) == (1, 0)
    elif np_ == 3:
        # Ramified odd prime pi = sqrt(-3) above 3 (residue field F_3):
        # Unit u = a + b*w mod sqrt(-3): since 2*w ≡ 1 mod pi => w ≡ 2 mod pi,
        # so u ≡ a + 2*b (mod 3); square in F_3* iff u ≡ 1 (mod 3)!
        return (u[0] + 2 * u[1]) % 3 == 1
    else:
        # Split odd prime p ≡ 1 mod 3, pi = (pa, pb), w ≡ -pa * pb^-1 mod p
        p = np_
        pa, pb = pi
        w_mod = (-pa * pow(pb, -1, p)) % p
        u_mod = (u[0] + u[1] * w_mod) % p
        assert u_mod != 0
        return pow(u_mod, (p - 1) // 2, p) == 1

def has_eisenstein_quartic_sol(b1, a, b2, pi):
    if is_eisenstein_local_square(b1, pi) or is_eisenstein_local_square(b2, pi):
        return True
    np_ = enorm(pi)
    if np_ == 4:
        residues = [(r, s) for r in range(2) for s in range(2)]
        margin = 3
    elif pi[1] == 0:
        p = pi[0]
        residues = [(r, s) for r in range(p) for s in range(p)]
        margin = 1
    else:
        residues = [(r, 0) for r in range(np_)]
        margin = 1

    disc = esub(emul(a, a), emul((4, 0), emul(b1, b2)))
    vd_disc = 0 if disc == (0, 0) else eval_pi(disc, pi)[0]
    vb1, vb2 = eval_pi(b1, pi)[0], eval_pi(b2, pi)[0]
    max_depth = max(10, vd_disc + vb1 + vb2 + margin + 5)

    def epow(z, k):
        res, b = (1, 0), z
        while k > 0:
            if k & 1: res = emul(res, b)
            b = emul(b, b); k >>= 1
        return res

    def branch(c0, c1, c2):
        stack = [(r, 1) for r in residues]
        while stack:
            t0, k = stack.pop()
            t2 = emul(t0, t0); t4 = emul(t2, t2)
            val = eadd(eadd(emul(c0, t4), emul(c1, t2)), c2)
            if val == (0, 0) or is_eisenstein_local_square(val, pi):
                return True
            v, _ = eval_pi(val, pi)
            if k >= v + margin:
                continue
            t3 = emul(t2, t0)
            der = eadd(emul((4, 0), emul(c0, t3)), emul((2, 0), emul(c1, t0)))
            vd = 1000 if der == (0, 0) else eval_pi(der, pi)[0]
            if v > 2 * vd:
                return True
            if min(2 * k, k + vd) >= v + margin:
                continue
            if k >= max_depth:
                return None
            pk = epow(pi, k)
            for r in residues:
                stack.append((eadd(t0, emul(r, pk)), k + 1))
        return False

    r1 = branch(b1, a, b2)
    if r1 is True: return True
    pi2 = emul(pi, pi); pi4 = emul(pi2, pi2)
    r2 = branch(emul(b2, pi4), emul(a, pi2), b1)
    if r2 is True: return True
    assert r1 is False and r2 is False, f"Uncertain at pi={pi}"
    return False

def two_isog_eisenstein(a, b, label=""):
    def selmer(A, B):
        disc = esub(emul(A, A), emul((4, 0), B))
        bad_norm = 6 * enorm(B) * enorm(disc)
        all_p = eisenstein_prime_factors(bad_norm)
        bad_p = [pi for pi in all_p if edivmod((2, 0), pi) is not None or edivmod(B, pi) is not None or edivmod(disc, pi) is not None]
        div_p = [pi for pi in eisenstein_prime_factors(enorm(B)) if edivmod(B, pi) is not None]
        # Z[w]* / sq = {1, -1} (since w = (w^2)^2 is a square!)
        divs = [(1, 0), (-1, 0)]
        for pi in div_p:
            divs = divs + [emul(d, pi) for d in divs]
        sel = []
        for d in divs:
            b2 = edivmod(B, d)
            assert b2 is not None
            if all(has_eisenstein_quartic_sol(d, A, b2, pi) for pi in bad_p):
                sel.append(d)
        return sel

    S1 = selmer(a, b)
    S2 = selmer(emul((-2, 0), a), esub(emul(a, a), emul((4, 0), b)))
    ub = int(round(math.log2(len(S1) * len(S2)))) - 2
    return {"S1": S1, "S2": S2, "rank_ub": ub}


# Cross-validate Eisenstein 2-descent on 3 rational curves:
# rank(E / Q(sqrt(-3))) == rank(E / Q) + rank(E^(-3) / Q)!!
print("=== 1. CROSS-VALIDATING EISENSTEIN Q(sqrt(-3)) 2-DESCENT ===")
for name, a, b in [("E1(2,1)", 0, 1600), ("E0(2,1)", 50, 225), ("E5(6,1)", 2*37**2*6 + 2*37*6*25, 4*37**3*36*25)]:
    rQ = two_isogeny_descent(a, b, name)
    rQm3 = two_isogeny_descent(-3 * a, 9 * b, name + "^(-3)")
    rK = two_isog_eisenstein((a, 0), (b, 0), name + "/Q(sqrt(-3))")
    print(f"  {name:10s}: UB(E/Q)={rQ['rank_ub']} + UB(E^-3/Q)={rQm3['rank_ub']} = {rQ['rank_ub']+rQm3['rank_ub']} vs UB(E/K)={rK['rank_ub']} (|S1|={len(rK['S1'])},|S2|={len(rK['S2'])})")

# NOW TEST FIBER (6, 1) [d = 37] OVER K = Q(sqrt(-3))!!
# On (6, 1), Z2^2 = 37*(s^2 + 48) = 37*(s - 4*sqrt(-3))*(s + 4*sqrt(-3)), Z1^2 = s^2 + 96, Z3^2 = 37*s^2 + 1200!
# Recall E5(6,1)/Q has EXACT rank 1 (|S1|=4, |S2|=2), so s^2 + 48 = 37 * square ALWAYS, and:
# Let pi37 = (5, 2) or (7, -2)? Check norm: 5^2 + 5*2 + 2^2 = 39; 4^2 + 4*3 + 3^2 = 37!!
# Check (4, 3): 4 + 3*w = 4 + 3*(1+sqrt(-3))/2 = (11 + 3*sqrt(-3))/2 -> norm = (121 + 27)/4 = 37!!
# At w = 12 (s = 10): s - 4*sqrt(-3) = 10 - 4*(2*w - 1) = 14 - 8*w = (14, -8)
# At w = 2 (s = -10): s - 4*sqrt(-3) = -10 - 4*(2*w - 1) = -6 - 8*w = (-6, -8) (conjugate of -(14,-8)!)
# Compute squarefree Eisenstein class of 37*(s - 4*sqrt(-3)) at s = 10 and s = -10!
def sqfree_eis(z):
    for pi in eisenstein_prime_factors(enorm(z)):
        pi2 = emul(pi, pi)
        while True:
            q = edivmod(z, pi2)
            if q is None: break
            z = q
    return z

s_deg_plus = (14, -8)    # 10 - 4*sqrt(-3)
s_deg_minus = (-6, -8)   # -10 - 4*sqrt(-3)
gamma_p = sqfree_eis(emul((37, 0), s_deg_plus))
gamma_m = sqfree_eis(emul((37, 0), s_deg_minus))
print(f"\n=== 2. FIBER (6, 1) [d = 37] OVER EISENSTEIN FIELD K = Q(sqrt(-3)) ===")
print(f"  Degenerate twists gamma = sqfree(37*(s - 4*sqrt(-3))) at s=±10: gamma(+)={gamma_p} (norm {enorm(gamma_p)}), gamma(-)={gamma_m} (norm {enorm(gamma_m)})")

# For each gamma, form the TWO non-Q-defined elliptic curves over K = Q(sqrt(-3)):
#   Curve K1: gamma * Y^2 = 37*(s - 4*sqrt(-3))*(s^2 + 96)
#     Let u = s - 4*sqrt(-3), so s = u + 4*sqrt(-3):
#     s^2 + 96 = u^2 + 8*sqrt(-3)*u + (-48 + 96) = u^2 + 8*sqrt(-3)*u + 48!
#     Multiply by 37*gamma: X = 37*gamma*u => Y^2 = X*(X^2 + (8*sqrt(-3)*37*gamma)*X + 48*(37*gamma)^2)!
#   Curve K2: gamma * Y^2 = 37*(s - 4*sqrt(-3))*(37*s^2 + 1200)
#     37*s^2 + 1200 = 37*u^2 + 296*sqrt(-3)*u + (37*(-48) + 1200) = 37*u^2 + 296*sqrt(-3)*u - 576!
#     Multiply by gamma: X = 37*gamma*u => Y^2 = X*(X^2 + (296*sqrt(-3)*gamma)*X - 576*37*gamma^2)!
sq3 = (-1, 2)  # sqrt(-3)
for tag, gam in [("s=+10", gamma_p), ("s=-10", gamma_m)]:
    # Curve K1: a = 8*37*sqrt(-3)*gam, b = 48*37^2*gam^2  (scale X by 37? Wait: keep X = 37*gam*u -> already integral!)
    # Divide X by 4 -> a1 = 2*37*sq3*gam, b1 = 3*37^2*gam^2!
    a1 = emul((74, 0), emul(sq3, gam))
    b1 = emul((3 * 37 * 37, 0), emul(gam, gam))
    d1 = two_isog_eisenstein(a1, b1, f"K1({tag})")
    # Curve K2: divide X by 4 -> a2 = 74*sq3*gam, b2 = -36*37*gam^2!
    a2 = emul((74, 0), emul(sq3, gam))
    b2 = emul((-36 * 37, 0), emul(gam, gam))
    d2 = two_isog_eisenstein(a2, b2, f"K2({tag})")
    print(f"  [{tag}] gamma={gam}:")
    print(f"    Curve K1 (with s^2+96)      : |S1|={len(d1['S1'])}, |S2|={len(d1['S2'])} => rank_Q(sqrt(-3)) <= {d1['rank_ub']}!!")
    print(f"    Curve K2 (with 37*s^2+1200) : |S1|={len(d2['S1'])}, |S2|={len(d2['S2'])} => rank_Q(sqrt(-3)) <= {d2['rank_ub']}!!")
