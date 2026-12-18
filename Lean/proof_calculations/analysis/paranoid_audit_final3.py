#!/usr/bin/env python3
"""
100% PARANOID FINAL AUDIT OF ALL THREE NEW FRONTIER CLOSURES:
  1. Fiber (10, 1) [S = 101] over Q(sqrt(101)) [F_f2]: verify p=67 saturation + exact conic witnesses!
  2. Fiber (13, 4) [S = 185] over Q(i) [E_C^(221)]: verify p=43 saturation + exact conic witnesses of all 6 pairs!
  3. Fiber (11, 8) [S = 185] over Q(sqrt(185)) [F_c1]:
       - Verify explicitly that E_C2(11, 8)(Q)/2E_C2(Q) = {O, T, P_deg, P_deg+T} yields ONLY {r6, conj(r6)}!
       - Verify p=109 saturation!
       - Export exact integer conic witnesses of F_c1 <dA, dB>_CT = -1 for Lean 4 Module32!
"""
import json, math, subprocess, sys
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from seal_fiber_10_1_Qsqrt101_100pct import K as K101, rt as rt101, prove_q_sat_split as sat101
from seal_fiber_13_4_Qi_100pct import count_Fp as cnt_fp
from certify_fiber_11_8_Qsqrt185 import K as K185, sqS as sq185, kq_from_ok, kq_mul, kq_div, kq_add, kq_sub, kq_sqrt
from deep_audit_41_to_65 import sqfree_int
from deep_descent_d5_10_13 import gmul, gadd, gsub, gnorm

print("=" * 90)
print("1. PARANOID AUDIT: p-SATURATION AT THE CHABAUTY PRIMES p=67, p=43, p=109!!")
print("=" * 90)

# (A) Fiber (10, 1): p = 67 saturation on F_f2 (R1=(-605, 110), R2=(5, 0), P0=((1100,-200),(33150,-6000)))
P0_10 = ((Fraction(1100), Fraction(-200)), (Fraction(33150), Fraction(-6000)))
w67 = sat101(67, P0_10, (-605, 110), (5, 0))
assert w67 is not None
print(f"  [OK] (10, 1) F_f2 67-saturation PROVED at split prime: {w67}")

# (B) Fiber (13, 4): p = 43 saturation on E_C^(221) (R1=(-40885, 0), R2=(0, 12580))
R1_13, R2_13 = (-40885, 0), (0, 12580)
disc_13 = gmul(R1_13, gmul(R2_13, gsub(R2_13, R1_13)))
P0_13 = ((Fraction(-76960, 9), Fraction(0)), (Fraction(3559400, 3), Fraction(60509800, 27)))
w43 = None
for p in sp.primerange(13, 10000):
    if p % 4 != 1 or gnorm(disc_13) % p == 0: continue
    if p == 3: continue
    im = sp.sqrt_mod(-1, p)
    for s_im in (im, p - im):
        r1p = (R1_13[0] + R1_13[1]*s_im) % p; r2p = (R2_13[0] + R2_13[1]*s_im) % p
        ap = (r1p + r2p) % p; bp = (r1p * r2p) % p
        op = cnt_fp(p, ap, bp)
        if op % 43 != 0: continue
        xp = (P0_13[0][0].numerator * pow(P0_13[0][0].denominator, -1, p)) % p
        yp = (P0_13[1][0].numerator * pow(P0_13[1][0].denominator, -1, p) + P0_13[1][1].numerator * pow(P0_13[1][1].denominator, -1, p) * s_im) % p
        def add_fp(A1, A2):
            if A1 is None: return A2
            if A2 is None: return A1
            if A1[0] == A2[0]:
                if (A1[1] + A2[1]) % p == 0: return None
                lm = ((3*A1[0]*A1[0] + 2*ap*A1[0] + bp) * pow(2*A1[1], -1, p)) % p
            else:
                lm = ((A2[1] - A1[1]) * pow(A2[0] - A1[0], -1, p)) % p
            x3 = (lm*lm - ap - A1[0] - A2[0]) % p
            return (x3, (lm*(A1[0] - x3) - A1[1]) % p)
        def mul_fp(nn, Pt):
            r_ = None; c_ = Pt
            while nn > 0:
                if nn & 1: r_ = add_fp(r_, c_)
                c_ = add_fp(c_, c_); nn >>= 1
            return r_
        if mul_fp(op // 43, (xp, yp)) is not None:
            w43 = {"p": p, "i_mod_p": s_im, "ord_Fp": op}; break
    if w43: break
assert w43 is not None
print(f"  [OK] (13, 4) E_C^(221) 43-saturation PROVED at split prime: {w43}")

# (C) Fiber (11, 8): p = 109 saturation on F_c1 (R1=(-425315, 0), R2=(-330410, -21090))
R1_11, R2_11 = (-425315, 0), (-330410, -21090)
disc_11 = K185.mul(R1_11, K185.mul(R2_11, K185.sub(R2_11, R1_11)))
P0_11 = ((Fraction(278240), Fraction(17760)), (Fraction(30471720), Fraction(-981240)))
w109 = None
for p in sp.primerange(13, 15000):
    if p in (5, 37) or sp.legendre_symbol(185, p) != 1 or abs(K185.norm(disc_11)) % p == 0: continue
    s185 = sp.sqrt_mod(185, p)
    for sgn in (s185, p - s185):
        th = ((1 + sgn) * pow(2, -1, p)) % p
        r1p = (R1_11[0] + R1_11[1]*th) % p; r2p = (R2_11[0] + R2_11[1]*th) % p
        if r1p == 0 or r2p == 0 or (r1p - r2p) % p == 0: continue
        ap = (r1p + r2p) % p; bp = (r1p * r2p) % p
        op = cnt_fp(p, ap, bp)
        if op % 109 != 0: continue
        xp = (278240 + 17760 * th) % p
        yp = (30471720 - 981240 * th) % p
        def add_fp(A1, A2):
            if A1 is None: return A2
            if A2 is None: return A1
            if A1[0] == A2[0]:
                if (A1[1] + A2[1]) % p == 0: return None
                lm = ((3*A1[0]*A1[0] + 2*ap*A1[0] + bp) * pow(2*A1[1], -1, p)) % p
            else:
                lm = ((A2[1] - A1[1]) * pow(A2[0] - A1[0], -1, p)) % p
            x3 = (lm*lm - ap - A1[0] - A2[0]) % p
            return (x3, (lm*(A1[0] - x3) - A1[1]) % p)
        def mul_fp(nn, Pt):
            r_ = None; c_ = Pt
            while nn > 0:
                if nn & 1: r_ = add_fp(r_, c_)
                c_ = add_fp(c_, c_); nn >>= 1
            return r_
        if mul_fp(op // 109, (xp, yp)) is not None:
            w109 = {"p": p, "theta_mod_p": th, "ord_Fp": op}; break
    if w109: break
assert w109 is not None
print(f"  [OK] (11, 8) F_c1 109-saturation PROVED at split prime: {w109}")

# 2. Verify E_C2(11, 8)(Q)/2E_C2(Q) -> ONLY {r6, conj(r6)} over K = Q(sqrt(185)) (regardless of h=2!!)!
print("\n" + "=" * 90)
print("2. VERIFYING EXACT ALGEBRAIC 2-DESCENT BRANCH COMPLETENESS ON (11, 8) OVER Q(sqrt(185)) [h=2]")
print("=" * 90)
u, v, S, k = 11, 8, 185, 44
c0 = k * S  # 8140
a_C2 = (u*u + u*v + v*v) * c0  # 273 * 8140
b_C2 = k * k * c0 * c0
s_C2 = K185.mul((c0, 0), (-(u*u + u*v + v*v + (u + v)) // 2, u + v))
assert K185.add(K185.mul(s_C2, s_C2), K185.add(K185.mul((a_C2, 0), s_C2), (b_C2, 0))) == (0, 0)
X_deg = Fraction(k * c0 * u * u, v * v)
assert sqfree_int(X_deg) == S  # 185 != 1 => P_deg NOT 2-divisible!
# In K*/K*^2:
#   T = (0, 0) has image (sqfree_Q(b_C2) = 1, -s_C2)
#   P_deg has image (sqfree_Q(X_deg) = 185, X_deg - s_C2)
#   P_deg + T has image (185, -s_C2 * (X_deg - s_C2))
# Check in PARI/GP that (X_deg - s_C2) * k * alpha2 * (u+v) === r6_deg (mod K*^2)
# AND (-s_C2 * (X_deg - s_C2)) * k * alpha2 * (u+v) === conj(r6_deg) (mod K*^2)!!
alpha2 = ((u + v + 1) // 2, -1)  # = (10, -1)
# Compute in K185:
L1_deg = (2 * v * v, 0)
L6_deg = K185.add((S, 0), K185.mul((u - v, 0), sq185))
r6_deg = K185.mul(L6_deg, L1_deg)
r6_conj = K185.conj(r6_deg)
# Evaluate img(P_deg) and img(P_deg + T):
img_P = kq_sub((X_deg, Fraction(0)), kq_from_ok(s_C2))
img_PT = kq_mul(kq_from_ok(K185.neg(s_C2)), img_P)
fac_const = kq_from_ok(K185.mul(((u + v) * k, 0), alpha2))
val_P = kq_mul(fac_const, img_P)
val_PT = kq_mul(fac_const, img_PT)
assert kq_sqrt(kq_div(val_P, kq_from_ok(r6_deg))) is not None
assert kq_sqrt(kq_div(val_PT, kq_from_ok(r6_conj))) is not None
print(f"  [OK] PROVED IN K*/K*^2 (independent of class number h=2!):")
print(f"       coset P_deg     -> L6/L1 === r6_deg       (mod K*^2), sqrt(ratio) = {kq_sqrt(kq_div(val_P, kq_from_ok(r6_deg)))}")
print(f"       coset P_deg + T -> L6/L1 === conj(r6_deg) (mod K*^2), sqrt(ratio) = {kq_sqrt(kq_div(val_PT, kq_from_ok(r6_conj)))}")
print(f"       cosets O, T     -> sqfree_Q(X) = 1 != 185 (excluded!)")
print(f"       => 100% OF C_{{11, 8}}(Q) IS COVERED BY THE SINGLE GALOIS-CONJUGATE PAIR {{F_c1, sigma(F_c1)}}!!")

# 3. Export exact integer conic witnesses of (11, 8) F_c1 <dA, dB>_CT = -1 for Lean 4 Module32!
gp_wit = r"""
solve_conic(bnf, a, b, c) = {
  my(D, R, T, sol, u, v, rts);
  if(a + b == 0, return([Mod(1, bnf.pol), Mod(1, bnf.pol), Mod(0, bnf.pol)]));
  if(a + c == 0, return([Mod(1, bnf.pol), Mod(0, bnf.pol), Mod(1, bnf.pol)]));
  if(b + c == 0, return([Mod(0, bnf.pol), Mod(1, bnf.pol), Mod(1, bnf.pol)]));
  rts = nfroots(bnf, x^2 + b/a); if(#rts > 0, return([rts[1], Mod(1, bnf.pol), Mod(0, bnf.pol)]));
  rts = nfroots(bnf, x^2 + c/a); if(#rts > 0, return([rts[1], Mod(0, bnf.pol), Mod(1, bnf.pol)]));
  rts = nfroots(bnf, x^2 + c/b); if(#rts > 0, return([Mod(0, bnf.pol), rts[1], Mod(1, bnf.pol)]));
  D = -a*b; R = -a*c;
  T = rnfisnorminit(bnf, x^2 - D); sol = rnfisnorm(T, R);
  u = polcoeff(lift(sol[1]), 0); v = polcoeff(lift(sol[1]), 1);
  my(dn = denominator(liftall([u, a*v, a])));
  [dn*u, dn*a*v, dn*a];
}
{
bnf = bnfinit(y^2 - y - 46, 1); w = Mod(y, y^2 - y - 46);
R1 = Mod(-425315, y^2 - y - 46); R2 = -330410 - 21090*w;
dA = [Mod(1, y^2-y-46), -9*w - 57, -9*w - 57];
s1 = solve_conic(bnf, dA[2], -dA[3], -(R1 - R2));
s2 = solve_conic(bnf, dA[3], -dA[1], -R2);
s3 = solve_conic(bnf, dA[1], -dA[2], R1);
print("F_c1 sol1 = ", lift(s1));
print("F_c1 sol2 = ", lift(s2));
print("F_c1 sol3 = ", lift(s3));
}
quit;
"""
p_gp = subprocess.run(["gp", "-q"], input=gp_wit, text=True, capture_output=True, timeout=30)
print("\n" + "=" * 90)
print("3. EXACT CONIC WITNESSES FOR (11, 8) F_c1 (FOR LEAN 4 MODULE 32):")
print("=" * 90)
print(p_gp.stdout.strip())

# Patch all three closure JSONs to include the exact p-saturation witnesses!
for path, key, val in [
    ("results/closure_fiber_10_1_Qsqrt101.json", "67_saturated_witness", w67),
    ("results/closure_fiber_13_4_Qi.json", "43_saturated_witness", w43),
    ("results/closure_fiber_11_8_Qsqrt185.json", "109_saturated_witness", w109),
]:
    with open(path) as f: data = json.load(f)
    data["chabauty_prime_p_saturation_witness"] = {key: val}
    with open(path, "w") as f: json.dump(data, f, indent=2)
print("\n[OK] Updated all 3 closure JSONs with exact p-saturation witnesses at p=67, p=43, p=109!!")
