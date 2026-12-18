#!/usr/bin/env python3
"""
CLEAN TOP-LEVEL PARI/GP DIAGNOSTIC:
  1. Exact Q-CT (3 -> 1?) on E5(13, 10) [269] and E5(15, 7) [274]!
  2. Exact root numbers over Q(sqrt(S)) of ALL 8 real-quadratic covers F_e1..F_f2, F_c1..F_d2 on:
     (13, 10)[269, h=1], (16, 1)[257, h=3], (12, 11)[265, h=2], (15, 7)[274, h=4]!
  3. Complete L6_set & branch audit of (13, 10)[269, h=1] via RealQuadUFD(269) using exact E_C2 rank-2 basis!
"""
import subprocess, sys, time
from fractions import Fraction

sys.path.insert(0, "analysis")
from attack_real_quad_ufd_band200 import RealQuadUFD
from certify_real_quad_ufd_chabauty import RealQuadChabauty
from deep_audit_41_to_65 import sqfree_int
from attack_band300_frontier6 import GP_Q_CT

print("=== 1. EXACT Q-CT ON E5(13, 10) [269] AND E5(15, 7) [274] ===", flush=True)
gp_e5 = GP_Q_CT + """
{
  /* E5: Y^2 = X*(X + 2*S^2*u*v)*(X + 2*S*u*v*(u-v)^2) */
  run_Q_ct_6way("(13,10) E5", 2*269^2*13*10, 2*269*13*10*(13-10)^2);
  run_Q_ct_6way("(15,7) E5",  2*274^2*15*7,  2*274*15*7*(15-7)^2);
  /* Also get exact rank-2 generators of E2(13,9) and E1(14,9)! */
  E2_13_9 = ellinit([0, -16*13^2*9^2, 0, (4*250*13*9)^2, 0]);
  print("E2(13,9) gens = ", ellrank(E2_13_9, 2));
  E1_14_9 = ellinit([0, 0, 0, (4*277*14*9)^2, 0]);
  print("E1(14,9) gens = ", ellrank(E1_14_9, 2));
}
quit;
"""
p1 = subprocess.run(["gp", "-q", "-s", "256M"], input=gp_e5, text=True, capture_output=True, timeout=120)
print(p1.stdout.strip(), flush=True)

print("\n=== 2. COMPLETE Q(sqrt(269)) [h=1] BRANCH AUDIT ON (13, 10) [S=269] ===", flush=True)
u, v, S = 13, 10, 269
K = RealQuadUFD(S); chab = RealQuadChabauty(S)
k = (u*v)//2; c0 = k*S
a_C2 = (u*u + u*v + v*v)*c0; b_C2 = k*k*c0*c0
s_C2 = K.mul((c0, 0), (-(u*u + u*v + v*v + (u + v)) // 2, u + v))
P1 = (Fraction(672500), Fraction(2080378750))
P2 = (Fraction(-13469395337125, 1990921), Fraction(2699843296753728125, 2809189531))
for X, Y in (P1, P2): assert Y*Y == X*(X*X + a_C2*X + b_C2)
gens = [(sqfree_int(Fraction(b_C2)), K.sqfree(K.neg(s_C2)))]
for P in (P1, P2):
    px, qx = P[0].numerator, P[0].denominator
    diff = K.sub((px, 0), K.mul((qx, 0), s_C2))
    gens.append((sqfree_int(P[0]), K.sqfree(K.mul((qx, 0), diff))))
grp = {(1, (1, 0))}
for gq, gk in gens:
    grp = grp | {(sqfree_int(Fraction(s_*gq)), K.sqfree(K.mul(z_, gk))) for (s_, z_) in grp}
sqS = (-1, 2)
L1_deg = (S - (u*u - v*v), 0)
L6_deg = K.add((S, 0), K.mul((u - v, 0), sqS))
target_L6 = K.sqfree(K.mul(L6_deg, L1_deg))
diff1 = K.sub((P1[0].numerator, 0), K.mul((P1[0].denominator, 0), s_C2))
scale2 = K.sqfree(K.mul(target_L6, diff1))
L6_set = sorted({K.sqfree(K.mul(scale2, gk)) for (gq, gk) in grp if gq == S})
print(f"  E_C2(13,10): |grp|={len(grp)}/8 (COMPLETE={len(grp)==8}) | COMPLETE L6_set ({len(L6_set)}): {L6_set}", flush=True)
r_p1 = (u*u - v*v, 0); r_m1 = (-(u*u - v*v), 0)
r_ps = K.mul((u+v, 0), sqS); r_ms = K.neg(r_ps)
r_p2 = K.mul((u-v, 0), sqS); r_m2 = K.neg(r_p2)
for r6 in L6_set:
    nr6 = K.neg(r6); ncr6 = K.neg(K.conj(r6))
    row = []
    for nm, gamma, rts in [("F_c1", nr6, (r_p1, r_ps, r_ms, r_p2)), ("F_c2", ncr6, (r_p1, r_ps, r_ms, r_m2)),
                           ("F_d1", nr6, (r_m1, r_ps, r_ms, r_p2)), ("F_d2", ncr6, (r_m1, r_ps, r_ms, r_m2))]:
        R1, R2, M, sc = chab.build_model(gamma, *rts)
        ub, ubs = K.three_center_ub(R1, R2)
        row.append(f"{nm}:{ub}{ubs}")
    print(f"    L6={r6}: " + " | ".join(row), flush=True)

print("\n=== 3. Q(sqrt(S)) ROOT NUMBERS OF ALL 8 COVERS ON (16,1)[257,h=3], (12,11)[265,h=2], (15,7)[274,h=4] ===", flush=True)
gp3 = r"""
check_cover_nf(nf, nm, gam, r1, r2, r3, r4) = {
  my(R1 = gam*(r1-r4)*(r2-r1)*(r4-r3), R2 = gam*(r1-r4)*(r3-r1)*(r4-r2));
  my(c = gcd(gcd(polcoeff(lift(R1),0), polcoeff(lift(R1),1)), gcd(polcoeff(lift(R2),0), polcoeff(lift(R2),1))));
  if(c > 0, my(fa = factor(c), d = 1); for(i=1, matsize(fa)[1], d *= fa[i,1]^(fa[i,2]\2)); R1 /= d^2; R2 /= d^2);
  my(E = ellinit([0, R1+R2, 0, R1*R2, 0], nf));
  print("    ", nm, ": rootno_K = ", ellrootno(E));
}
probe_fiber(u, v, S) = {
  my(pol = if(S % 4 == 1, y^2 - y - (S-1)/4, y^2 - S));
  my(sqS = if(S % 4 == 1, Mod(2*y - 1, pol), Mod(y, pol)));
  my(bnf = bnfinit(pol, 1), nf = bnf.nf);
  print("\n>>> FIBER (", u, ",", v, ") S=", S, " | h_K=", bnf.cyc, " <<<");
  my(r_p1 = Mod(u^2 - v^2, pol), r_m1 = -r_p1);
  my(r_ps = (u + v)*sqS, r_ms = -r_ps, r_p2 = (u - v)*sqS, r_m2 = -r_p2);
  my(L1 = Mod(S - (u^2 - v^2), pol), L3 = r_ps - Mod(S, pol), L6 = Mod(S, pol) + r_p2);
  my(g_L3 = L3 * L1, g_L6 = L6 * L1);
  check_cover_nf(nf, "F_e1(L3)", conj(g_L3), r_p1, r_ps, r_p2, r_m2);
  check_cover_nf(nf, "F_e2(L3)", g_L3,       r_p1, r_ms, r_p2, r_m2);
  check_cover_nf(nf, "F_f1(L3)", conj(g_L3), r_m1, r_ps, r_p2, r_m2);
  check_cover_nf(nf, "F_f2(L3)", g_L3,       r_m1, r_ms, r_p2, r_m2);
  check_cover_nf(nf, "F_c1(L6)", -g_L6,      r_p1, r_ps, r_ms, r_p2);
  check_cover_nf(nf, "F_c2(L6)", -conj(g_L6),r_p1, r_ps, r_ms, r_m2);
  check_cover_nf(nf, "F_d1(L6)", -g_L6,      r_m1, r_ps, r_ms, r_p2);
  check_cover_nf(nf, "F_d2(L6)", -conj(g_L6),r_m1, r_ps, r_ms, r_m2);
}
{
  probe_fiber(16, 1, 257);
  probe_fiber(12, 11, 265);
  probe_fiber(15, 7, 274);
}
quit;
"""
p3 = subprocess.run(["gp", "-q", "-s", "256M"], input=gp3, text=True, capture_output=True, timeout=120)
print(p3.stdout.strip())
if p3.stderr.strip(): print("STDERR:", p3.stderr[:400])
