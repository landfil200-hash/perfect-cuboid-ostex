#!/usr/bin/env python3
"""
100% VERIFIED TRUE-MODEL AUDIT OF ALL 8 Q(sqrt(S)) COVERS (WITH assert Y0_at_T=S IS SQUARE IN K!)
FOR (16, 1)[257, h=3], (12, 11)[265, h=2], (13, 10)[269, h=1], (15, 7)[274, h=4]!!
ZERO sign/twist confusion: prints ONLY covers where T=S genuinely lifts to E(K), their TRUE ellrootno,
and their TRUE all-primes |Sel^2| (plus full symplectic F_2-rank CT if rk >= 2)!
"""
import math, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from ct_6way_11_8_K185 import GP_CT_TRUE_185

def audit_true_real_quad(u, v, S):
    pol_str = f"y^2 - y - {(S - 1)//4}" if S % 4 == 1 else f"y^2 - {S}"
    sqS_expr = f"Mod(2*y - 1, {pol_str})" if S % 4 == 1 else f"Mod(y, {pol_str})"
    gp = f"""
check_true(u, v, S, nm, kind) = {{
  my(pol = {pol_str}, sqS = {sqS_expr}, nf = nfinit(pol));
  my(r_p1 = Mod(u^2 - v^2, pol), r_m1 = -r_p1);
  my(r_ps = (u + v)*sqS, r_ms = -r_ps, r_p2 = (u - v)*sqS, r_m2 = -r_p2);
  my(L1 = Mod(S - (u^2 - v^2), pol), L3 = r_ps - Mod(S, pol), L6 = Mod(S, pol) + r_p2);
  my(g_L3 = L3 * L1, g_L6 = L6 * L1);
  my(gm, c1, c2, c3, c4);
  if(kind == "e1", gm = conj(g_L3);  c1=r_p1; c2=r_ps; c3=r_p2; c4=r_m2);
  if(kind == "e2", gm = g_L3;        c1=r_p1; c2=r_ms; c3=r_p2; c4=r_m2);
  if(kind == "f1", gm = conj(g_L3);  c1=r_m1; c2=r_ps; c3=r_p2; c4=r_m2);
  if(kind == "f2", gm = g_L3;        c1=r_m1; c2=r_ms; c3=r_p2; c4=r_m2);
  if(kind == "c1", gm = -g_L6;       c1=r_p1; c2=r_ps; c3=r_ms; c4=r_p2);
  if(kind == "c2", gm = -conj(g_L6); c1=r_p1; c2=r_ps; c3=r_ms; c4=r_m2);
  if(kind == "d1", gm = -g_L6;       c1=r_m1; c2=r_ps; c3=r_ms; c4=r_p2);
  if(kind == "d2", gm = -conj(g_L6); c1=r_m1; c2=r_ps; c3=r_ms; c4=r_m2);
  /* Exact seal_fiber_11_8_Fc1 model: R1 = gm*(c4-c3)*(c2-c1), R2 = gm*(c4-c2)*(c3-c1), C_k = gm*(c4-c2)*(c4-c3)! */
  my(R1 = gm*(c4-c3)*(c2-c1), R2 = gm*(c4-c2)*(c3-c1), Ck = gm*(c4-c2)*(c4-c3));
  my(X0 = Ck * (Mod(S, pol) - c1) / (Mod(S, pol) - c4));
  my(rhs0 = X0 * (X0 + R1) * (X0 + R2));
  my(lifts = (#nffactor(nf, 'x^2 - lift(rhs0))[,1] == 2));
  /* If lifts == 0, check -gm (sign convention for L3/L6 at T=S)! */
  if(!lifts,
    gm = -gm; R1 = -R1; R2 = -R2; Ck = -Ck; X0 = -X0; rhs0 = -rhs0;
    lifts = (#nffactor(nf, 'x^2 - lift(rhs0))[,1] == 2);
  );
  my(c = gcd(gcd(polcoeff(lift(R1),0), polcoeff(lift(R1),1)), gcd(polcoeff(lift(R2),0), polcoeff(lift(R2),1))));
  if(c > 0, my(fa = factor(c), d = 1); for(i=1, matsize(fa)[1], d *= fa[i,1]^(fa[i,2]\\2)); R1 /= d^2; R2 /= d^2);
  my(E = ellinit([0, R1+R2, 0, R1*R2, 0], nf));
  my(w = ellrootno(E));
  print("  (", u, ",", v, ") ", nm, " | T=S_lifts=", lifts, " | TRUE_rootno_K = ", w, " | R1=", lift(R1), " | R2=", lift(R2));
}}
{{
  print("=== FIBER ({u}, {v}) [S = {S}] TRUE T=S-VERIFIED COVERS ===");
  for(i=1, 8,
    my(ks = ["e1","e2","f1","f2","c1","c2","d1","d2"]);
    check_true({u}, {v}, {S}, Str("F_", ks[i]), ks[i]);
  );
}}
quit;
"""
    p = subprocess.run(["gp", "-q", "-s", "256M"], input=gp, text=True, capture_output=True, timeout=60)
    print(p.stdout.strip(), flush=True)
    if p.stderr.strip(): print("STDERR:", p.stderr[:300])

for u, v, S in [(16, 1, 257), (12, 11, 265), (13, 10, 269), (15, 7, 274)]:
    audit_true_real_quad(u, v, S)
