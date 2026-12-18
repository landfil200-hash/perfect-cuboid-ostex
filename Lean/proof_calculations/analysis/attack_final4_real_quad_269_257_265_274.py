#!/usr/bin/env python3
"""
CLASS-NUMBER-FREE ALL-PRIMES TRUE Sel^2 + 6-WAY CT OVER Q(sqrt(S)) ON THE FINAL FOUR FIBERS OF S <= 300:
  - (13, 10) [S = 269, h = 1]: F_c1, F_c2, F_e1, F_e2  (+ check Q-CT 3->1 on E5(13,10)!)
  - (16,  1) [S = 257, h = 3]: F_e1, F_c1, F_c2        (h=3 ODD => Cl[2]=0, all rootno_K = -1!)
  - (12, 11) [S = 265, h = 2]: F_e1, F_f2              (exact twin of (11,8)[185, h=2], rootno_K = -1!)
  - (15,  7) [S = 274, h = 4]: F_e1, F_d1, F_d2        (all rootno_K = -1! + check Q-CT 3->1 on E5(15,7)!)

Also pulls exact PARI/GP rank-2 generators of E_C1 & E_C2 for each fiber so we immediately know
exact |L3_set| and |L6_set| (complete)!
"""
import subprocess, sys, time

sys.path.insert(0, "analysis")
from ct_6way_11_8_K185 import GP_CT_TRUE_185

# 1. Exact Q-CT on E5(13,10), E5(15,7), E1(13,10), E2(14,9) using PARI/GP ellrank + explicit 6-way CT!
print("=" * 92)
print("1. EXACT RANK & GENERATORS OF E_C1 (~E5), E_C2 (~E4) ON (13,10), (16,1), (12,11), (15,7)")
print("=" * 92, flush=True)
gp_gens = r"""
show_c1c2(u, v) = {
  my(S = u^2+v^2, k = u*v/2, c0 = k*S);
  /* Wait: for (15, 7) BOTH u, v are odd -> u*v is ODD, so k = u*v (use E5/E4 directly: 2*k = u*v -> multiply by 2!) */
  my(E_C1, E_C2);
  if((u*v) % 2 == 0,
    E_C1 = ellinit([0, -(u^2 - u*v + v^2)*c0, 0, k^2*c0^2, 0]);
    E_C2 = ellinit([0,  (u^2 + u*v + v^2)*c0, 0, k^2*c0^2, 0]);
  ,
    my(c2 = 2*u*v*S);
    E_C1 = ellinit([0, -(u^2 - u*v + v^2)*c2, 0, (u*v)^2*c2^2, 0]);
    E_C2 = ellinit([0,  (u^2 + u*v + v^2)*c2, 0, (u*v)^2*c2^2, 0]);
  );
  my(r1 = ellrank(E_C1, 2), r2 = ellrank(E_C2, 2));
  print("(",u,",",v,") S=",S," | E_C1(~E5)=", r1[1..3], " #g=", #r1[4], " | E_C2(~E4)=", r2[1..3], " #g=", #r2[4]);
  if(#r1[4] > 0, print("    E_C1 gens: ", r1[4]));
  if(#r2[4] > 0, print("    E_C2 gens: ", r2[4]));
}
{
  show_c1c2(13, 10);
  show_c1c2(16, 1);
  show_c1c2(12, 11);
  show_c1c2(15, 7);
}
quit;
"""
p_g = subprocess.run(["gp", "-q", "-s", "256M"], input=gp_gens, text=True, capture_output=True, timeout=120)
print(p_g.stdout.strip())
if p_g.stderr.strip(): print("STDERR:", p_g.stderr[:300])

# 2. Generalize GP_CT_TRUE_185 to ANY real-quadratic field pol = y^2 - y - m (S==1 mod 4) or y^2 - S (S==2 mod 4)!!
def run_real_quad_sel2_ct(u, v, S, covers_to_test):
    pol_str = f"y^2 - y - {(S - 1)//4}" if S % 4 == 1 else f"y^2 - {S}"
    pol2_str = pol_str.replace("y", "y2")
    polp_str = pol_str.replace("y", "yp")
    polk_str = pol_str.replace("y", "k")
    gp_base = (GP_CT_TRUE_185
               .replace("y^2 - y - 46", pol_str)
               .replace("y2^2 - y2 - 46", pol2_str)
               .replace("yp^2 - yp - 46", polp_str)
               .replace("k^2 - k - 46", polk_str)
               .replace("sqrt(185)", f"sqrt({S})"))
    sqS_expr = f"Mod(2*y - 1, {pol_str})" if S % 4 == 1 else f"Mod(y, {pol_str})"
    calls = []
    for nm, kind in covers_to_test:
        calls.append(f'  run_cov({u}, {v}, {S}, "{nm}", "{kind}");')
    gp_wrap = gp_base + f"""
run_cov(u, v, S, nm, kind) = {{
  my(pol = {pol_str}, sqS = {sqS_expr});
  my(r_p1 = Mod(u^2 - v^2, pol), r_m1 = -r_p1);
  my(r_ps = (u + v)*sqS, r_ms = -r_ps, r_p2 = (u - v)*sqS, r_m2 = -r_p2);
  my(L1 = Mod(S - (u^2 - v^2), pol), L3 = r_ps - Mod(S, pol), L6 = Mod(S, pol) + r_p2);
  my(g_L3 = L3 * L1, g_L6 = L6 * L1);
  my(gam, r1, r2, r3, r4);
  if(kind == "e1", gam = conj(g_L3); r1=r_p1; r2=r_ps; r3=r_p2; r4=r_m2);
  if(kind == "e2", gam = g_L3;       r1=r_p1; r2=r_ms; r3=r_p2; r4=r_m2);
  if(kind == "f1", gam = conj(g_L3); r1=r_m1; r2=r_ps; r3=r_p2; r4=r_m2);
  if(kind == "f2", gam = g_L3;       r1=r_m1; r2=r_ms; r3=r_p2; r4=r_m2);
  if(kind == "c1", gam = -g_L6;      r1=r_p1; r2=r_ps; r3=r_ms; r4=r_p2);
  if(kind == "c2", gam = -conj(g_L6);r1=r_p1; r2=r_ps; r3=r_ms; r4=r_m2);
  if(kind == "d1", gam = -g_L6;      r1=r_m1; r2=r_ps; r3=r_ms; r4=r_p2);
  if(kind == "d2", gam = -conj(g_L6);r1=r_m1; r2=r_ps; r3=r_ms; r4=r_m2);
  my(R1 = gam*(r1-r4)*(r2-r1)*(r4-r3), R2 = gam*(r1-r4)*(r3-r1)*(r4-r2));
  my(c = gcd(gcd(polcoeff(lift(R1),0), polcoeff(lift(R1),1)), gcd(polcoeff(lift(R2),0), polcoeff(lift(R2),1))));
  if(c > 0, my(fa = factor(c), d = 1); for(i=1, matsize(fa)[1], d *= fa[i,1]^(fa[i,2]\\2)); R1 /= d^2; R2 /= d^2);
  my(a1 = polcoeff(lift(R1),0), b1 = polcoeff(lift(R1),1), a2 = polcoeff(lift(R2),0), b2 = polcoeff(lift(R2),1));
  attack_11_8_curve(nm, a1, b1, a2, b2);
}}
{{
{chr(10).join(calls)}
}}
quit;
"""
    p = subprocess.run(["gp", "-q", "-s", "256M"], input=gp_wrap, text=True, capture_output=True, timeout=240)
    print(p.stdout.strip(), flush=True)
    if p.stderr.strip(): print("STDERR:", p.stderr[:300], flush=True)

print("\n" + "=" * 92)
print("2. ALL-PRIMES TRUE Sel^2 + 6-WAY CT OVER Q(sqrt(S)) FOR (13,10)[269], (16,1)[257], (12,11)[265], (15,7)[274]!!")
print("=" * 92, flush=True)
run_real_quad_sel2_ct(13, 10, 269, [("(13,10) F_c1", "c1"), ("(13,10) F_c2", "c2"), ("(13,10) F_e1", "e1"), ("(13,10) F_f1", "f1")])
run_real_quad_sel2_ct(16,  1, 257, [("(16,1) F_e1", "e1"), ("(16,1) F_c1", "c1"), ("(16,1) F_c2", "c2")])
run_real_quad_sel2_ct(12, 11, 265, [("(12,11) F_e1", "e1"), ("(12,11) F_f2", "f2")])
run_real_quad_sel2_ct(15,  7, 274, [("(15,7) F_e1", "e1"), ("(15,7) F_d1", "d1"), ("(15,7) F_d2", "d2")])
