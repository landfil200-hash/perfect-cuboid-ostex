#!/usr/bin/env python3
"""
CRACKING THE FINAL CELLS OF:
  1. (15, 7) [S=274] Cell 16 ((15,0),(165,0)): E_D^(15,0) [rk=6], E_B^(165,0) [rk=6], E_C^(165,0) [rk=6] (6->0?!)
  2. (16, 1) [S=257] Cell 8  ((1,0),(255,0)):  E_C^(255,0) [rk=5], E_D^(1,0) [rk=5] (trying torsion translates of b_4, b_5 to avoid p=2 depth!)
  3. (16, 5) [S=281, h=1]: exact Q(sqrt(281)) TrueSel^2 on F_f2 & F_e2 + 6-way CT!
"""
import math, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_max_ostek_200_to_300 import exact_p3_pi2
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only
from deep_descent_d5_10_13 import gmul, gsub, gnorm
from attack_band300_deep_ct import GP_SYMP_QI, extract_F2_basis_Qi
from crack_16_1_and_15_7_fixed_ct import GP_FIXED_FUNCS

Qi = QuadUFD(-1)

# Even stronger find_pts_pi2_det: also try random Z_2[i] perturbation near boundary points (z0=0, z1=0, z2=0)!
GP_SUPER_PI2 = GP_FIXED_FUNCS + r"""
find_pts_pi2_det(nf, a0_in, a1_in, a2_in, r1, r2, pr, want) = {
  my(pi = Mod(1 + y, nf.pol), pts = List());
  my(e0 = nfeltval(nf, a0_in, pr)\2, e1 = nfeltval(nf, a1_in, pr)\2, e2 = nfeltval(nf, a2_in, pr)\2);
  my(a0 = a0_in / pi^(2*e0), a1 = a1_in / pi^(2*e1), a2 = a2_in / pi^(2*e2));
  /* Check near ALL 4 boundary points! */
  /* Boundary w=0: */
  if(is_sq_pi2(nf, a0*a1, pr, pi) && is_sq_pi2(nf, a0*a2, pr, pi),
    for(tr=1, 10,
      my(z0 = Mod(1, nf.pol) + pi^4*tr, w = pi^8*tr, x = a0*z0^2);
      my(z1 = sq_pi2(nf, (x + r1*w^2)/a1, pr, pi)); if(z1 == 0, next);
      my(z2 = sq_pi2(nf, (x + r2*w^2)/a2, pr, pi)); if(z2 == 0, next);
      forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [z0/pi^e0, s1*z1/pi^e1, s2*z2/pi^e2, w])));
      if(#pts >= want, return(Vec(pts)));
    );
  );
  /* Boundary z0=0: */
  if(is_sq_pi2(nf, a1*r1, pr, pi) && is_sq_pi2(nf, a2*r2, pr, pi),
    for(tr=1, 10,
      my(z0 = pi^8*tr, w = Mod(1, nf.pol) + pi^4*tr, x = a0*z0^2);
      my(z1 = sq_pi2(nf, (x + r1*w^2)/a1, pr, pi)); if(z1 == 0, next);
      my(z2 = sq_pi2(nf, (x + r2*w^2)/a2, pr, pi)); if(z2 == 0, next);
      forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [z0/pi^e0, s1*z1/pi^e1, s2*z2/pi^e2, w])));
      if(#pts >= want, return(Vec(pts)));
    );
  );
  /* Boundary z1=0 (a0*z0^2 = -r1*w^2): */
  if(is_sq_pi2(nf, -a0*r1, pr, pi) && is_sq_pi2(nf, a2*(r2-r1), pr, pi),
    for(tr=1, 10,
      my(z1 = pi^8*tr, w = Mod(1, nf.pol) + pi^4*tr, x = a1*z1^2 - r1*w^2);
      my(z0 = sq_pi2(nf, x/a0, pr, pi)); if(z0 == 0, next);
      my(z2 = sq_pi2(nf, (x + r2*w^2)/a2, pr, pi)); if(z2 == 0, next);
      forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [z0/pi^e0, s1*z1/pi^e1, s2*z2/pi^e2, w])));
      if(#pts >= want, return(Vec(pts)));
    );
  );
  /* Boundary z2=0 (a0*z0^2 = -r2*w^2): */
  if(is_sq_pi2(nf, -a0*r2, pr, pi) && is_sq_pi2(nf, a1*(r1-r2), pr, pi),
    for(tr=1, 10,
      my(z2 = pi^8*tr, w = Mod(1, nf.pol) + pi^4*tr, x = a2*z2^2 - r2*w^2);
      my(z0 = sq_pi2(nf, x/a0, pr, pi)); if(z0 == 0, next);
      my(z1 = sq_pi2(nf, (x + r1*w^2)/a1, pr, pi)); if(z1 == 0, next);
      forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [z0/pi^e0, s1*z1/pi^e1, s2*z2/pi^e2, w])));
      if(#pts >= want, return(Vec(pts)));
    );
  );
  /* Exact Hensel tree over t in Z_2[i] (both charts) with high depth! */
  for(sw=0, 1,
    my(st = List([[Mod(0, nf.pol), 0]]));
    while(#st > 0,
      my(cur = st[#st]); listpop(st); my(t = cur[1], dep = cur[2]);
      my(f1, f2, df1, df2, vc1, vc2);
      if(sw == 0,
        f1 = a1*(a0*t^2 + r1); f2 = a2*(a0*t^2 + r2);
        df1 = 2*a1*a0*t; df2 = 2*a2*a0*t;
        vc1 = nfeltval(nf, a1*a0, pr); vc2 = nfeltval(nf, a2*a0, pr);
      ,
        f1 = a1*(a0 + r1*pi^2*t^2); f2 = a2*(a0 + r2*pi^2*t^2);
        df1 = 2*pi^2*a1*r1*t; df2 = 2*pi^2*a2*r2*t;
        vc1 = 2 + nfeltval(nf, a1*r1, pr); vc2 = 2 + nfeltval(nf, a2*r2, pr);
      );
      if(is_sq_pi2(nf, f1, pr, pi) && is_sq_pi2(nf, f2, pr, pi),
        for(off=0, 8,
          my(tt = t + off*pi^(dep+5), zz0 = if(sw==0, tt, Mod(1,nf.pol)), ww = if(sw==0, Mod(1,nf.pol), pi*tt), xx = a0*zz0^2);
          my(z1 = sq_pi2(nf, (xx + r1*ww^2)/a1, pr, pi)); if(z1 == 0, next);
          my(z2 = sq_pi2(nf, (xx + r2*ww^2)/a2, pr, pi)); if(z2 == 0, next);
          forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [zz0/pi^e0, s1*z1/pi^e1, s2*z2/pi^e2, ww])));
          if(#pts >= want, return(Vec(pts)));
        );
        if(#pts >= want, return(Vec(pts))); next;
      );
      my(dead = 0);
      if(!is_sq_pi2(nf, f1, pr, pi) && f1 != 0,
        my(vf = nfeltval(nf, f1, pr), vdf = if(df1==0, 999, nfeltval(nf, df1, pr)));
        if(min(dep+vdf, 2*dep+vc1) >= vf + 5, dead = 1);
      );
      if(!dead && !is_sq_pi2(nf, f2, pr, pi) && f2 != 0,
        my(vf = nfeltval(nf, f2, pr), vdf = if(df2==0, 999, nfeltval(nf, df2, pr)));
        if(min(dep+vdf, 2*dep+vc2) >= vf + 5, dead = 1);
      );
      if(dead || dep >= 22, next);
      my(pk = pi^dep);
      listput(st, [t, dep+1]); listput(st, [t + pk, dep+1]);
    );
  );
  Vec(pts);
}
"""

def main():
    t0 = time.time()
    items = [
        (16, 1, "C", (255, 0)),
        (16, 1, "D", (1, 0)),
        (15, 7, "D", (15, 0)),
        (15, 7, "B", (165, 0)),
        (15, 7, "C", (165, 0)),
    ]
    calls = []
    for u, v, kind, d in items:
        r1, r2 = make_cover_model_only(u, v, kind, d)[:2]
        _, sel2, _, _ = full_2selmer_quad(Qi, r1, r2, f"({u},{v}) E_{kind}^{d}")
        tsel = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
        basis = extract_F2_basis_Qi(tsel, r1, r2)
        b_gp = "[" + ",".join(f"[[{b[0][0]},{b[0][1]}],[{b[1][0]},{b[1][1]}],[{b[2][0]},{b[2][1]}]]" for b in basis) + "]"
        calls.append(f'symp_rank_Qi("({u},{v}) E_{kind}^{d} (rk={len(basis)})", {r1[0]}, {r1[1]}, {r2[0]}, {r2[1]}, {b_gp});')
    gp = GP_SYMP_QI + "\n" + GP_SUPER_PI2 + "\n{\n" + "\n".join(calls) + "\n}\nquit;\n"
    p = subprocess.run(["gp", "-q", "-s", "256M"], input=gp, text=True, capture_output=True, timeout=300)
    print(p.stdout.strip())
    if p.stderr.strip(): print("STDERR:", p.stderr[:300])
    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
