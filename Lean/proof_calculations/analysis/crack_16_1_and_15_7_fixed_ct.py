#!/usr/bin/env python3
"""
FIX find_pts_pi2_det (strip pi^2 first!) + find_pts_inert_det (full Hensel tree depth 5!)
AND IMMEDIATELY ATTACK:
  1. Fiber (16, 1) [S = 257] Cell 8 ((1,0), (255,0)): E_A^(255,0) [rk=4] & E_C^(255,0) [rk=5] -> IF EITHER DROPS <= 1, (16,1) IS 100% CLOSED!!
  2. Fiber (15, 7) [S = 274]: ALL open Q(i) cells with fixed p=2 & p=3 local point finders!
  3. Fiber (12, 11)[S = 265]: check the lowest-rank covers of open cells with fixed local point finders!
"""
import math, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_max_ostek_200_to_300 import exact_p3_pi2
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only
from deep_descent_d5_10_13 import gmul
from audit_series_41_to_65 import sqfree_gauss
from deep_audit_41_to_65 import sqfree_int
from attack_band300_deep_ct import GP_SYMP_QI, extract_F2_basis_Qi
import audit_series_101_to_200 as a200

Qi = QuadUFD(-1)

# Patch GP_SYMP_QI with pi^2-stripped find_pts_pi2_det and full-Hensel-tree find_pts_inert_det!
GP_FIXED_FUNCS = r"""
find_pts_pi2_det(nf, a0_in, a1_in, a2_in, r1, r2, pr, want) = {
  my(pi = Mod(1 + y, nf.pol), pts = List());
  my(e0 = nfeltval(nf, a0_in, pr)\2, e1 = nfeltval(nf, a1_in, pr)\2, e2 = nfeltval(nf, a2_in, pr)\2);
  my(a0 = a0_in / pi^(2*e0), a1 = a1_in / pi^(2*e1), a2 = a2_in / pi^(2*e2));
  if(is_sq_pi2(nf, a0*a1, pr, pi) && is_sq_pi2(nf, a0*a2, pr, pi),
    for(tr=1, 10,
      my(z0 = Mod(1, nf.pol) + pi^3*tr, w = pi^6*tr, x = a0*z0^2);
      my(z1 = sq_pi2(nf, (x + r1*w^2)/a1, pr, pi)); if(z1 == 0, next);
      my(z2 = sq_pi2(nf, (x + r2*w^2)/a2, pr, pi)); if(z2 == 0, next);
      forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [z0/pi^e0, s1*z1/pi^e1, s2*z2/pi^e2, w])));
      if(#pts >= want, return(Vec(pts)));
    );
  );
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

find_pts_inert_det(nf, a0_in, a1_in, a2_in, r1, r2, pr, want) = {
  my(p = pr.p, mod_k = nfmodprinit(nf, pr), pts = List());
  my(e0 = nfeltval(nf, a0_in, pr)\2, e1 = nfeltval(nf, a1_in, pr)\2, e2 = nfeltval(nf, a2_in, pr)\2);
  my(a0 = a0_in / p^(2*e0), a1 = a1_in / p^(2*e1), a2 = a2_in / p^(2*e2));
  if(is_sq_inert(nf, a0*a1, pr, p, mod_k) && is_sq_inert(nf, a0*a2, pr, p, mod_k),
    for(tr=1, 8,
      my(z0 = Mod(1, nf.pol) + p*tr, w = p^3*tr, x = a0*z0^2);
      my(z1 = sq_inert(nf, (x+r1*w^2)/a1, pr, p, mod_k)); if(z1 == 0, next);
      my(z2 = sq_inert(nf, (x+r2*w^2)/a2, pr, p, mod_k)); if(z2 == 0, next);
      forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [z0/p^e0, s1*z1/p^e1, s2*z2/p^e2, w])));
      if(#pts >= want, return(Vec(pts)));
    );
  );
  my(reps = List());
  for(a=0, p-1, for(b=0, p-1, listput(reps, Mod(a + b*y, nf.pol))));
  reps = Vec(reps);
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
        f1 = a1*(a0 + r1*p^2*t^2); f2 = a2*(a0 + r2*p^2*t^2);
        df1 = 2*p^2*a1*r1*t; df2 = 2*p^2*a2*r2*t;
        vc1 = 2 + nfeltval(nf, a1*r1, pr); vc2 = 2 + nfeltval(nf, a2*r2, pr);
      );
      if(is_sq_inert(nf, f1, pr, p, mod_k) && is_sq_inert(nf, f2, pr, p, mod_k),
        for(off=0, 6,
          my(tt = t + off*p^(dep+2), zz0 = if(sw==0, tt, Mod(1,nf.pol)), ww = if(sw==0, Mod(1,nf.pol), p*tt), xx = a0*zz0^2);
          my(z1 = sq_inert(nf, (xx+r1*ww^2)/a1, pr, p, mod_k)); if(z1 == 0, next);
          my(z2 = sq_inert(nf, (xx+r2*ww^2)/a2, pr, p, mod_k)); if(z2 == 0, next);
          forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [zz0/p^e0, s1*z1/p^e1, s2*z2/p^e2, ww])));
          if(#pts >= want, return(Vec(pts)));
        );
        if(#pts >= want, return(Vec(pts))); next;
      );
      my(dead = 0);
      if(!is_sq_inert(nf, f1, pr, p, mod_k) && f1 != 0,
        my(vf = nfeltval(nf, f1, pr), vdf = if(df1==0, 999, nfeltval(nf, df1, pr)));
        if(min(dep+vdf, 2*dep+vc1) >= vf + 1, dead = 1);
      );
      if(!dead && !is_sq_inert(nf, f2, pr, p, mod_k) && f2 != 0,
        my(vf = nfeltval(nf, f2, pr), vdf = if(df2==0, 999, nfeltval(nf, df2, pr)));
        if(min(dep+vdf, 2*dep+vc2) >= vf + 1, dead = 1);
      );
      if(dead || dep >= 4, next);
      my(pk = p^dep);
      for(ri=1, #reps, listput(st, [t + reps[ri]*pk, dep+1]));
    );
  );
  Vec(pts);
}
"""

def test_covers(items):
    calls = []
    for u, v, kind, d in items:
        r1, r2 = make_cover_model_only(u, v, kind, d)[:2]
        _, sel2, _, _ = full_2selmer_quad(Qi, r1, r2, f"({u},{v}) E_{kind}^{d}")
        tsel = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
        basis = extract_F2_basis_Qi(tsel, r1, r2)
        b_gp = "[" + ",".join(f"[[{b[0][0]},{b[0][1]}],[{b[1][0]},{b[1][1]}],[{b[2][0]},{b[2][1]}]]" for b in basis) + "]"
        calls.append(f'symp_rank_Qi("({u},{v}) E_{kind}^{d} (rk={len(basis)})", {r1[0]}, {r1[1]}, {r2[0]}, {r2[1]}, {b_gp});')
    gp = GP_SYMP_QI + "\n" + GP_FIXED_FUNCS + "\n{\n" + "\n".join(calls) + "\n}\nquit;\n"
    p = subprocess.run(["gp", "-q", "-s", "256M"], input=gp, text=True, capture_output=True, timeout=240)
    print(p.stdout.strip())
    if p.stderr.strip(): print("STDERR:", p.stderr[:300])

def main():
    t0 = time.time()
    print("=" * 92)
    print("CRACKING (16, 1) CELL 8 ((1,0), (255,0)) AND (15, 7) OPEN CELLS WITH FIXED p=2/p=3 HENSEL TREE!!")
    print("=" * 92, flush=True)
    # 1. (16, 1) Cell 8: E_D^(1,0), E_B^(255,0), E_C^(255,0), E_A^(255,0)!
    test_covers([
        (16, 1, "A", (255, 0)),
        (16, 1, "C", (255, 0)),
        (16, 1, "D", (1, 0)),
    ])
    # 2. (15, 7) ALL 4x4=16 cells summary + symplectic CT on lowest-rank covers!
    S = 274
    _, res = a200.audit_single_fiber((S, 15, 7, 274))
    d1s = [tuple(x) for x in res["d1_set"]]; d2s = [tuple(x) for x in res["d2_set"]]
    print(f"\n=== (15, 7) [S=274]: d1s={d1s}, d2s={d2s} ===", flush=True)
    cov_list = []
    seen = set()
    for d1 in d1s:
        for d2 in d2s:
            dA = sqfree_gauss(gmul(d1, d2))
            for knd, dd in [("D", d1), ("B", d2), ("C", d2), ("A", dA)]:
                if (knd, dd) in seen: continue
                seen.add((knd, dd))
                r1, r2 = make_cover_model_only(15, 7, knd, dd)[:2]
                _, sel2, _, _ = full_2selmer_quad(Qi, r1, r2, f"(15,7) E_{knd}^{dd}")
                tsel = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
                rk_t = int(round(math.log2(len(tsel)))) - 2
                print(f"  (15,7) E_{knd}^{dd}: TrueSel2 rk = {rk_t}", flush=True)
                if 2 <= rk_t <= 5:
                    cov_list.append((15, 7, knd, dd))
    if cov_list:
        print(f"\n  Running fixed Symplectic Q(i)-CT on {len(cov_list)} covers of (15, 7)...", flush=True)
        test_covers(cov_list)
    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
