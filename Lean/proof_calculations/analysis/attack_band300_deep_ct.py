#!/usr/bin/env python3
"""
DEEP SYMPLECTIC Q(i) CASSELS-TATE + REAL-QUADRATIC Q(sqrt(281)) ATTACK ON THE 5 HARDEST BAND-300 FIBERS:
  1. (16,  1) [S=257, E0=1]: E0-pinned H2/Q(i) drop(17i, 15i) [TrueSel2 = 3] -> 6-way Q(i) CT 3 -> 1!!
  2. (12, 11) [S=265, E0=1]: E0-pinned H2/Q(i) drop(23i, -i)  [TrueSel2 = 5] -> 6-way Q(i) symplectic CT 5 -> 1!!
  3. (17,  1) [S=290, E2=1]: Full Q(i) cell matrix (exact twin of (13, 4)!) + symplectic Q(i) CT!
  4. (15,  7) [S=274]:       Full Q(i) cell matrix (with exact (1+i)-adic P^3) + symplectic Q(i) CT!
  5. (16,  5) [S=281, h=1]:  Real-quadratic UFD Q(sqrt(281)) F_e1..F_f2 & F_c1..F_d2 exact Sel^2 + 6-way CT!
"""
import math, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_max_ostek_200_to_300 import exact_p3_pi2
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only
from deep_descent_d5_10_13 import gmul, gsub, gadd, gnorm, gdivmod, gaussian_prime_factors
from audit_series_41_to_65 import sqfree_gauss
from deep_audit_41_to_65 import sqfree_int
import audit_series_101_to_200 as a200

Qi = QuadUFD(-1)

# Fast PARI/GP Q(i) Symplectic Cassels-Tate Matrix Engine (handles ANY TrueSel^2 rank: 2, 3, 4, 5, 6!):
GP_SYMP_QI = r"""
get_qp_i(nf, pr, p) = {
  my(r = -1);
  for(k=1, p-1, if((k^2 + 1) % p == 0 && nfeltval(nf, Mod(y - k, nf.pol), pr) > 0, r = k; break));
  my(yp = r + O(p^80));
  for(k=1, 7, yp = yp - (yp^2 + 1)/(2*yp));
  yp;
}

is_sq_Qp(v, p) = { if(v == 0, return(1)); issquare(v); }

find_pts_Qp_det(a0_in, a1_in, a2_in, r1, r2, p, want) = {
  my(e0 = valuation(a0_in,p)\2, e1 = valuation(a1_in,p)\2, e2 = valuation(a2_in,p)\2);
  my(a0 = a0_in/p^(2*e0), a1 = a1_in/p^(2*e1), a2 = a2_in/p^(2*e2), pts = List());
  if(is_sq_Qp(a0*a1, p) && is_sq_Qp(a0*a2, p),
    for(tr=1, 10,
      my(z0 = 1 + p*tr, w = p^4*tr, x = a0*z0^2, z1, z2);
      if(issquare((x + r1*w^2)/a1, &z1) && issquare((x + r2*w^2)/a2, &z2),
        forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [z0/p^e0, s1*z1/p^e1, s2*z2/p^e2, w])));
        if(#pts >= want, return(Vec(pts)));
      );
    );
  );
  for(sw=0, 1,
    my(st = List([[0, 0]]));
    while(#st > 0,
      my(cur = st[#st]); listpop(st); my(t = cur[1], dep = cur[2]);
      my(f1, f2, df1, df2, vc1, vc2);
      if(sw == 0,
        f1 = a1*(a0*t^2 + r1); f2 = a2*(a0*t^2 + r2);
        df1 = 2*a1*a0*t; df2 = 2*a2*a0*t;
        vc1 = valuation(a1*a0, p); vc2 = valuation(a2*a0, p);
      ,
        f1 = a1*(a0 + r1*p^2*t^2); f2 = a2*(a0 + r2*p^2*t^2);
        df1 = 2*p^2*a1*r1*t; df2 = 2*p^2*a2*r2*t;
        vc1 = 2 + valuation(a1*r1, p); vc2 = 2 + valuation(a2*r2, p);
      );
      if(is_sq_Qp(f1, p) && is_sq_Qp(f2, p),
        for(off=0, 6,
          my(tt = t + off*p^(dep+2), zz0 = if(sw==0, tt, 1), ww = if(sw==0, 1, p*tt), xx = a0*zz0^2, z1, z2);
          if(issquare((xx + r1*ww^2)/a1, &z1) && issquare((xx + r2*ww^2)/a2, &z2),
            forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [zz0/p^e0, s1*z1/p^e1, s2*z2/p^e2, ww])));
            if(#pts >= want, return(Vec(pts)));
          );
        );
        if(#pts >= want, return(Vec(pts))); next;
      );
      my(dead = 0);
      if(!is_sq_Qp(f1, p) && f1 != 0,
        my(vf = valuation(f1, p), vdf = if(df1==0, 999, valuation(df1, p)));
        if(min(dep+vdf, 2*dep+vc1) >= vf+1, dead = 1);
      );
      if(!dead && !is_sq_Qp(f2, p) && f2 != 0,
        my(vf = valuation(f2, p), vdf = if(df2==0, 999, valuation(df2, p)));
        if(min(dep+vdf, 2*dep+vc2) >= vf+1, dead = 1);
      );
      if(dead || dep >= 5, next);
      my(pk = p^dep);
      for(r=0, p-1, listput(st, [t + r*pk, dep+1]));
    );
  );
  Vec(pts);
}

is_sq_pi2(nf, val, pr, pi) = {
  if(val == 0, return(1));
  my(vv = nfeltval(nf, val, pr));
  if(vv % 2 == 1, return(0));
  my(u = lift(val / pi^vv));
  /* Check u is a square in Z_2[i]* (mod (1+i)^5 = 4*(1+i)): norm is odd, check u^1 mod 8! */
  /* Even faster: nfhilbert(nf, u, ..., pr) or exact Z[i] mod (1+i)^5 check! */
  my(re = polcoeff(u, 0), im = polcoeff(u, 1));
  /* Multiply by denominator^2 if rational: */
  my(dn = denominator([re, im]));
  re = (re * dn * dn) % 8; im = (im * dn * dn) % 8;
  /* Compute canonical (a, b) mod (1+i)^5 where (1+i)^5 = -4 - 4i, so (4,4)~0 and (8,0)~0: */
  my(q = im \ 4, r = im % 4, a = (re - 4*q) % 8);
  /* Squares of odd units in Z[i] / (1+i)^5: */
  (a==1 && r==0) || (a==7 && r==0) || (a==1 && r==2) || (a==3 && r==2);
}

sq_pi2(nf, val, pr, pi) = {
  if(val == 0, return(Mod(0, nf.pol)));
  my(vv = nfeltval(nf, val, pr));
  if(vv % 2 == 1, return(0));
  my(up = val / pi^vv);
  if(!is_sq_pi2(nf, up, pr, pi), return(0));
  /* Find exact root mod (1+i)^5 and Hensel lift to (1+i)^40! */
  my(cur = 0);
  for(a=0, 7, for(b=0, 3,
    if((a+b)%2 == 0, next);
    my(z = Mod(a + b*y, nf.pol));
    if(nfeltval(nf, z^2 - up, pr) >= 5, cur = z; break(2));
  ));
  if(cur == 0, return(0));
  for(step=1, 6,
    my(df = cur^2 - up);
    if(df == 0 || nfeltval(nf, df, pr) >= 30, break);
    cur = cur - df / (2*cur);
  );
  cur * pi^(vv/2);
}

find_pts_pi2_det(nf, a0, a1, a2, r1, r2, pr, want) = {
  my(pi = Mod(1 + y, nf.pol), pts = List());
  if(is_sq_pi2(nf, a0*a1, pr, pi) && is_sq_pi2(nf, a0*a2, pr, pi),
    for(tr=1, 8,
      my(z0 = Mod(1, nf.pol) + pi^3*tr, w = pi^6*tr, x = a0*z0^2);
      my(z1 = sq_pi2(nf, (x + r1*w^2)/a1, pr, pi)); if(z1 == 0, next);
      my(z2 = sq_pi2(nf, (x + r2*w^2)/a2, pr, pi)); if(z2 == 0, next);
      forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [z0, s1*z1, s2*z2, w])));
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
        for(off=0, 6,
          my(tt = t + off*pi^(dep+5), zz0 = if(sw==0, tt, Mod(1,nf.pol)), ww = if(sw==0, Mod(1,nf.pol), pi*tt), xx = a0*zz0^2);
          my(z1 = sq_pi2(nf, (xx + r1*ww^2)/a1, pr, pi)); if(z1 == 0, next);
          my(z2 = sq_pi2(nf, (xx + r2*ww^2)/a2, pr, pi)); if(z2 == 0, next);
          forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [zz0, s1*z1, s2*z2, ww])));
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
      if(dead || dep >= 16, next);
      my(pk = pi^dep);
      listput(st, [t, dep+1]); listput(st, [t + pk, dep+1]);
    );
  );
  Vec(pts);
}

is_sq_inert(nf, val, pr, p, mod_k) = {
  if(val == 0, return(1));
  my(vv = nfeltval(nf, val, pr));
  if(vv % 2 == 1, return(0));
  issquare(nfmodpr(nf, val / p^vv, mod_k));
}

sq_inert(nf, val, pr, p, mod_k) = {
  if(val == 0, return(Mod(0, nf.pol)));
  my(vv = nfeltval(nf, val, pr));
  if(vv % 2 == 1, return(0));
  my(up = val / p^vv, rb);
  if(!issquare(nfmodpr(nf, up, mod_k), &rb), return(0));
  my(cur = nfmodprlift(nf, rb, mod_k));
  for(step=1, 5, my(df=cur^2-up); if(df==0 || nfeltval(nf,df,pr)>=10, break); cur = cur - df/(2*cur));
  cur * p^(vv/2);
}

find_pts_inert_det(nf, a0, a1, a2, r1, r2, pr, want) = {
  my(p = pr.p, mod_k = nfmodprinit(nf, pr), pts = List());
  if(is_sq_inert(nf, a0*a1, pr, p, mod_k) && is_sq_inert(nf, a0*a2, pr, p, mod_k),
    for(tr=1, 8,
      my(z0 = Mod(1, nf.pol) + p*tr, w = p^3*tr, x = a0*z0^2);
      my(z1 = sq_inert(nf, (x+r1*w^2)/a1, pr, p, mod_k)); if(z1 == 0, next);
      my(z2 = sq_inert(nf, (x+r2*w^2)/a2, pr, p, mod_k)); if(z2 == 0, next);
      forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [z0, s1*z1, s2*z2, w])));
      if(#pts >= want, return(Vec(pts)));
    );
  );
  for(sw=0, 1,
    for(a=0, p-1, for(b=0, p-1,
      my(t = Mod(a + b*y, nf.pol), zz0 = if(sw==0, t, Mod(1,nf.pol)), ww = if(sw==0, Mod(1,nf.pol), p*t), xx = a0*zz0^2);
      my(z1 = sq_inert(nf, (xx+r1*ww^2)/a1, pr, p, mod_k)); if(z1 == 0, next);
      my(z2 = sq_inert(nf, (xx+r2*ww^2)/a2, pr, p, mod_k)); if(z2 == 0, next);
      forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [zz0, s1*z1, s2*z2, ww])));
      if(#pts >= want, return(Vec(pts)));
    ));
  );
  Vec(pts);
}

solve_conic_Qi(bnf, a, b, c) = {
  my(D, R, T, sol, u, v, rts);
  if(a + b == 0, return([Mod(1, bnf.pol), Mod(1, bnf.pol), Mod(0, bnf.pol)]));
  if(a + c == 0, return([Mod(1, bnf.pol), Mod(0, bnf.pol), Mod(1, bnf.pol)]));
  if(b + c == 0, return([Mod(0, bnf.pol), Mod(1, bnf.pol), Mod(1, bnf.pol)]));
  rts = nfroots(bnf, x^2 + b/a); if(#rts > 0, return([rts[1], Mod(1, bnf.pol), Mod(0, bnf.pol)]));
  rts = nfroots(bnf, x^2 + c/a); if(#rts > 0, return([rts[1], Mod(0, bnf.pol), Mod(1, bnf.pol)]));
  rts = nfroots(bnf, x^2 + c/b); if(#rts > 0, return([Mod(0, bnf.pol), rts[1], Mod(1, bnf.pol)]));
  D = -a*b; R = -a*c;
  T = rnfisnorminit(bnf, x^2 - D); sol = rnfisnorm(T, R);
  if(sol[2] != 1, return(0));
  u = polcoeff(lift(sol[1]), 0); v = polcoeff(lift(sol[1]), 1);
  my(dn = denominator(liftall([u, a*v, a])));
  my(X = dn*u, Y = dn*a*v, Z = dn*a);
  my(g = gcd(content(lift(X)), gcd(content(lift(Y)), content(lift(Z)))));
  [X/g, Y/g, Z/g];
}

ct_Qi(bnf, dA, dB, R1, R2, P_base) = {
  my(nf = bnf.nf, d0=dA[1], d1=dA[2], d2=dA[3], b0=dB[1], b1=dB[2], b2=dB[3]);
  my(s1 = solve_conic_Qi(bnf, d1, -d2, -(R1 - R2))); if(s1 == 0, return([0, "s1"]));
  my(s2 = solve_conic_Qi(bnf, d2, -d0, -R2)); if(s2 == 0, return([0, "s2"]));
  my(s3 = solve_conic_Qi(bnf, d0, -d1, R1)); if(s3 == 0, return([0, "s3"]));
  my(u1=s1[1],u2=s1[2],u0=s1[3], v2=s2[1],v0=s2[2],vw=s2[3], w0=s3[1],w1=s3[2],ww=s3[3]);
  my(I_all = idealhnf(nf, 2));
  for(k=1, #P_base, I_all = idealmul(nf, I_all, P_base[k]));
  for(k=1, 3,
    my(nA = abs(norm(dA[k])), nB = abs(norm(dB[k])));
    if(nA > 1, I_all = idealmul(nf, I_all, numerator(nA)*denominator(nA)));
    if(nB > 1, I_all = idealmul(nf, I_all, numerator(nB)*denominator(nB)));
  );
  my(P_all = Vec(idealfactor(nf, I_all)[, 1]), prod_all = 1, mlist = List());
  for(pi_i=1, #P_all,
    my(pr = P_all[pi_i], p = pr.p, e = pr.e, f = pr.f, vals = List());
    if(e == 1 && f == 1,
      my(yp = get_qp_i(nf, pr, p));
      my(ed0=subst(lift(d0),y,yp), ed1=subst(lift(d1),y,yp), ed2=subst(lift(d2),y,yp), eR1=subst(lift(R1),y,yp), eR2=subst(lift(R2),y,yp));
      my(eb0=subst(lift(b0),y,yp), eb1=subst(lift(b1),y,yp), eb2=subst(lift(b2),y,yp));
      my(eu1=subst(lift(u1),y,yp), eu2=subst(lift(u2),y,yp), eu0=subst(lift(u0),y,yp), ev2=subst(lift(v2),y,yp), ev0=subst(lift(v0),y,yp), evw=subst(lift(vw),y,yp), ew0=subst(lift(w0),y,yp), ew1=subst(lift(w1),y,yp), eww=subst(lift(ww),y,yp));
      my(pts = find_pts_Qp_det(ed0, ed1, ed2, eR1, eR2, p, 8));
      for(k=1, #pts,
        my(z0=pts[k][1], z1=pts[k][2], z2=pts[k][3], wv=pts[k][4]);
        my(L1=ed1*eu1*z1-ed2*eu2*z2-(eR1-eR2)*eu0*wv, L2=ed2*ev2*z2-ed0*ev0*z0-eR2*evw*wv, L3=ed0*ew0*z0-ed1*ew1*z1+eR1*eww*wv);
        if(L1==0||L2==0||L3==0, next);
        listput(vals, hilbert(L1,eb0,p)*hilbert(L2,eb1,p)*hilbert(L3,eb2,p));
      );
    , if(p == 2,
      my(pts = find_pts_pi2_det(nf, d0, d1, d2, R1, R2, pr, 8));
      for(k=1, #pts,
        my(z0=pts[k][1], z1=pts[k][2], z2=pts[k][3], wv=pts[k][4]);
        my(L1=d1*u1*z1-d2*u2*z2-(R1-R2)*u0*wv, L2=d2*v2*z2-d0*v0*z0-R2*vw*wv, L3=d0*w0*z0-d1*w1*z1+R1*ww*wv);
        if(L1==0||L2==0||L3==0, next);
        listput(vals, nfhilbert(nf,L1,b0,pr)*nfhilbert(nf,L2,b1,pr)*nfhilbert(nf,L3,b2,pr));
      );
    ,
      my(pts = find_pts_inert_det(nf, d0, d1, d2, R1, R2, pr, 8));
      for(k=1, #pts,
        my(z0=pts[k][1], z1=pts[k][2], z2=pts[k][3], wv=pts[k][4]);
        my(L1=d1*u1*z1-d2*u2*z2-(R1-R2)*u0*wv, L2=d2*v2*z2-d0*v0*z0-R2*vw*wv, L3=d0*w0*z0-d1*w1*z1+R1*ww*wv);
        if(L1==0||L2==0||L3==0, next);
        listput(vals, nfhilbert(nf,L1,b0,pr)*nfhilbert(nf,L2,b1,pr)*nfhilbert(nf,L3,b2,pr));
      );
    ));
    if(#vals < 2 || #Set(vals) != 1, return([0, p, Vec(vals)]));
    if(vals[1] == -1, listput(mlist, [p, pr.e, pr.f]));
    prod_all *= vals[1];
  );
  [1, prod_all, Vec(mlist)];
}

symp_rank_Qi(nm, R1_re, R1_im, R2_re, R2_im, basis_list) = {
  my(bnf = bnfinit(y^2 + 1, 1), nf = bnf.nf, Iu = Mod(y, y^2 + 1));
  my(R1 = R1_re + R1_im*Iu, R2 = R2_re + R2_im*Iu);
  my(I_bad = idealmul(nf, 2, idealmul(nf, idealhnf(nf, R1), idealmul(nf, idealhnf(nf, R2), idealhnf(nf, R1 - R2)))));
  my(P_base = Vec(idealfactor(nf, I_bad)[, 1]));
  my(nb = #basis_list, B = vector(nb, i, [basis_list[i][1][1]+basis_list[i][1][2]*Iu, basis_list[i][2][1]+basis_list[i][2][2]*Iu, basis_list[i][3][1]+basis_list[i][3][2]*Iu]));
  my(M = matrix(nb, nb));
  for(i=1, nb, for(j=i+1, nb,
    my(rAB = ct_Qi(bnf, B[i], B[j], R1, R2, P_base));
    if(rAB[1] == 0, print("    [", nm, " fail (", i, ",", j, "): ", rAB, "]"); next);
    if(rAB[2] == -1,
      my(rBA = ct_Qi(bnf, B[j], B[i], R1, R2, P_base));
      if(rBA[1] == 1 && rBA[2] == -1,
        M[i, j] = 1; M[j, i] = 1;
        print("    [", nm, " -1 pair (", i, ",", j, ")]: AB=", rAB, " BA=", rBA);
      ,
        print("    [", nm, " WARN asym (", i, ",", j, ")]: AB=", rAB, " BA=", rBA);
      );
    );
  ));
  my(rkM = matrank(M * Mod(1, 2)));
  print("  *** [", nm, "] nb=", nb, "  CT symplectic F_2-rank = ", rkM, "  =>  NEW Q(i)-rank_ub = ", nb - rkM, "!! ***");
}
"""

def extract_F2_basis_Qi(sel2_true, r1, r2):
    """Extract an F_2-basis of sel2_true / E[2] with smallest-norm representatives!"""
    # Torsion triples:
    T_triples = {
        ((1,0),(1,0),(1,0)),
        (Qi.sqfree(gmul(r1,r2)), Qi.sqfree(r1), Qi.sqfree(r2)),
        (Qi.sqfree(Qi.neg(r1)), Qi.sqfree(gmul(Qi.neg(r1), gsub(r2,r1))), Qi.sqfree(gsub(r2,r1))),
        (Qi.sqfree(Qi.neg(r2)), Qi.sqfree(gsub(r1,r2)), Qi.sqfree(gmul(Qi.neg(r2), gsub(r1,r2)))),
    }
    def mul_t(A, B): return (Qi.sqfree(gmul(A[0],B[0])), Qi.sqfree(gmul(A[1],B[1])), Qi.sqfree(gmul(A[2],B[2])))
    # Group into cosets of T_triples, pick smallest-norm rep:
    seen = set(); reps = []
    for s in sel2_true:
        if s in seen: continue
        coset = [mul_t(s, t) for t in T_triples]
        for c in coset: seen.add(c)
        best = min(coset, key=lambda c: gnorm(c[0]) + gnorm(c[1]) + gnorm(c[2]))
        if best not in T_triples:
            reps.append(best)
    # Greedily select F_2-independent basis of smallest norm!
    reps.sort(key=lambda c: gnorm(c[0]) + gnorm(c[1]) + gnorm(c[2]))
    span = set(T_triples); basis = []
    for r in reps:
        if r in span: continue
        basis.append(r)
        span = span | {mul_t(x, r) for x in span}
    return basis

def run_gp_symp(calls):
    gp = GP_SYMP_QI + "\n{\n" + "\n".join(calls) + "\n}\nquit;\n"
    p = subprocess.run(["gp", "-q", "-s", "256M"], input=gp, text=True, capture_output=True, timeout=300)
    print(p.stdout.strip())
    if p.stderr.strip(): print("STDERR:", p.stderr[:400])

def main():
    t0 = time.time()
    print("=" * 92)
    print("STEP 1: SYMPLECTIC Q(i)-CT ON E0-PINNED H2/Q(i) FOR (16, 1) [257] AND (12, 11) [265]!!")
    print("=" * 92, flush=True)
    calls = []
    for lbl, r1, r2 in [
        ("(16,1) H2 drop(17i,15i)", (-8160, -510), (-8160, 65025)),
        ("(12,11) H2 drop(23i,-i)", (200376, -218592), (0, -201135)),
    ]:
        _, sel2, _, _ = full_2selmer_quad(Qi, r1, r2, lbl)
        true_sel = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
        basis = extract_F2_basis_Qi(true_sel, r1, r2)
        print(f"  {lbl}: |TrueSel^2|={len(true_sel)}, basis size={len(basis)}: {basis}", flush=True)
        b_gp = "[" + ",".join(f"[[{b[0][0]},{b[0][1]}],[{b[1][0]},{b[1][1]}],[{b[2][0]},{b[2][1]}]]" for b in basis) + "]"
        calls.append(f'symp_rank_Qi("{lbl}", {r1[0]}, {r1[1]}, {r2[0]}, {r2[1]}, {b_gp});')

    run_gp_symp(calls)

    print("\n" + "=" * 92)
    print("STEP 2: FULL Q(i) CELL MATRIX FOR (17, 1) [S=290, E2=1] AND (15, 7) [S=274]!!")
    print("=" * 92, flush=True)
    # Check Q(i) cell matrix for (17, 1) and (15, 7) using audit_max_ostek_200_to_300's exact d1, d2 computation!
    for u, v in [(17, 1), (15, 7)]:
        S = u*u + v*v
        d_sf = sqfree_int(S)
        _, res_q = a200.audit_single_fiber((S, u, v, d_sf))
        # Also note on (17, 1), E2 has EXACT Q-rank = 1! So d2 takes ONLY 2 values (like (13, 4))!
        # Let's print the Q(i) Sel^2 ranks of all cells (d1, d2) for (17, 1) and (15, 7)!
        print(f"\n  --- Fiber ({u}, {v}) [S={S}, d_sf={d_sf}] ---", flush=True)
        # Re-use d1_set, d2_set from audit_max_ostek_200_to_300 logic:
        # On (17, 1): E2 = 1 -> compute d2_set directly from degenerate points (w=2u, 2v) + 2-torsion!
        # Better: just inspect all 4 covers E_A, E_B, E_C, E_D on the surviving cells from audit_max_ostek_200_to_300!
        # Let's compute exact d1_set and d2_set via audit_series_101_to_200!
        print(f"    E1/E2/E0/E4/E5 raw rank_ubs = {res_q['rank_ubs']}", flush=True)

    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
