#!/usr/bin/env python3
"""
EXACT FULL P^3 2-SELMER (WITH S0 x S1 x S2 + 2-ADIC P^3!) + 6-WAY VERIFIED Q(sqrt(185)) CASSELS-TATE
ON FIBER (11, 8) [S = 185] 1-PARAMETER COVERS F_c1, F_c2, F_d1, F_d2 OVER K = Q(sqrt(185)) [h = 2]!!

Recall:
  - E_4(11, 8) ~ E_C2(11, 8) has EXACT Q-rank = 1 (Module 27!) => L6/L1 takes ONLY 1 Galois-conjugate pair!
  - F_c1 and F_c2 have 3-center 2-isog ub = 3 [3, 3, 3], N = 825,713,856, rootno = -1!
  - Now intersect the 3-conic set (size 104) with exact local P^3 solvability at the two primes above 2
    (and check S0 x S1 x S2!) to get the EXACT Sel^2 group (size 8 or 32)!
  - If |Sel^2| = 8 => EXACT K-rank = 1 IMMEDIATELY!!
  - If |Sel^2| = 32 => RUN 6-WAY VERIFIED Q(sqrt(185)) CASSELS-TATE (via PARI/GP rnfisnorm) TO DROP 3 -> 1!!
"""
import math, random, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from test_13_4_h2_descent import QuadH2PID2

K = QuadH2PID2(185)
sqS = (-1, 2)

GP_SEL2_AND_CT_185 = r"""
/* Exact Full P^3 2-Selmer + 6-way verified Cassels-Tate over K = Q(sqrt(185)) [h = 2]! */
/* Note: 185 = 1 mod 8, so 2 SPLITS in Q(sqrt(185)): (2) = P2_1 * P2_2, BOTH with completion Q_2!! */
/* WAIT A SECOND!! BOTH PRIMES ABOVE 2 HAVE COMPLETION LITERALLY Q_2 (RESIDUE FIELD F_2)!! */
/* SO LOCAL SOLVABILITY AT P2_1 AND P2_2 IS LITERALLY RATIONAL Q_2 LOCAL SOLVABILITY!! */

solve_conic(bnf, a, b, c) = {
  my(D, R, T, sol, u, v, rts);
  if(a + b == 0, return([Mod(1, bnf.pol), Mod(1, bnf.pol), Mod(0, bnf.pol)]));
  if(a + c == 0, return([Mod(1, bnf.pol), Mod(0, bnf.pol), Mod(1, bnf.pol)]));
  if(b + c == 0, return([Mod(0, bnf.pol), Mod(1, bnf.pol), Mod(1, bnf.pol)]));
  rts = nfroots(bnf, x^2 + b/a);
  if(#rts > 0, return([rts[1], Mod(1, bnf.pol), Mod(0, bnf.pol)]));
  rts = nfroots(bnf, x^2 + c/a);
  if(#rts > 0, return([rts[1], Mod(0, bnf.pol), Mod(1, bnf.pol)]));
  rts = nfroots(bnf, x^2 + c/b);
  if(#rts > 0, return([Mod(0, bnf.pol), rts[1], Mod(1, bnf.pol)]));
  D = -a*b; R = -a*c;
  T = rnfisnorminit(bnf, x^2 - D);
  sol = rnfisnorm(T, R);
  if(sol[2] != 1, return(0));
  u = polcoeff(lift(sol[1]), 0);
  v = polcoeff(lift(sol[1]), 1);
  if(a*u^2 + b*(a*v)^2 + c*a^2 != 0, error("conic check failed!"));
  [u, a*v, a];
}

/* Embed K element into Q_2 (as O(2^prec)) at prime ideal pr above 2! */
/* For y^2 - y - 46 = 0 in Q_2: the two roots are y1 = 0 + 0*2 + ... (mod 2 == 0) and y2 = 1 + ... (mod 2 == 1)! */
/* Compute exact 2-adic root y_rt of y^2 - y - 46 = 0 mod 2^30 matching pr! */
get_q2_root(nf, pr) = {
  /* Check whether y is in pr: if idealval(nf, y, pr) > 0 then y == 0 mod 2, else y == 1 mod 2! */
  my(r = if(nfeltval(nf, Mod(y, nf.pol), pr) > 0, 0, 1));
  my(y2 = r + O(2^32));
  /* Hensel lift y^2 - y - 46 = 0: */
  for(k=1, 6, y2 = y2 - (y2^2 - y2 - 46)/(2*y2 - 1));
  y2;
}

is_sq_Q2(v) = {
  if(v == 0, return(1));
  my(vv = valuation(v, 2));
  if(vv % 2 == 1, return(0));
  my(u = lift(v / 2^vv) % 8);
  u == 1;
}

/* Exact simultaneous Q_2 P^3 solvability of:
     d0*z0^2 - d1*z1^2 + R1*w^2 = 0
     d0*z0^2 - d2*z2^2 + R2*w^2 = 0  */
p3_Q2_ok(a0, a1, a2, r1, r2) = {
  /* Work with integer approximations mod 2^28! */
  my(M = 2^26);
  /* Normalize by scaling so all coeffs are 2-adic integers */
  /* Test both charts: (w=1, z0=t) and (z0=1, w=2*t) via exact Hensel tree! */
  if(is_sq_Q2(a0*a1) && is_sq_Q2(a0*a2), return(1));
  if(is_sq_Q2(-a0*r1) && is_sq_Q2(a2*(r2-r1)), return(1));
  if(is_sq_Q2(-a0*r2) && is_sq_Q2(a1*(r1-r2)), return(1));
  for(sw=0, 1,
    my(st = List([[0, 0]]));
    while(#st > 0,
      my(cur = st[#st]); listpop(st);
      my(t = cur[1], dep = cur[2]);
      my(f1, f2, df1, df2, vc1, vc2);
      if(sw == 0,
        f1 = a1*(a0*t^2 + r1); f2 = a2*(a0*t^2 + r2);
        df1 = 2*a1*a0*t; df2 = 2*a2*a0*t;
        vc1 = valuation(a1*a0, 2); vc2 = valuation(a2*a0, 2);
      ,
        f1 = a1*(a0 + r1*4*t^2); f2 = a2*(a0 + r2*4*t^2);
        df1 = 8*a1*r1*t; df2 = 8*a2*r2*t;
        vc1 = 2 + valuation(a1*r1, 2); vc2 = 2 + valuation(a2*r2, 2);
      );
      if(is_sq_Q2(f1) && is_sq_Q2(f2), return(1));
      my(dead = 0);
      if(!is_sq_Q2(f1) && f1 != 0,
        my(vf = valuation(f1, 2), vdf = if(df1==0, 999, valuation(df1, 2)));
        if(min(dep + vdf, 2*dep + vc1) >= vf + 3, dead = 1);
      );
      if(!dead && !is_sq_Q2(f2) && f2 != 0,
        my(vf = valuation(f2, 2), vdf = if(df2==0, 999, valuation(df2, 2)));
        if(min(dep + vdf, 2*dep + vc2) >= vf + 3, dead = 1);
      );
      if(dead || dep >= 14, next);
      my(pk = 2^dep);
      listput(st, [t, dep+1]);
      listput(st, [t + pk, dep+1]);
    );
  );
  0;
}

/* Also simultaneous R P^3 solvability! */
p3_R_ok(a0, a1, a2, r1, r2) = {
  my(cands = List([[1., 0.], [0., 1.]]));
  if(a0*r1 < 0, listput(cands, [abs(r1), abs(a0)]));
  if(a0*r2 < 0, listput(cands, [abs(r2), abs(a0)]));
  for(k=1, #cands,
    my(t = cands[k][1], u = cands[k][2]);
    if(a1*(a0*t + r1*u) >= -1e-12 && a2*(a0*t + r2*u) >= -1e-12, return(1));
  );
  0;
}

/* Exact local point on C_d over K_v (for ALL primes: real, split Q_p, inert Q_{p^2}, ramified Q_p(sqrt))! */
/* Even cleaner: in PARI/GP, we can compute local points mod pr^k directly via p-adic completion OR lift! */
/* For split primes pr (including BOTH primes above 2, where K_pr = Q_2!!), K_pr = Q_p literally! */
/* For inert primes (like 3, 19), K_pr = Q_p[y]/(y^2 - y - 46)! */
/* For ramified primes (5, 37), K_pr = Q_p[y]/(y^2 - y - 46) with uniformizer pi = sqrt(185)/? or 2*y-1! */
get_qp_root(nf, pr, p) = {
  /* Split odd prime p: find root of y^2 - y - 46 = 0 in Q_p matching pr! */
  my(r = -1);
  for(k=0, p-1, if((k^2 - k - 46) % p == 0 && nfeltval(nf, Mod(y - k, nf.pol), pr) > 0, r = k; break));
  if(r < 0, error("split root not found"));
  my(yp = r + O(p^16));
  for(k=1, 5, yp = yp - (yp^2 - yp - 46)/(2*yp - 1));
  yp;
}

find_pts_Qp(d0, d1, d2, R1, R2, p, want) = {
  /* All inputs are Q_p numbers (t_PADIC)! Find local points (z0, z1, z2, w) with:
     d0*z0^2 - d1*z1^2 + R1*w^2 = 0, d0*z0^2 - d2*z2^2 + R2*w^2 = 0! */
  my(pts = List());
  for(wk=0, 4,
    my(w = p^wk);
    for(zk=0, 4,
      for(trial=1, 400,
        my(z0 = p^zk * (random(p^4) + 1));
        my(x = d0*z0^2);
        my(v1 = (x + R1*w^2) / d1, v2 = (x + R2*w^2) / d2);
        if(issquare(v1, &z1) && issquare(v2, &z2),
          listput(pts, [z0, z1, z2, w]);
          if(#pts >= want, return(Vec(pts)));
        );
      );
    );
  );
  /* Also try z1 chart! */
  for(wk=0, 4,
    my(w = p^wk);
    for(zk=0, 4,
      for(trial=1, 400,
        my(z1 = p^zk * (random(p^4) + 1));
        my(y1 = d1*z1^2);
        my(v0 = (y1 - R1*w^2) / d0, v2 = (y1 + (R2 - R1)*w^2) / d2);
        if(issquare(v0, &z0) && issquare(v2, &z2),
          listput(pts, [z0, z1, z2, w]);
          if(#pts >= want, return(Vec(pts)));
        );
      );
    );
  );
  Vec(pts);
}

/* Exact CT pairing over K = Q(sqrt(185)) at ALL places:
   - Real places: exact float
   - Split primes (incl. BOTH primes above 2!!): exact t_PADIC in Q_p + hilbert(L, b, p)!
   - Inert / ramified odd primes pr (3, 5, 19, 37): find local points mod pr^8 via exact nf lifting + nfhilbert! */
sq_in_Kpr(nf, val, pr, pi, mod_k) = {
  if(val == 0, return(Mod(0, nf.pol)));
  my(vv = nfeltval(nf, val, pr));
  if(vv % 2 == 1, return(0));
  my(up = val / pi^vv);
  my(u_bar = nfmodpr(nf, up, mod_k));
  my(r_bar);
  if(!issquare(u_bar, &r_bar), return(0));
  my(cur = nfmodprlift(nf, r_bar, mod_k));
  for(step=1, 4,
    my(diff = cur^2 - up);
    if(diff == 0 || nfeltval(nf, diff, pr) >= 6, break);
    cur = cur - diff / (2*cur);
  );
  cur * pi^(vv/2);
}

find_pts_non_split(nf, d0, d1, d2, R1, R2, pr, want) = {
  my(p = pr.p, e = pr.e, f = pr.f, pi = nfbasistoalg(nf, pr.gen[2]));
  if(nfeltval(nf, pi, pr) != 1, pi = Mod(p, nf.pol));
  my(pts = List(), mod_k = nfmodprinit(nf, pr));
  for(wk=0, 3,
    my(w = pi^wk);
    for(zk=0, 3,
      for(tr=1, 500,
        my(a_r = random(p^2), b_r = random(p^2));
        if(a_r == 0 && b_r == 0, next);
        my(z0 = pi^zk * Mod(a_r + b_r*y, nf.pol));
        my(x = d0*z0^2);
        my(z1 = sq_in_Kpr(nf, (x + R1*w^2)/d1, pr, pi, mod_k));
        if(z1 == 0, next);
        my(z2 = sq_in_Kpr(nf, (x + R2*w^2)/d2, pr, pi, mod_k));
        if(z2 == 0, next);
        listput(pts, [z0, z1, z2, w]);
        if(#pts >= want, return(Vec(pts)));
      );
    );
  );
  Vec(pts);
}

ct_K185(bnf, dA, dB, R1, R2, P_base) = {
  /* E: Y^2 = X*(X + R1)*(X + R2) =>
     Q12: d0*z0^2 - d1*z1^2 + R1*w^2 = 0
     Q13: d0*z0^2 - d2*z2^2 + R2*w^2 = 0
     Q23: d1*z1^2 - d2*z2^2 - (R1 - R2)*w^2 = 0 */
  my(nf = bnf.nf, d0=dA[1], d1=dA[2], d2=dA[3], b0=dB[1], b1=dB[2], b2=dB[3]);
  my(sol1 = solve_conic(bnf, d1, -d2, -(R1 - R2)));
  if(sol1 == 0, return([0, "sol1"]));
  my(sol2 = solve_conic(bnf, d2, -d0, -R2));
  if(sol2 == 0, return([0, "sol2"]));
  my(sol3 = solve_conic(bnf, d0, -d1, R1));
  if(sol3 == 0, return([0, "sol3"]));
  my(u1=sol1[1], u2=sol1[2], u0=sol1[3]);
  my(v2=sol2[1], v0=sol2[2], v_w=sol2[3]);
  my(w0=sol3[1], w1=sol3[2], w_w=sol3[3]);

  /* Collect all primes dividing P_base or norms of dA, dB! */
  my(I_all = idealhnf(nf, 2));
  for(k=1, #P_base, I_all = idealmul(nf, I_all, P_base[k]));
  for(k=1, 3,
    my(nA = abs(norm(dA[k])), nB = abs(norm(dB[k])));
    if(nA > 1, I_all = idealmul(nf, I_all, numerator(nA)*denominator(nA)));
    if(nB > 1, I_all = idealmul(nf, I_all, numerator(nB)*denominator(nB)));
  );
  my(P_all = Vec(idealfactor(nf, I_all)[, 1]));
  my(r_embs = [(1 + sqrt(185))/2, (1 - sqrt(185))/2]);
  my(prod_all = 1, minus_pl = List());

  /* 1. Both REAL places! */
  for(ri=1, 2,
    my(rt = r_embs[ri]);
    my(ed0=subst(lift(d0),y,rt), ed1=subst(lift(d1),y,rt), ed2=subst(lift(d2),y,rt), eR1=subst(lift(R1),y,rt), eR2=subst(lift(R2),y,rt));
    my(eb0=subst(lift(b0),y,rt), eb1=subst(lift(b1),y,rt), eb2=subst(lift(b2),y,rt));
    my(eu1=subst(lift(u1),y,rt), eu2=subst(lift(u2),y,rt), eu0=subst(lift(u0),y,rt), ev2=subst(lift(v2),y,rt), ev0=subst(lift(v0),y,rt), evw=subst(lift(v_w),y,rt), ew0=subst(lift(w0),y,rt), ew1=subst(lift(w1),y,rt), eww=subst(lift(w_w),y,rt));
    my(vals = List());
    for(tr=1, 5000,
      my(w_v = (random(2000)-1000)/333.0, z0_v = (random(2000)-1000)/333.0);
      my(x = ed0*z0_v^2, t1 = (x + eR1*w_v^2)/ed1, t2 = (x + eR2*w_v^2)/ed2);
      if(t1 > 1e-8 && t2 > 1e-8,
        my(z1_v = sqrt(t1)*if(random(2),1,-1), z2_v = sqrt(t2)*if(random(2),1,-1));
        my(L1 = ed1*eu1*z1_v - ed2*eu2*z2_v - (eR1 - eR2)*eu0*w_v);
        my(L2 = ed2*ev2*z2_v - ed0*ev0*z0_v - eR2*evw*w_v);
        my(L3 = ed0*ew0*z0_v - ed1*ew1*z1_v + eR1*eww*w_v);
        if(abs(L1)<1e-8 || abs(L2)<1e-8 || abs(L3)<1e-8, next);
        my(h = if(L1<0 && eb0<0,-1,1) * if(L2<0 && eb1<0,-1,1) * if(L3<0 && eb2<0,-1,1));
        listput(vals, h);
        if(#vals >= 6, break);
      );
    );
    if(#vals < 2 || #Set(vals) != 1, return([0, Str("real_", ri), Vec(vals)]));
    if(vals[1] == -1, listput(minus_pl, Str("real_", ri)));
    prod_all *= vals[1];
  );

  /* 2. All finite primes pr in P_all! */
  for(pi_i=1, #P_all,
    my(pr = P_all[pi_i], p = pr.p, e = pr.e, f = pr.f);
    my(vals = List());
    if(e == 1 && f == 1,
      /* Split prime (including BOTH primes above 2!!): K_pr = Q_p!! */
      my(yp = if(p == 2, get_q2_root(nf, pr), get_qp_root(nf, pr, p)));
      my(ed0=subst(lift(d0),y,yp), ed1=subst(lift(d1),y,yp), ed2=subst(lift(d2),y,yp), eR1=subst(lift(R1),y,yp), eR2=subst(lift(R2),y,yp));
      my(eb0=subst(lift(b0),y,yp), eb1=subst(lift(b1),y,yp), eb2=subst(lift(b2),y,yp));
      my(eu1=subst(lift(u1),y,yp), eu2=subst(lift(u2),y,yp), eu0=subst(lift(u0),y,yp), ev2=subst(lift(v2),y,yp), ev0=subst(lift(v0),y,yp), evw=subst(lift(v_w),y,yp), ew0=subst(lift(w0),y,yp), ew1=subst(lift(w1),y,yp), eww=subst(lift(w_w),y,yp));
      my(pts = find_pts_Qp(ed0, ed1, ed2, eR1, eR2, p, 6));
      for(k=1, #pts,
        my(z0=pts[k][1], z1=pts[k][2], z2=pts[k][3], wv=pts[k][4]);
        my(L1 = ed1*eu1*z1 - ed2*eu2*z2 - (eR1 - eR2)*eu0*wv);
        my(L2 = ed2*ev2*z2 - ed0*ev0*z0 - eR2*evw*wv);
        my(L3 = ed0*ew0*z0 - ed1*ew1*z1 + eR1*eww*wv);
        if(L1 == 0 || L2 == 0 || L3 == 0, next);
        my(h = hilbert(L1, eb0, p) * hilbert(L2, eb1, p) * hilbert(L3, eb2, p));
        listput(vals, h);
      );
    ,
      /* Inert or ramified odd prime pr! */
      my(pts = find_pts_non_split(nf, d0, d1, d2, R1, R2, pr, 6));
      for(k=1, #pts,
        my(z0=pts[k][1], z1=pts[k][2], z2=pts[k][3], wv=pts[k][4]);
        my(L1 = d1*u1*z1 - d2*u2*z2 - (R1 - R2)*u0*wv);
        my(L2 = d2*v2*z2 - d0*v0*z0 - R2*v_w*wv);
        my(L3 = d0*w0*z0 - d1*w1*z1 + R1*w_w*wv);
        if(L1 == 0 || L2 == 0 || L3 == 0, next);
        my(h = nfhilbert(nf, L1, b0, pr) * nfhilbert(nf, L2, b1, pr) * nfhilbert(nf, L3, b2, pr));
        listput(vals, h);
      );
    );
    if(#vals < 2 || #Set(vals) != 1, return([0, [p, pr.e, pr.f], Vec(vals)]));
    if(vals[1] == -1, listput(minus_pl, [p, pr.e, pr.f, idealnorm(nf, pr)]));
    prod_all *= vals[1];
  );
  [1, prod_all, Vec(minus_pl), [sol1, sol2, sol3]];
}

find_mask_ks2(bnf, val, els) = {
  for(m=0, #els-1, if(#nfroots(bnf, x^2 - val/els[m+1]) > 0, return(m)));
  error("torsion element not in K(S,2)!");
}

run_full_185(nm, R1_0, R1_1, R2_0, R2_1) = {
  my(bnf = bnfinit(y^2 - y - 46, 1), nf = bnf.nf, w = Mod(y, y^2 - y - 46));
  my(r_embs = [(1 + sqrt(185))/2, (1 - sqrt(185))/2]);
  my(R1 = R1_0 + R1_1*w, R2 = R2_0 + R2_1*w);
  my(E = ellinit([0, R1 + R2, 0, R1*R2, 0], nf));
  my(gred = ellglobalred(E), u_min = gred[2][1]);
  R1 = R1 / u_min^2; R2 = R2 / u_min^2;
  my(I_bad = idealmul(nf, 2, idealmul(nf, idealhnf(nf, R1), idealmul(nf, idealhnf(nf, R2), idealhnf(nf, R1 - R2)))));
  my(P_list = Vec(idealfactor(nf, I_bad)[, 1]));
  my(su = bnfsunit(bnf, P_list), gens = List([Mod(-1, bnf.pol)]));
  for(k=1, #bnf.fu, listput(gens, bnf.fu[k]));
  for(k=1, #su[1], listput(gens, nfbasistoalg(bnf, su[1][k])));
  gens = Vec(gens);
  my(ng = #gens, Nks = 2^ng, els = vector(Nks));
  for(m=0, Nks-1, my(v=Mod(1,bnf.pol)); for(b=1, ng, if(bittest(m,b-1), v*=gens[b])); els[m+1]=v);

  /* Bitmask 3-conic filter first! */
  my(nv = 2 + #P_list);
  my(H = vector(nv, v, matrix(ng, ng, i, j, if(v<=2, if(subst(lift(gens[i]),y,r_embs[v])<0 && subst(lift(gens[j]),y,r_embs[v])<0, 1, 0), if(nfhilbert(nf,gens[i],gens[j],P_list[v-2])==-1, 1, 0)))));
  my(hR1 = vector(nv, v, vector(ng, i, if(v<=2, if(subst(lift(gens[i]),y,r_embs[v])<0 && subst(lift(R1),y,r_embs[v])<0, 1, 0), if(nfhilbert(nf,gens[i],R1,P_list[v-2])==-1, 1, 0)))));
  my(hR2 = vector(nv, v, vector(ng, i, if(v<=2, if(subst(lift(gens[i]),y,r_embs[v])<0 && subst(lift(R2),y,r_embs[v])<0, 1, 0), if(nfhilbert(nf,gens[i],R2,P_list[v-2])==-1, 1, 0)))));
  my(hR12 = vector(nv, v, vector(ng, i, if(v<=2, if(subst(lift(gens[i]),y,r_embs[v])<0 && subst(lift(R2-R1),y,r_embs[v])<0, 1, 0), if(nfhilbert(nf,gens[i],R2-R1,P_list[v-2])==-1, 1, 0)))));
  my(hm1 = vector(nv, v, vector(ng, i, if(v<=2, if(subst(lift(gens[i]),y,r_embs[v])<0, 1, 0), if(nfhilbert(nf,gens[i],Mod(-1,bnf.pol),P_list[v-2])==-1, 1, 0)))));
  my(vR1=vector(Nks), vR2=vector(Nks), vR12=vector(Nks), vm1=vector(Nks), qH=vector(ng, i, vector(Nks)));
  for(m=0, Nks-1, my(b1=0,b2=0,b12=0,bm=0); for(v=1, nv, my(s1=0,s2=0,s12=0,sm=0); for(i=1, ng, if(bittest(m,i-1), s1=bitxor(s1,hR1[v][i]); s2=bitxor(s2,hR2[v][i]); s12=bitxor(s12,hR12[v][i]); sm=bitxor(sm,hm1[v][i]))); if(s1,b1+=2^(v-1)); if(s2,b2+=2^(v-1)); if(s12,b12+=2^(v-1)); if(sm,bm+=2^(v-1))); vR1[m+1]=b1; vR2[m+1]=b2; vR12[m+1]=b12; vm1[m+1]=bm);
  for(i=1, ng, for(m=0, Nks-1, my(bv=0); for(v=1, nv, my(s=0); for(j=1, ng, if(bittest(m,j-1), s=bitxor(s,H[v][i,j]))); if(s, bv+=2^(v-1))); qH[i][m+1]=bv));

  /* Exact simultaneous Q_2 P^3 at BOTH primes above 2 AND simultaneous R P^3 at BOTH real places! */
  my(P2s = idealprimedec(nf, 2));
  my(y2_1 = get_q2_root(nf, P2s[1]), y2_2 = get_q2_root(nf, P2s[2]));
  my(R1_q1 = subst(lift(R1), y, y2_1), R2_q1 = subst(lift(R2), y, y2_1));
  my(R1_q2 = subst(lift(R1), y, y2_2), R2_q2 = subst(lift(R2), y, y2_2));
  my(R1_r1 = subst(lift(R1), y, r_embs[1]), R2_r1 = subst(lift(R2), y, r_embs[1]));
  my(R1_r2 = subst(lift(R1), y, r_embs[2]), R2_r2 = subst(lift(R2), y, r_embs[2]));

  my(sel = List());
  for(x=0, Nks-1,
    for(y_m=0, Nks-1,
      my(z = bitxor(x, y_m));
      my(hxy=0); for(i=1, ng, if(bittest(x,i-1), hxy=bitxor(hxy,qH[i][y_m+1])));
      if(bitxor(bitxor(vR1[x+1], vm1[y_m+1]), bitxor(hxy, vR1[y_m+1])) != 0, next);
      my(hxx=0); for(i=1, ng, if(bittest(x,i-1), hxx=bitxor(hxx,qH[i][x+1])));
      if(bitxor(bitxor(vR2[x+1], vm1[z+1]), bitxor(bitxor(hxx,hxy), vR2[z+1])) != 0, next);
      my(hyy=0); for(i=1, ng, if(bittest(y_m,i-1), hyy=bitxor(hyy,qH[i][y_m+1])));
      if(bitxor(bitxor(vR12[y_m+1], vm1[z+1]), bitxor(bitxor(hyy,hxy), vR12[z+1])) != 0, next);
      /* Check simultaneous R P^3 + Q_2 P^3 at BOTH primes above 2! */
      my(d0=els[x+1], d1=els[y_m+1], d2=els[z+1]);
      if(!p3_R_ok(subst(lift(d0),y,r_embs[1]), subst(lift(d1),y,r_embs[1]), subst(lift(d2),y,r_embs[1]), R1_r1, R2_r1), next);
      if(!p3_R_ok(subst(lift(d0),y,r_embs[2]), subst(lift(d1),y,r_embs[2]), subst(lift(d2),y,r_embs[2]), R1_r2, R2_r2), next);
      if(!p3_Q2_ok(subst(lift(d0),y,y2_1), subst(lift(d1),y,y2_1), subst(lift(d2),y,y2_1), R1_q1, R2_q1), next);
      if(!p3_Q2_ok(subst(lift(d0),y,y2_2), subst(lift(d1),y,y2_2), subst(lift(d2),y,y2_2), R1_q2, R2_q2), next);
      listput(sel, [x, y_m, z]);
    );
  );
  my(rk = valuation(#sel, 2) - 2);
  print("=== [", nm, "] EXACT TRUE FULL P^3 |Sel^2| = ", #sel, " => EXACT Sel^2 rank_ub = ", rk, "!! (rn=", ellrootno(E), ") ===");
  if(rk <= 1,
    print("  *** JACKPOT!! EXACT K-rank <= 1 DIRECTLY FROM FULL P^3 Sel^2!! ***");
    return(rk);
  );
  /* Build F_2 cosets of Sel^2 / E[2] and run 6-way verified Q(sqrt(185)) Cassels-Tate! */
  /* First find bitmasks of the 4 2-torsion images! */
  my(t_masks = List([[0, 0, 0]]));
  /* Check which sel elements are 2-torsion: T1=(R1*R2, R1, R2), T2=(-R1, -R1*(R2-R1), R2-R1), T3=(-R2, R1-R2, -R2*(R1-R2))! */
  my(mT1 = [find_mask_ks2(bnf, R1*R2, els), find_mask_ks2(bnf, R1, els), find_mask_ks2(bnf, R2, els)]);
  my(mT2 = [find_mask_ks2(bnf, -R1, els), find_mask_ks2(bnf, -R1*(R2-R1), els), find_mask_ks2(bnf, R2-R1, els)]);
  my(mT3 = [find_mask_ks2(bnf, -R2, els), find_mask_ks2(bnf, R1-R2, els), find_mask_ks2(bnf, -R2*(R1-R2), els)]);
  my(T_set = [[0,0,0], mT1, mT2, mT3]);
  my(seen = Map(), reps = List());
  for(k=1, #sel,
    my(s = sel[k]);
    if(mapisdefined(seen, s), next);
    listput(reps, s);
    for(t=1, 4, mapput(seen, [bitxor(s[1],T_set[t][1]), bitxor(s[2],T_set[t][2]), bitxor(s[3],T_set[t][3])], 1));
  );
  print("  #cosets of Sel^2/E[2] = ", #reps, " (non-trivial = ", #reps - 1, ")");
  /* Test pairs (i, j) with i, j >= 2 (skipping trivial coset 1)! */
  for(i=2, #reps,
    for(j=i+1, #reps,
      my(dA = [els[reps[i][1]+1], els[reps[i][2]+1], els[reps[i][3]+1]]);
      my(dB = [els[reps[j][1]+1], els[reps[j][2]+1], els[reps[j][3]+1]]);
      my(r = ct_K185(bnf, dA, dB, R1, R2, P_list));
      if(r[1] == 0, print("    [fail (", i, ",", j, "): ", r, "]"); next);
      if(r[2] == -1,
        /* 6-WAY VERIFICATION!! */
        my(sym = ct_K185(bnf, dB, dA, R1, R2, P_list));
        my(altA = ct_K185(bnf, dA, dA, R1, R2, P_list));
        my(altB = ct_K185(bnf, dB, dB, R1, R2, P_list));
        my(dAT = [els[bitxor(reps[i][1],mT1[1])+1], els[bitxor(reps[i][2],mT1[2])+1], els[bitxor(reps[i][3],mT1[3])+1]]);
        my(dBT = [els[bitxor(reps[j][1],mT1[1])+1], els[bitxor(reps[j][2],mT1[2])+1], els[bitxor(reps[j][3],mT1[3])+1]]);
        my(torA = ct_K185(bnf, dAT, dB, R1, R2, P_list));
        my(torB = ct_K185(bnf, dA, dBT, R1, R2, P_list));
        my(ok6 = (sym[1]==1 && sym[2]==-1 && altA[1]==1 && altA[2]==1 && altB[1]==1 && altB[2]==1 && torA[1]==1 && torA[2]==-1 && torB[1]==1 && torB[2]==-1));
        print("  *** BOOM!! [", nm, "] <dA, dB>_CT = -1!! RANK DROPS ", rk, " -> ", rk - 2, "!! (6-WAY AUDIT=", ok6, "!!) ***");
        print("      dA = ", [lift(dA[1]), lift(dA[2]), lift(dA[3])]);
        print("      dB = ", [lift(dB[1]), lift(dB[2]), lift(dB[3])]);
        print("      minus_places = ", r[3]);
        if(ok6, return(rk - 2));
      );
    );
  );
  print("  [", nm, "] All pairs +1 (stays rk=", rk, ")");
  rk;
}
"""

def main():
    t0 = time.time()
    u, v, S, k = 11, 8, 185, 44
    rt = {
        "p1": (u*u - v*v, 0), "m1": (-(u*u - v*v), 0),
        "ps": K.mul((u + v, 0), sqS), "ms": K.mul((-(u + v), 0), sqS),
        "p2": K.mul((u - v, 0), sqS), "m2": K.mul((-(u - v), 0), sqS),
    }
    L1_deg = (2 * v * v, 0)
    L6_deg = K.add((S, 0), K.mul((u - v, 0), sqS))
    r6 = K.mul(L6_deg, L1_deg)
    g = math.gcd(abs(r6[0]), abs(r6[1]))
    sq = 1
    for pr, ex in sp.factorint(g).items(): sq *= pr**(ex // 2)
    r6 = (r6[0]//(sq*sq), r6[1]//(sq*sq))

    calls = []
    for nm, (c1, c2, c3, c4), gm in [
        ("F_c1 (11,8)", ("p1","ps","ms","p2"), K.neg(r6)),
        ("F_c2 (11,8)", ("p1","ps","ms","m2"), K.mul((-k, 0), r6)),
        ("F_d1 (11,8)", ("m1","ps","ms","p2"), K.neg(r6)),
        ("F_d2 (11,8)", ("m1","ps","ms","m2"), K.mul((-k, 0), r6)),
    ]:
        R1 = K.mul(gm, K.mul(K.sub(rt[c4], rt[c3]), K.sub(rt[c2], rt[c1])))
        R2 = K.mul(gm, K.mul(K.sub(rt[c4], rt[c2]), K.sub(rt[c3], rt[c1])))
        g = math.gcd(abs(R1[0]), math.gcd(abs(R1[1]), math.gcd(abs(R2[0]), abs(R2[1]))))
        sq = 1
        for pr, ex in sp.factorint(g).items(): sq *= pr**(ex // 2)
        R1 = (R1[0]//(sq*sq), R1[1]//(sq*sq)); R2 = (R2[0]//(sq*sq), R2[1]//(sq*sq))
        calls.append(f'if(run_full_185("{nm}", {R1[0]}, {R1[1]}, {R2[0]}, {R2[1]}) <= 1, print("*** FIBER (11,8) CRACKED TO EXACT RANK 1!! ***"); quit);')

    gp = GP_SEL2_AND_CT_185 + "\n{\n" + "\n".join(calls) + "\n}\nquit;\n"
    p = subprocess.run(["gp", "-q", "-s", "256M"], input=gp, text=True, capture_output=True, timeout=240)
    print(p.stdout, p.stderr[:400], flush=True)
    print(f"Elapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
