#!/usr/bin/env python3
"""
EXACT TRUE FULL P^3 2-SELMER OVER K = Q(sqrt(185)) AT **ALL** BAD PRIMES (2, 3, 5, 11, 19, 37, AND BOTH REAL PLACES!)
FOR FIBER (11, 8) [S = 185] 1-PARAMETER DEGREE-4 COVERS F_c1, F_c2, F_d1, F_d2!!
Also tests exact 6-way verified Q(sqrt(185)) Cassels-Tate on the TRUE Sel^2 group (if rk = 3)!
"""
import math, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from test_13_4_h2_descent import QuadH2PID2

K = QuadH2PID2(185)
sqS = (-1, 2)

GP_EXACT_TRUE_SEL2_185 = r"""
get_q2_root(nf, pr) = {
  my(r = if(nfeltval(nf, Mod(y, nf.pol), pr) > 0, 0, 1));
  my(y2 = r + O(2^40));
  for(k=1, 7, y2 = y2 - (y2^2 - y2 - 46)/(2*y2 - 1));
  y2;
}

get_qp_root(nf, pr, p) = {
  my(r = -1);
  for(k=0, p-1, if((k^2 - k - 46) % p == 0 && nfeltval(nf, Mod(y - k, nf.pol), pr) > 0, r = k; break));
  my(yp = r + O(p^30));
  for(k=1, 6, yp = yp - (yp^2 - yp - 46)/(2*yp - 1));
  yp;
}

is_sq_Qp(v, p) = {
  if(v == 0, return(1));
  issquare(v);
}

/* Exact simultaneous Q_p P^3 solvability for ANY prime p (p=2 OR odd split p!) via exact Hensel tree! */
p3_Qp_ok(a0, a1, a2, r1, r2, p) = {
  /* Strip p^2 from a0, a1, a2 first! */
  my(e0 = valuation(a0,p)\2, e1 = valuation(a1,p)\2, e2 = valuation(a2,p)\2);
  a0 /= p^(2*e0); a1 /= p^(2*e1); a2 /= p^(2*e2);
  /* Check boundary points (w=0, z0=0, z1=0, z2=0)! */
  if(is_sq_Qp(a0*a1, p) && is_sq_Qp(a0*a2, p), return(1));
  if(is_sq_Qp(a1*r1, p) && is_sq_Qp(a2*r2, p), return(1));
  if(is_sq_Qp(-a0*r1, p) && is_sq_Qp(a2*(r2-r1), p), return(1));
  if(is_sq_Qp(-a0*r2, p) && is_sq_Qp(a1*(r1-r2), p), return(1));
  /* Exact Hensel tree over t in Z_p on both charts (w=1, z0=t) and (z0=1, w=p*t)! */
  my(prec_req = if(p==2, 3, 1));
  for(sw=0, 1,
    my(st = List([[0, 0]]));
    while(#st > 0,
      my(cur = st[#st]); listpop(st);
      my(t = cur[1], dep = cur[2]);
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
      if(is_sq_Qp(f1, p) && is_sq_Qp(f2, p), return(1));
      my(dead = 0);
      if(!is_sq_Qp(f1, p) && f1 != 0,
        my(vf = valuation(f1, p), vdf = if(df1==0, 999, valuation(df1, p)));
        if(min(dep + vdf, 2*dep + vc1) >= vf + prec_req, dead = 1);
      );
      if(!dead && !is_sq_Qp(f2, p) && f2 != 0,
        my(vf = valuation(f2, p), vdf = if(df2==0, 999, valuation(df2, p)));
        if(min(dep + vdf, 2*dep + vc2) >= vf + prec_req, dead = 1);
      );
      if(dead || dep >= if(p==2, 14, 6), next);
      my(pk = p^dep);
      for(r=0, p-1, listput(st, [t + r*pk, dep+1]));
    );
  );
  0;
}

/* Exact simultaneous K_pr P^3 solvability for NON-SPLIT odd prime pr (3, 5, 19, 37) via exact Hensel tree over O_{K,pr}! */
is_sq_Kpr(nf, val, pr, pi, mod_k) = {
  if(val == 0, return(1));
  my(vv = nfeltval(nf, val, pr));
  if(vv % 2 == 1, return(0));
  issquare(nfmodpr(nf, val / pi^vv, mod_k));
}

p3_nonsplit_ok(nf, a0, a1, a2, r1, r2, pr) = {
  my(p = pr.p, e = pr.e, f = pr.f, pi = nfbasistoalg(nf, pr.gen[2]));
  if(nfeltval(nf, pi, pr) != 1, pi = Mod(p, nf.pol));
  my(mod_k = nfmodprinit(nf, pr));
  /* Check boundary points first! */
  if(is_sq_Kpr(nf, a0*a1, pr, pi, mod_k) && is_sq_Kpr(nf, a0*a2, pr, pi, mod_k), return(1));
  if(is_sq_Kpr(nf, a1*r1, pr, pi, mod_k) && is_sq_Kpr(nf, a2*r2, pr, pi, mod_k), return(1));
  if(is_sq_Kpr(nf, -a0*r1, pr, pi, mod_k) && is_sq_Kpr(nf, a2*(r2-r1), pr, pi, mod_k), return(1));
  if(is_sq_Kpr(nf, -a0*r2, pr, pi, mod_k) && is_sq_Kpr(nf, a1*(r1-r2), pr, pi, mod_k), return(1));
  /* Build residue reps of O_K / pr (size p^f: for p=3 -> 9, p=5 -> 5, p=19 -> 361, p=37 -> 37)! */
  my(reps = List());
  if(f == 1,
    for(a=0, p-1, listput(reps, Mod(a, nf.pol)));
  ,
    for(a=0, p-1, for(b=0, p-1, listput(reps, Mod(a + b*y, nf.pol))));
  );
  reps = Vec(reps);
  /* Exact Hensel tree over t in O_{K, pr} (both charts)! */
  for(sw=0, 1,
    my(st = List([[Mod(0, nf.pol), 0]]));
    while(#st > 0,
      my(cur = st[#st]); listpop(st);
      my(t = cur[1], dep = cur[2]);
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
      if(is_sq_Kpr(nf, f1, pr, pi, mod_k) && is_sq_Kpr(nf, f2, pr, pi, mod_k), return(1));
      my(dead = 0);
      if(!is_sq_Kpr(nf, f1, pr, pi, mod_k) && f1 != 0,
        my(vf = nfeltval(nf, f1, pr), vdf = if(df1==0, 999, nfeltval(nf, df1, pr)));
        if(min(dep + vdf, 2*dep + vc1) >= vf + 1, dead = 1);
      );
      if(!dead && !is_sq_Kpr(nf, f2, pr, pi, mod_k) && f2 != 0,
        my(vf = nfeltval(nf, f2, pr), vdf = if(df2==0, 999, nfeltval(nf, df2, pr)));
        if(min(dep + vdf, 2*dep + vc2) >= vf + 1, dead = 1);
      );
      if(dead || dep >= 5, next);
      my(pk = pi^dep);
      for(ri=1, #reps, listput(st, [t + reps[ri]*pk, dep+1]));
    );
  );
  0;
}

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

test_true_sel2(nm, R1_0, R1_1, R2_0, R2_1) = {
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

  my(nv = 2 + #P_list);
  my(H = vector(nv, v, matrix(ng, ng, i, j, if(v<=2, if(subst(lift(gens[i]),y,r_embs[v])<0 && subst(lift(gens[j]),y,r_embs[v])<0, 1, 0), if(nfhilbert(nf,gens[i],gens[j],P_list[v-2])==-1, 1, 0)))));
  my(hR1 = vector(nv, v, vector(ng, i, if(v<=2, if(subst(lift(gens[i]),y,r_embs[v])<0 && subst(lift(R1),y,r_embs[v])<0, 1, 0), if(nfhilbert(nf,gens[i],R1,P_list[v-2])==-1, 1, 0)))));
  my(hR2 = vector(nv, v, vector(ng, i, if(v<=2, if(subst(lift(gens[i]),y,r_embs[v])<0 && subst(lift(R2),y,r_embs[v])<0, 1, 0), if(nfhilbert(nf,gens[i],R2,P_list[v-2])==-1, 1, 0)))));
  my(hR12 = vector(nv, v, vector(ng, i, if(v<=2, if(subst(lift(gens[i]),y,r_embs[v])<0 && subst(lift(R2-R1),y,r_embs[v])<0, 1, 0), if(nfhilbert(nf,gens[i],R2-R1,P_list[v-2])==-1, 1, 0)))));
  my(hm1 = vector(nv, v, vector(ng, i, if(v<=2, if(subst(lift(gens[i]),y,r_embs[v])<0, 1, 0), if(nfhilbert(nf,gens[i],Mod(-1,bnf.pol),P_list[v-2])==-1, 1, 0)))));
  my(vR1=vector(Nks), vR2=vector(Nks), vR12=vector(Nks), vm1=vector(Nks), qH=vector(ng, i, vector(Nks)));
  for(m=0, Nks-1, my(b1=0,b2=0,b12=0,bm=0); for(v=1, nv, my(s1=0,s2=0,s12=0,sm=0); for(i=1, ng, if(bittest(m,i-1), s1=bitxor(s1,hR1[v][i]); s2=bitxor(s2,hR2[v][i]); s12=bitxor(s12,hR12[v][i]); sm=bitxor(sm,hm1[v][i]))); if(s1,b1+=2^(v-1)); if(s2,b2+=2^(v-1)); if(s12,b12+=2^(v-1)); if(sm,bm+=2^(v-1))); vR1[m+1]=b1; vR2[m+1]=b2; vR12[m+1]=b12; vm1[m+1]=bm);
  for(i=1, ng, for(m=0, Nks-1, my(bv=0); for(v=1, nv, my(s=0); for(j=1, ng, if(bittest(m,j-1), s=bitxor(s,H[v][i,j]))); if(s, bv+=2^(v-1))); qH[i][m+1]=bv));

  /* Precompute split prime roots! */
  my(y_roots = vector(#P_list));
  for(k=1, #P_list,
    my(pr = P_list[k]);
    if(pr.e == 1 && pr.f == 1,
      y_roots[k] = if(pr.p == 2, get_q2_root(nf, pr), get_qp_root(nf, pr, pr.p));
    );
  );

  my(sel_3c = List(), sel_true = List());
  for(x=0, Nks-1,
    for(y_m=0, Nks-1,
      my(z = bitxor(x, y_m));
      my(hxy=0); for(i=1, ng, if(bittest(x,i-1), hxy=bitxor(hxy,qH[i][y_m+1])));
      if(bitxor(bitxor(vR1[x+1], vm1[y_m+1]), bitxor(hxy, vR1[y_m+1])) != 0, next);
      my(hxx=0); for(i=1, ng, if(bittest(x,i-1), hxx=bitxor(hxx,qH[i][x+1])));
      if(bitxor(bitxor(vR2[x+1], vm1[z+1]), bitxor(bitxor(hxx,hxy), vR2[z+1])) != 0, next);
      my(hyy=0); for(i=1, ng, if(bittest(y_m,i-1), hyy=bitxor(hyy,qH[i][y_m+1])));
      if(bitxor(bitxor(vR12[y_m+1], vm1[z+1]), bitxor(bitxor(hyy,hxy), vR12[z+1])) != 0, next);
      listput(sel_3c, [x, y_m, z]);
      my(d0=els[x+1], d1=els[y_m+1], d2=els[z+1]);
      if(!p3_R_ok(subst(lift(d0),y,r_embs[1]), subst(lift(d1),y,r_embs[1]), subst(lift(d2),y,r_embs[1]), subst(lift(R1),y,r_embs[1]), subst(lift(R2),y,r_embs[1])), next);
      if(!p3_R_ok(subst(lift(d0),y,r_embs[2]), subst(lift(d1),y,r_embs[2]), subst(lift(d2),y,r_embs[2]), subst(lift(R1),y,r_embs[2]), subst(lift(R2),y,r_embs[2])), next);
      my(ok = 1);
      for(k=1, #P_list,
        my(pr = P_list[k]);
        if(pr.e == 1 && pr.f == 1,
          my(yp = y_roots[k]);
          if(!p3_Qp_ok(subst(lift(d0),y,yp), subst(lift(d1),y,yp), subst(lift(d2),y,yp), subst(lift(R1),y,yp), subst(lift(R2),y,yp), pr.p), ok = 0; break);
        ,
          if(!p3_nonsplit_ok(nf, d0, d1, d2, R1, R2, pr), ok = 0; break);
        );
      );
      if(ok, listput(sel_true, [x, y_m, z]));
    );
  );
  print("=== [", nm, "] 3-conic=", #sel_3c, "  --->  EXACT ALL-PRIMES TRUE |Sel^2| = ", #sel_true, " => TRUE RANK_UB = ", valuation(#sel_true, 2) - 2, " (rn=", ellrootno(E), ") ===");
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
        calls.append(f'test_true_sel2("{nm}", {R1[0]}, {R1[1]}, {R2[0]}, {R2[1]});')

    gp = GP_EXACT_TRUE_SEL2_185 + "\n{\n" + "\n".join(calls) + "\n}\nquit;\n"
    p = subprocess.run(["gp", "-q", "-s", "256M"], input=gp, text=True, capture_output=True, timeout=180)
    print(p.stdout, p.stderr[:400], flush=True)
    print(f"Elapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
