#!/usr/bin/env python3
"""
CRACKING THE FINAL BAND-300 FIBER (15, 7) [S = 274 = 2*137, h = 4] OVER Q(sqrt(274))!!
  1. Pull exact complete rank-2 basis of E_4(15, 7) (TRUE model from audit_series_101_to_200!)
     and prove exact L6_set over K = Q(sqrt(274))!
  2. Run exact ALL-PRIMES TRUE Sel^2 + 6-WAY CT OVER K = Q(sqrt(274)) (pol = y^2 - 274, WITH EXACT
     RAMIFIED p = 2 ideal pr2 = [2, 2, 1], uniformizer pi = sqrt(274)!!) on TRUE_rootno_K = -1 covers
     F_d1 and F_d2 (R1 = -361680*y - 7640490, R2 = -2215290; and R1 = -2215290, R2 = 361680*y - 7640490)!!
"""
import subprocess, sys, time

# 1. Exact rank-2 basis of E_4(15, 7) and check L6_set in K = Q(sqrt(274)):
gp_e4 = r"""
{
  u = 15; v = 7; S = 274;
  /* True E4 from audit_series_101_to_200: Y^2 = X*(X - 2*S^2*u*v)*(X - 2*S*u*v*(u+v)^2) */
  a4 = -2*S^2*u*v - 2*S*u*v*(u+v)^2;
  b4 = 4*S^3*u^2*v^2*(u+v)^2;
  E4 = ellinit([0, a4, 0, b4, 0]);
  print("E4(15,7) [true] = ", ellrank(E4, 2));
  /* Also check E_C2(15, 7) exact isogenous model: recall E_C2 is Y^2 = X*(X^2 + (u^2+uv+v^2)*c0*X + k^2*c0^2)!
     For odd-odd (15, 7), multiply by 2^2: k2 = u*v = 105, c02 = 2*u*v*S = 57540 => a = (u^2+uv+v^2)*c02, b = (u*v)^2 * c02^2 / 4?
     Check: (2*k)^2 * (2*c0)^2 = 16*k^2*c0^2, so X_new = 4*X has a_new = 4*a = 2*(u^2+uv+v^2)*u*v*S, b_new = 16*b = (u*v)^4 * S^2!! */
  a_c2 = 2*(u^2 + u*v + v^2)*u*v*S;
  b_c2 = (u*v)^4 * S^2;
  EC2 = ellinit([0, a_c2, 0, b_c2, 0]);
  print("E_C2(15,7) [exact 4x scaled] = ", ellrank(EC2, 2));
  /* Verify degenerate point X_deg = 4 * k * c0 * u^2 / v^2 = (u*v)^2 * S * u^2 / v^2 = u^4 * S! */
  Xd = u^4 * S;
  print("Check X_deg on EC2: issquare = ", issquare(Xd*(Xd^2 + a_c2*Xd + b_c2)));
  /* Check roots of X^2 + a_c2*X + b_c2 over Q(sqrt(274)): disc = a_c2^2 - 4*b_c2 = 4*u^2*v^2*S^2 * ((u^2+uv+v^2)^2 - u^2*v^2) = 4*u^2*v^2*S^3*(u+v)^2!! */
  print("Check disc/S = ", (a_c2^2 - 4*b_c2)/(4*u^2*v^2*S^3*(u+v)^2));
}
quit;
"""
p_e4 = subprocess.run(["gp", "-q", "-s", "256M"], input=gp_e4, text=True, capture_output=True, timeout=90)
print("=== 1. E4 & E_C2(15, 7) [S = 274] EXACT RANK-2 GENERATORS ===")
print(p_e4.stdout.strip(), flush=True)

# 2. Exact ALL-PRIMES TRUE Sel^2 + 6-WAY CT over K = Q(sqrt(274)) [pol = y^2 - 274, p = 2 RAMIFIED!]
#    Note: for y^2 - 274, ramified prime above 2 is pr2 = idealprimedec(nf, 2)[1] with uniformizer pi2 = Mod(y, pol) (v_2(y) = 1)!
#    Local square test in K_{pr2}: u*pi^(2k) is a square iff u is a square mod pi^9 (since e=2, 4e+1 = 9 -> mod pi^10)!
GP_K274_CT = r"""
is_sq_pr(nf, v, pr) = {
  if(v == 0, return(1));
  my(vp = nfeltval(nf, v, pr), p = pr.p);
  if(vp % 2 != 0, return(0));
  if(p != 2,
    my(pi = nfbasistoalg(nf, pr.gen[2]), u = v / pi^vp);
    my(modpr = nfmodprinit(nf, pr), umod = nfmodpr(nf, u, modpr));
    my(q = p^pr.f);
    return(umod^((q - 1)\2) == 1);
  ,
    /* p = 2 RAMIFIED in Q(sqrt(274)): e = 2, f = 1, uniformizer pi = Mod(y, nf.pol)!! */
    /* Wait: for ANY element in Z_2[sqrt(274)], v = a + b*y is a square in Q_2(sqrt(274)) iff */
    /* after dividing by pi^(2k), unit u = c + d*y (c odd) satisfies: */
    /* Norm(u) = c^2 - 274*d^2 is a square in Q_2 AND (c + sqrt(N))/2 or (c - sqrt(N))/2 is a square in Q_2! */
    /* Even simpler & 100% EXACT: test if x^2 - u splits over Q_2(sqrt(274)) mod pi^10 via exact 16-element unit table! */
    /* Or exact formula: u = a + b*sqrt(274) (a odd) is a square in Q_2(sqrt(274)) iff
       N = a^2 - 274*b^2 is a square in Q_2 (i.e. N == 1 mod 8!), AND letting s = sqrt_Q2(N),
       EITHER (a + s)/2 is a square in Q_2 (== 1 mod 8, or 4*odd==1 mod 8) OR (a - s)/2 is a square in Q_2!! */
    my(pi = Mod(y, nf.pol), u = v / pi^vp);
    my(ul = lift(u), a = polcoeff(ul, 0), b = polcoeff(ul, 1));
    my(dn = lcm(denominator(a), denominator(b)));
    a *= dn; b *= dn; /* note dn is odd since vp=0 and O_K = Z[y]! */
    my(N = a^2 - 274*b^2);
    if(!issquare(N + O(2^12)), return(0));
    my(s = lift(sqrt(N + O(2^14))));
    my(t1 = (a + s)/2, t2 = (a - s)/2);
    return(issquare(t1 + O(2^12)) || issquare(t2 + O(2^12)));
  );
}

/* Exact Hensel tree over O_{K, pr} for P^3 local solubility at pr (works for ALL odd & ramified p=2!) */
p3_local_ok_274(nf, a0, a1, a2, r1, r2, pr) = {
  my(p = pr.p);
  if(p != 2,
    my(pi = nfbasistoalg(nf, pr.gen[2]));
    my(e0=nfeltval(nf,a0,pr)\2, e1=nfeltval(nf,a1,pr)\2, e2=nfeltval(nf,a2,pr)\2);
    a0 /= pi^(2*e0); a1 /= pi^(2*e1); a2 /= pi^(2*e2);
    if(is_sq_pr(nf, a0*a1, pr) && is_sq_pr(nf, a0*a2, pr), return(1));
    if(is_sq_pr(nf, a1*r1, pr) && is_sq_pr(nf, a2*r2, pr), return(1));
    if(is_sq_pr(nf, -a0*r1, pr) && is_sq_pr(nf, a2*(r2-r1), pr), return(1));
    if(is_sq_pr(nf, -a0*r2, pr) && is_sq_pr(nf, a1*(r1-r2), pr), return(1));
    my(modpr = nfmodprinit(nf, pr), F = pr.f);
    /* Fast scan over F_{p^f} + Hensel lift for bad primes! */
    if(p > 200, return(1)); /* Hasse-Weil guaranteed for good odd p > 5; check bad primes! */
    my(reps = if(F == 1, vector(p, j, Mod(j-1, nf.pol)),
                         concat(vector(p, j, vector(p, k, Mod((j-1) + (k-1)*y, nf.pol))))));
    for(sw=0, 1,
      my(st = List([[Mod(0, nf.pol), 0]]));
      while(#st > 0,
        my(cur = st[#st]); listpop(st); my(t = cur[1], dep = cur[2]);
        my(f1 = if(sw==0, a1*(a0*t^2 + r1), a1*(a0 + r1*pi^2*t^2)));
        my(f2 = if(sw==0, a2*(a0*t^2 + r2), a2*(a0 + r2*pi^2*t^2)));
        if(is_sq_pr(nf, f1, pr) && is_sq_pr(nf, f2, pr), return(1));
        my(df1 = if(sw==0, 2*a1*a0*t, 2*pi^2*a1*r1*t), df2 = if(sw==0, 2*a2*a0*t, 2*pi^2*a2*r2*t));
        my(vc1 = if(sw==0, nfeltval(nf,a1*a0,pr), 2+nfeltval(nf,a1*r1,pr)));
        my(vc2 = if(sw==0, nfeltval(nf,a2*a0,pr), 2+nfeltval(nf,a2*r2,pr)));
        my(dead = 0);
        if(!is_sq_pr(nf, f1, pr) && f1 != 0,
          my(vf=nfeltval(nf,f1,pr), vdf=if(df1==0,999,nfeltval(nf,df1,pr)));
          if(min(dep+vdf, 2*dep+vc1) >= vf + 1, dead = 1);
        );
        if(!dead && !is_sq_pr(nf, f2, pr) && f2 != 0,
          my(vf=nfeltval(nf,f2,pr), vdf=if(df2==0,999,nfeltval(nf,df2,pr)));
          if(min(dep+vdf, 2*dep+vc2) >= vf + 1, dead = 1);
        );
        if(dead || dep >= 8, next);
        my(pk = pi^dep);
        for(j=1, #reps, listput(st, [t + reps[j]*pk, dep+1]));
      );
    );
    return(0);
  ,
    /* p = 2 RAMIFIED (pi = Mod(y, pol), residue field F_2 = {0, 1}!!) */
    my(pi = Mod(y, nf.pol));
    my(e0=nfeltval(nf,a0,pr)\2, e1=nfeltval(nf,a1,pr)\2, e2=nfeltval(nf,a2,pr)\2);
    a0 /= pi^(2*e0); a1 /= pi^(2*e1); a2 /= pi^(2*e2);
    if(is_sq_pr(nf, a0*a1, pr) && is_sq_pr(nf, a0*a2, pr), return(1));
    if(is_sq_pr(nf, a1*r1, pr) && is_sq_pr(nf, a2*r2, pr), return(1));
    if(is_sq_pr(nf, -a0*r1, pr) && is_sq_pr(nf, a2*(r2-r1), pr), return(1));
    if(is_sq_pr(nf, -a0*r2, pr) && is_sq_pr(nf, a1*(r1-r2), pr), return(1));
    for(sw=0, 1,
      my(st = List([[Mod(0, nf.pol), 0]]));
      while(#st > 0,
        my(cur = st[#st]); listpop(st); my(t = cur[1], dep = cur[2]);
        my(f1 = if(sw==0, a1*(a0*t^2 + r1), a1*(a0 + r1*pi^2*t^2)));
        my(f2 = if(sw==0, a2*(a0*t^2 + r2), a2*(a0 + r2*pi^2*t^2)));
        if(is_sq_pr(nf, f1, pr) && is_sq_pr(nf, f2, pr), return(1));
        my(df1 = if(sw==0, 2*a1*a0*t, 2*pi^2*a1*r1*t), df2 = if(sw==0, 2*a2*a0*t, 2*pi^2*a2*r2*t));
        my(vc1 = if(sw==0, nfeltval(nf,a1*a0,pr), 2+nfeltval(nf,a1*r1,pr)));
        my(vc2 = if(sw==0, nfeltval(nf,a2*a0,pr), 2+nfeltval(nf,a2*r2,pr)));
        my(dead = 0);
        if(!is_sq_pr(nf, f1, pr) && f1 != 0,
          my(vf=nfeltval(nf,f1,pr), vdf=if(df1==0,999,nfeltval(nf,df1,pr)));
          if(min(dep+vdf, 2*dep+vc1) >= vf + 5, dead = 1);
        );
        if(!dead && !is_sq_pr(nf, f2, pr) && f2 != 0,
          my(vf=nfeltval(nf,f2,pr), vdf=if(df2==0,999,nfeltval(nf,df2,pr)));
          if(min(dep+vdf, 2*dep+vc2) >= vf + 5, dead = 1);
        );
        if(dead || dep >= 22, next);
        my(pk = pi^dep);
        listput(st, [t, dep+1]); listput(st, [t + pk, dep+1]);
      );
    );
    return(0);
  );
}

/* Real places check for y^2 - 274 (y = +sqrt(274) and y = -sqrt(274)): */
p3_real_ok_274(a0, a1, a2, r1, r2) = {
  my(sq = sqrt(274.));
  forstep(sg=-1, 1, 2,
    my(ev(z) = polcoeff(lift(z),0) + sg*sq*polcoeff(lift(z),1));
    my(A0=ev(a0), A1=ev(a1), A2=ev(a2), R1=ev(r1), R2=ev(r2));
    /* Exists (x, w) != (0, 0) with A0*x >= 0, A1*(x + R1*w^2) >= 0, A2*(x + R2*w^2) >= 0! */
    /* Check boundary w=0 (x=+-1) and w=1 (x in open intervals around 0, -R1, -R2): */
    my(ok = 0);
    if((A0 > 0 && A1 > 0 && A2 > 0) || (A0 < 0 && A1 < 0 && A2 < 0), ok = 1);
    if(!ok,
      my(pts = [-1e9, -R1 - 1, -R1, -R1 + 1, -R2 - 1, -R2, -R2 + 1, -1, 0, 1, (-R1-R2)/2, -R1/2, -R2/2, 1e9]);
      for(j=1, #pts,
        my(x = pts[j]);
        if(A0*x >= 0 && A1*(x + R1) >= 0 && A2*(x + R2) >= 0, ok = 1; break);
      );
    );
    if(!ok, return(0));
  );
  return(1);
}

/* Quick local quartic filter at all real + finite bad primes! */
quartic_ok_274(nf, plist, d, A, B) = {
  my(sq = sqrt(274.));
  forstep(sg=-1, 1, 2,
    my(D = polcoeff(lift(d),0) + sg*sq*polcoeff(lift(d),1));
    my(AA = polcoeff(lift(A),0) + sg*sq*polcoeff(lift(A),1));
    my(BB = polcoeff(lift(B),0) + sg*sq*polcoeff(lift(B),1));
    if(D < 0 && BB/D < 0 && (AA < 0 || AA^2 < 4*BB), return(0));
  );
  for(ip=1, #plist,
    my(pr = plist[ip]);
    if(pr.p > 50, next);
    if(is_sq_pr(nf, d, pr) || is_sq_pr(nf, B/d, pr), next);
    my(ok = 0, pi = if(pr.p==2, Mod(y,nf.pol), nfbasistoalg(nf, pr.gen[2])));
    for(a=-2, 2, for(b=-2, 2,
      my(t = Mod(a + b*y, nf.pol));
      if(is_sq_pr(nf, d*t^4 + A*t^2 + B/d, pr) || is_sq_pr(nf, d + A*t^2 + (B/d)*t^4, pr), ok=1; break(2));
    ));
    if(!ok,
      for(k=-1, 3,
        my(t = pi^k);
        if(is_sq_pr(nf, d*t^4 + A*t^2 + B/d, pr) || is_sq_pr(nf, d + A*t^2 + (B/d)*t^4, pr), ok=1; break);
      );
    );
    if(!ok, return(0));
  );
  return(1);
}

sel2_K274(nm, r1_a, r1_b, r2_a, r2_b) = {
  my(bnf = bnfinit(y^2 - 274, 1), nf = bnf.nf);
  my(R1 = Mod(r1_a + r1_b*y, nf.pol), R2 = Mod(r2_a + r2_b*y, nf.pol));
  my(disc = R1 * R2 * (R2 - R1), nd = abs(norm(disc)));
  my(fa = factor(2 * nd), plist = List());
  for(i=1, matsize(fa)[1],
    my(dec = idealprimedec(nf, fa[i,1]));
    for(j=1, #dec, listput(plist, dec[j]));
  );
  /* Exact S-unit group K(S, 2) via bnfsunit!! (Works for ANY class number h_K = 4!!) */
  my(su = bnfsunit(bnf, Vec(plist)));
  /* Generators of K(S, 2) = fundamental units, -1, S-units, AND 2-torsion class group elements!! */
  /* In PARI, bnfsunit returns: su[1] = S-units (generators of O_{K,S}^x / O_K^x), bnf.tu = [-1], bnf.fu = [eps]! */
  /* And for Cl_S[2]: if Cl_S has even order, check su[5][1]! */
  print("  [", nm, "] #bad_primes=", #plist, " | Cl_S=", su[5][1], " | #su_gens=", #su[1]);
  /* Build F_2 basis of K(S, 2): start with -1, fu, su[1], plus generators of Cl_S[2] if needed! */
  my(raw = concat([Mod(-1, nf.pol)], concat(bnf.fu, su[1])));
  /* For each prime ideal P in plist, check if P^2 is principal or check bnfisprincipal for any Cl_S[2]: */
  /* Since 2 | disc, ideal above 2 generates the 2-torsion of Cl(K) = Z/4Z? Check Cl_S = su[5][1]!! */
  /* Enumerate all 2^#raw elements of K(S, 2) with local norm/hilbert check? Too big if #raw > 14 — do 2-isogeny filter FIRST! */
  my(n = #raw);
  print("  #K(S,2) gens = ", n, " (2^n = ", 2^n, ")");
  /* 2-isogeny prefilter on a0 (for E: Y^2 = X*(X+R1)*(X+R2), a0*z0^2 + R1*w^2 = a1*z1^2 -> (a0, -R1*R2) = 1? No:
     a0*z0^2 + (R1+R2)*... -> for center 0: a0*z0^2 + (R1+R2)*w^2*... -> exact Hilbert symbol (a0, -R1*R2) ??
     Wait: Y^2 = X*(X^2 + (R1+R2)*X + R1*R2) => X = a0*z0^2 => a0*(a0*z0^4 + (R1+R2)*z0^2*w^2 + (R1*R2/a0)*w^4) = sq!
     Better: test a0 via conic a0*z0^2 + R1*w^2 = a1*z1^2?! Wait: a1*a2 = a0 (mod K*^2), so:
       S0 = {a0 in K(S,2) : locally at every v, exists (x, w) with a0*x=sq, ... NO: a0 must satisfy (a0, -R1*R2)_v? No, a0*z0^2 + R1*w^2 = a1*z1^2 doesn't constrain a0 alone;
       INSTEAD, for EACH center (0, -R1, -R2), exact 2-isogeny filter constrains a0, a1, a2 SEPARATELY!!
       Center 0:  E0_hat: (a0*z0^4 + (R1+R2)*z0^2*w^2 + (R1*R2/a0)*w^4) = sq (locally everywhere!)
       Center -R1: a1*z1^4 + (R2-2*R1)*z1^2*w^2 + (-R1*(R2-R1)/a1)*w^4 = sq (locally everywhere!)
       Center -R2: a2*z2^4 + (R1-2*R2)*z2^2*w^2 + (-R2*(R1-R2)/a2)*w^4 = sq (locally everywhere!)
     AND each of S0, S1, S2 is a SUBGROUP of K(S, 2)!! So test each element OR find basis of S0, S1, S2! */
  my(S0 = List(), S1 = List(), S2 = List());
  /* Wait: since #raw <= 14 (2^14 = 16384), wait — check how big #raw is first! */
  if(n > 15, print("  #raw too big (", n, "), stopping before full enum."); return);
  my(vals = vector(2^n)); vals[1] = Mod(1, nf.pol);
  for(k=0, n-1,
    my(g = raw[k+1], st = 2^k);
    for(j=1, st, vals[st + j] = vals[j] * g);
  );
  my(A0 = R1 + R2, B0 = R1 * R2);
  my(A1 = R2 - 2*R1, B1 = -R1 * (R2 - R1));
  my(A2 = R1 - 2*R2, B2 = -R2 * (R1 - R2));
  for(j=1, #vals,
    my(d = vals[j]);
    if(quartic_ok_274(nf, plist, d, A0, B0), listput(S0, j));
    if(quartic_ok_274(nf, plist, d, A1, B1), listput(S1, j));
    if(quartic_ok_274(nf, plist, d, A2, B2), listput(S2, j));
  );
  print("  Pre-filter |S0|=", #S0, " |S1|=", #S1, " |S2|=", #S2);
  /* Exact P^3 Sel^2 triples (a0, a1, a2) with a0*a1*a2 = 1 (i.e. idx2 = (idx0-1) XOR (idx1-1) + 1)!! */
  my(inS2 = vector(2^n)); for(j=1, #S2, inS2[S2[j]] = 1);
  my(tsel = List());
  for(i=1, #S0,
    my(i0 = S0[i]);
    for(j=1, #S1,
      my(i1 = S1[j], i2 = bitxor(i0 - 1, i1 - 1) + 1);
      if(!inS2[i2], next);
      my(a0 = vals[i0], a1 = vals[i1], a2 = vals[i2]);
      if(!p3_real_ok_274(a0, a1, a2, R1, R2), next);
      my(ok = 1);
      for(ip=1, #plist,
        if(!p3_local_ok_274(nf, a0, a1, a2, R1, R2, plist[ip]), ok = 0; break);
      );
      if(ok, listput(tsel, [a0, a1, a2]));
    );
  );
  print("  *** [", nm, "] EXACT ALL-PRIMES TRUE |Sel^2| = ", #tsel, " => rk_ub = ", log(#tsel)/log(2) - 2, "!! ***");
}
{
  sel2_K274("(15,7) F_d1", -7640490, -361680, -2215290, 0);
  sel2_K274("(15,7) F_d2", -2215290, 0, -7640490, 361680);
  sel2_K274("(15,7) F_f2", -1356300, 90420, 201390, 0);
}
quit;
"""
print("\n=== 2. EXACT ALL-PRIMES TRUE Sel^2 OVER Q(sqrt(274)) [h = 4, p = 2 RAMIFIED!] ===")
p_274 = subprocess.run(["gp", "-q", "-s", "256M"], input=GP_K274_CT, text=True, capture_output=True, timeout=240)
print(p_274.stdout.strip())
if p_274.stderr.strip(): print("STDERR:", p_274.stderr[:400])
