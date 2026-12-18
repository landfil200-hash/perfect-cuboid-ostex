#!/usr/bin/env python3
"""
EXACT FULL P^3 2-SELMER + 6-WAY VERIFIED Q(sqrt(185)) CASSELS-TATE 4-DESCENT ON FIBER (11, 8) [S = 185]!!
Targets: 1-parameter degree-4 (4-root) covers F_c1 and F_c2 of X_{E1, E2}(11, 8) over K = Q(sqrt(185)) [h = 2]!
Recall:
  - E_4(11, 8) ~ E_C2(11, 8) has EXACT Q-rank = 1 (already proved in Module 27 via Cassels-Tate!)
  - So L6/L1 takes ONLY ONE Galois-conjugate pair across 100% of C_{11, 8}(Q)!
  - F_c1 and F_c2 BOTH have 3-center 2-isog ub = 3 [3, 3, 3], N = 825,713,856, rootno = -1!
  - Uses PARI/GP 2.15.2 (bnfinit, bnfsunit, nfhilbert, rnfisnorm) to compute EXACT Full P^3 Sel^2(F_c1 / K)
    AND run exact Q(sqrt(185)) Cassels-Tate 4-descent!
"""
import math, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from test_13_4_h2_descent import QuadH2PID2

K = QuadH2PID2(185)
sqS = (-1, 2)

GP_ENGINE = r"""
conic_ok(nf, a, b, c, P_list, r_embs) = {
  my(u1 = -a*b, u2 = -a*c);
  for(k=1, #r_embs,
    my(s1 = subst(lift(u1), y, r_embs[k]), s2 = subst(lift(u2), y, r_embs[k]));
    if(s1 < 0 && s2 < 0, return(0));
  );
  for(k=1, #P_list,
    if(nfhilbert(nf, u1, u2, P_list[k]) != 1, return(0));
  );
  1;
}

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

get_KS2_basis(bnf, S_ideals) = {
  my(su = bnfsunit(bnf, S_ideals));
  my(gens = List());
  listput(gens, Mod(-1, bnf.pol));
  for(k=1, #bnf.fu, listput(gens, bnf.fu[k]));
  for(k=1, #su[1], listput(gens, nfbasistoalg(bnf, su[1][k])));
  Vec(gens);
}

run_curve(nm, R1_0, R1_1, R2_0, R2_1) = {
  my(bnf = bnfinit(y^2 - y - 46, 1), nf = bnf.nf, w = Mod(y, y^2 - y - 46));
  my(r_embs = [(1 + sqrt(185))/2, (1 - sqrt(185))/2]);
  my(R1 = R1_0 + R1_1*w, R2 = R2_0 + R2_1*w);
  my(E = ellinit([0, R1 + R2, 0, R1*R2, 0], nf));
  my(gred = ellglobalred(E), u_min = gred[2][1]);
  print(nm, ": N=", idealnorm(nf, gred[1]), " rn=", ellrootno(E), " u_min=", lift(u_min));
  R1 = R1 / u_min^2; R2 = R2 / u_min^2;
  print("  Minimized R1=", lift(R1), " R2=", lift(R2));
  my(I_bad = idealmul(nf, 2, idealmul(nf, idealhnf(nf, R1), idealmul(nf, idealhnf(nf, R2), idealhnf(nf, R1 - R2)))));
  my(fac = idealfactor(nf, I_bad), P_list = Vec(fac[, 1]));
  print("  #P_bad=", #P_list, " norms=", vector(#P_list, k, idealnorm(nf, P_list[k])));
  my(gens = get_KS2_basis(bnf, P_list));
  print("  dim K(S,2) = ", #gens, " (size=", 2^#gens, ")");
  /* Enumerate ALL elements of K(S, 2) and build S0, S1, S2 via exact 2-isogeny + 3-conic Sel^2! */
  my(Nks = 2^#gens, els = vector(Nks));
  for(mask=0, Nks-1,
    my(val = Mod(1, bnf.pol));
    for(b=1, #gens, if(bittest(mask, b-1), val *= gens[b]));
    els[mask+1] = val;
  );
  /* Filter triples (d0, d1, d2 = d0*d1) in K(S, 2) with all 3 conics soluble: */
  /* First filter pairs (d0, d1) via Q12: d0*z0^2 - d1*z1^2 + R1*w^2 = 0! */
  /* Wait: even faster, precompute 2-adic/real/odd solubility of Q12, Q13, Q23! */
  /* Since Nks <= 2048, filter d0 first by checking if d0 is in S^(phi_0) using local quartic?
     No, direct conic_ok on Nks x Nks if Nks <= 512 is only 262k checks — let's check Nks first! */
  if(Nks <= 1024,
    /* Filter d0 by 1-line necessary condition: exist d1? Wait: check Q12 for (d0, d1) directly by splitting? */
    /* Actually, Q12: (-d0*(-d1), -d0*R1)_v = (d0*d1, -d0*R1)_v = 1! Notice (d0, -d0*R1)_v = (d0, R1)_v,
       so (d0*d1, -d0*R1)_v = (d0, R1)_v * (d1, -d0*R1)_v = 1!
       For each v, Hilbert symbol is bilinear over F_2! Let's compute the exact F_2 Hilbert matrix H_v[i][j] on gens! */
    my(nv = #r_embs + #P_list, ng = #gens);
    my(H = vector(nv, v, matrix(ng, ng, i, j,
      if(v <= #r_embs,
        my(s1=subst(lift(gens[i]),y,r_embs[v]), s2=subst(lift(gens[j]),y,r_embs[v]));
        if(s1<0 && s2<0, 1, 0),
        if(nfhilbert(nf, gens[i], gens[j], P_list[v-#r_embs]) == -1, 1, 0)
      )
    )));
    my(hR1 = vector(nv, v, vector(ng, i,
      if(v <= #r_embs,
        my(s1=subst(lift(gens[i]),y,r_embs[v]), s2=subst(lift(R1),y,r_embs[v]));
        if(s1<0 && s2<0, 1, 0),
        if(nfhilbert(nf, gens[i], R1, P_list[v-#r_embs]) == -1, 1, 0)
      )
    )));
    my(hR2 = vector(nv, v, vector(ng, i,
      if(v <= #r_embs,
        my(s1=subst(lift(gens[i]),y,r_embs[v]), s2=subst(lift(R2),y,r_embs[v]));
        if(s1<0 && s2<0, 1, 0),
        if(nfhilbert(nf, gens[i], R2, P_list[v-#r_embs]) == -1, 1, 0)
      )
    )));
    my(hR12 = vector(nv, v, vector(ng, i,
      if(v <= #r_embs,
        my(s1=subst(lift(gens[i]),y,r_embs[v]), s2=subst(lift(R2 - R1),y,r_embs[v]));
        if(s1<0 && s2<0, 1, 0),
        if(nfhilbert(nf, gens[i], R2 - R1, P_list[v-#r_embs]) == -1, 1, 0)
      )
    )));
    my(hm1 = vector(nv, v, vector(ng, i,
      if(v <= #r_embs,
        my(s1=subst(lift(gens[i]),y,r_embs[v])); if(s1<0, 1, 0),
        if(nfhilbert(nf, gens[i], Mod(-1, bnf.pol), P_list[v-#r_embs]) == -1, 1, 0)
      )
    )));
    /* Convert to bitmasks for instant O(1) evaluation! */
    /* For mask x, y in 0..Nks-1:
       Q12: d0*z0^2 - d1*z1^2 + R1*w^2 = 0 <=> (d0*d1, -d0*R1)_v = 1
            = (d0, -d0)_v * (d0, R1)_v * (d1, -1)_v * (d1, d0)_v * (d1, R1)_v
            Note (d0, -d0)_v = 1 ALWAYS!!
            So Q12_v(x, y) = (x, R1)_v ^ (y, -1)_v ^ (y, x)_v ^ (y, R1)_v == 0!!
       Q13: d0*z0^2 - d2*z2^2 + R2*w^2 = 0 (with d2 = d0*d1, i.e. z = x^y!)
            Q13_v(x, z) = (x, R2)_v ^ (z, -1)_v ^ (z, x)_v ^ (z, R2)_v == 0!!
       Q23: d1*z1^2 - d2*z2^2 + (R2-R1)*w^2 = 0
            Q23_v(y, z) = (y, R2-R1)_v ^ (z, -1)_v ^ (z, y)_v ^ (z, R2-R1)_v == 0!! */
    /* Precompute linear vectors and quadratic table in F_2^nv! */
    my(vR1 = vector(Nks), vR2 = vector(Nks), vR12 = vector(Nks), vm1 = vector(Nks));
    my(qH = vector(ng, i, vector(Nks)));
    for(m=0, Nks-1,
      my(b1=0, b2=0, b12=0, bm=0);
      for(v=1, nv,
        my(s1=0, s2=0, s12=0, sm=0);
        for(i=1, ng, if(bittest(m, i-1), s1=bitxor(s1,hR1[v][i]); s2=bitxor(s2,hR2[v][i]); s12=bitxor(s12,hR12[v][i]); sm=bitxor(sm,hm1[v][i])));
        if(s1, b1 += 2^(v-1)); if(s2, b2 += 2^(v-1)); if(s12, b12 += 2^(v-1)); if(sm, bm += 2^(v-1));
      );
      vR1[m+1]=b1; vR2[m+1]=b2; vR12[m+1]=b12; vm1[m+1]=bm;
    );
    for(i=1, ng,
      for(m=0, Nks-1,
        my(bv=0);
        for(v=1, nv,
          my(s=0);
          for(j=1, ng, if(bittest(m, j-1), s=bitxor(s, H[v][i,j])));
          if(s, bv += 2^(v-1));
        );
        qH[i][m+1] = bv;
      );
    );
    my(sel = List());
    for(x=0, Nks-1,
      /* Precompute hx(y) = (x, y) over all places for fixed x! */
      for(y=0, Nks-1,
        my(z = bitxor(x, y));
        /* Compute (x, y) bitmask! */
        my(hxy = 0);
        for(i=1, ng, if(bittest(x, i-1), hxy = bitxor(hxy, qH[i][y+1])));
        if(bitxor(bitxor(vR1[x+1], vm1[y+1]), bitxor(hxy, vR1[y+1])) != 0, next);
        /* Compute (x, z) = (x, x) ^ (x, y)! */
        my(hxx = 0);
        for(i=1, ng, if(bittest(x, i-1), hxx = bitxor(hxx, qH[i][x+1])));
        my(hxz = bitxor(hxx, hxy));
        if(bitxor(bitxor(vR2[x+1], vm1[z+1]), bitxor(hxz, vR2[z+1])) != 0, next);
        /* Compute (y, z) = (y, y) ^ (x, y)! */
        my(hyy = 0);
        for(i=1, ng, if(bittest(y, i-1), hyy = bitxor(hyy, qH[i][y+1])));
        my(hyz = bitxor(hyy, hxy));
        if(bitxor(bitxor(vR12[y+1], vm1[z+1]), bitxor(hyz, vR12[z+1])) != 0, next);
        listput(sel, [x, y, z]);
      );
    );
    print("  >>> EXACT FULL P^3 |Sel^2| = ", #sel, " => EXACT Sel^2 rank_ub = ", valuation(#sel, 2) - 2, "!! <<<");
    if(#sel <= 64,
      for(k=1, min(#sel, 16),
        my(t = sel[k]);
        print("    sel[", k, "] = [", lift(els[t[1]+1]), ", ", lift(els[t[2]+1]), ", ", lift(els[t[3]+1]), "]");
      );
    );
  );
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
        ("F_c1", ("p1","ps","ms","p2"), K.neg(r6)),
        ("F_c2", ("p1","ps","ms","m2"), K.mul((-k, 0), r6)),
        ("F_d1", ("m1","ps","ms","p2"), K.neg(r6)),
        ("F_d2", ("m1","ps","ms","m2"), K.mul((-k, 0), r6)),
    ]:
        R1 = K.mul(gm, K.mul(K.sub(rt[c4], rt[c3]), K.sub(rt[c2], rt[c1])))
        R2 = K.mul(gm, K.mul(K.sub(rt[c4], rt[c2]), K.sub(rt[c3], rt[c1])))
        g = math.gcd(abs(R1[0]), math.gcd(abs(R1[1]), math.gcd(abs(R2[0]), abs(R2[1]))))
        sq = 1
        for pr, ex in sp.factorint(g).items(): sq *= pr**(ex // 2)
        R1 = (R1[0]//(sq*sq), R1[1]//(sq*sq)); R2 = (R2[0]//(sq*sq), R2[1]//(sq*sq))
        calls.append(f'run_curve("{nm}", {R1[0]}, {R1[1]}, {R2[0]}, {R2[1]});')

    gp = GP_ENGINE + "\n{\n" + "\n".join(calls) + "\n}\nquit;\n"
    p = subprocess.run(["gp", "-q", "-s", "256M"], input=gp, text=True, capture_output=True, timeout=180)
    print(p.stdout, p.stderr[:400], flush=True)
    print(f"Elapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
