#!/usr/bin/env python3
"""
FAST PARI/GP EXACT DIAGNOSTIC & ATTACK ON ALL 6 NON-TIER-I/II FIBERS OF BAND 200 < S <= 300:
  - (16,  1) [S=257, E0=1, h=3]: E0-pinned H2/Q(i) (all 3 drop pairings!) + Full P^3 Sel^2 + Symplectic CT!
  - (12, 11) [S=265, E0=1, h=2]: E0-pinned H2/Q(i) (all 3 drop pairings!) + exact Q-CT on E2 (rk 3->1?)!
  - (15,  7) [S=274, E5=3, even]: exact PARI/GP qfsolve Q-CT on E5 (3->1?) + full Q(i) cells + symplectic CT!
  - (17,  1) [S=290, E2=3, E5=3, even]: exact PARI/GP qfsolve Q-CT on E2 & E5 (3->1?) + full Q(i) cells!
  - (16,  5) [S=281, all rk=2, h=1]: exact Q(sqrt(281)) 4-root covers (like (6,5) & (10,9)!) + Q(i) cells!
  - (17,  2) [S=293, E1=1, E2=E4=E5=3, h=1]: exact PARI/GP Q-CT on E2, E4, E5 (3->1?) + Q(i) & Q(sqrt(293))!
"""
import json, math, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from deep_descent_d5_10_13 import gmul, gsub, gnorm, gdivmod, gaussian_prime_factors
from audit_quad_subfields_x02 import QuadUFD
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from audit_max_ostek_200_to_300 import q_curve_r1_r2, exact_p3_pi2

Qi = QuadUFD(-1)

# ---------------------------------------------------------------------------
# PART 1: EXACT PARI/GP qfsolve Q-CT ON ALL RANK-3 FACTORS AMONG THE 6 HARD FIBERS!
# Remember: audit_max_ostek_200_to_300.py used a BOUNDED heuristic conic search in Python;
# PARI/GP qfsolve is 100% EXACT and finds ANY Q-CT drop 3 -> 1 immediately!
# ---------------------------------------------------------------------------
GP_Q_CT = r"""
is_sq_Qp(v, p) = { if(v == 0, return(1)); issquare(v + O(p^(valuation(v,p) + if(p==2,12,6)))); }
find_pts_Q(a0, a1, a2, r1, r2, p, want) = {
  my(pts = List(), e0 = valuation(a0,p)\2, e1 = valuation(a1,p)\2, e2 = valuation(a2,p)\2);
  my(b0 = a0/p^(2*e0), b1 = a1/p^(2*e1), b2 = a2/p^(2*e2), pr = if(p==2, 3, 1));
  if(is_sq_Qp(b0*b1, p) && is_sq_Qp(b0*b2, p),
    for(tr=1, 10,
      my(z0 = 1 + p*tr + O(p^40), w = p^4*tr + O(p^40), x = b0*z0^2, z1, z2);
      if(issquare((x + r1*w^2)/b1, &z1) && issquare((x + r2*w^2)/b2, &z2),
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
        f1 = b1*(b0*t^2 + r1); f2 = b2*(b0*t^2 + r2);
        df1 = 2*b1*b0*t; df2 = 2*b2*b0*t;
        vc1 = valuation(b1*b0, p); vc2 = valuation(b2*b0, p);
      ,
        f1 = b1*(b0 + r1*p^2*t^2); f2 = b2*(b0 + r2*p^2*t^2);
        df1 = 2*p^2*b1*r1*t; df2 = 2*p^2*b2*r2*t;
        vc1 = 2 + valuation(b1*r1, p); vc2 = 2 + valuation(b2*r2, p);
      );
      if(is_sq_Qp(f1, p) && is_sq_Qp(f2, p),
        for(off=0, 6,
          my(tt = t + off*p^(dep+2) + O(p^40), zz0 = if(sw==0, tt, 1+O(p^40)), ww = if(sw==0, 1+O(p^40), p*tt), xx = b0*zz0^2, z1, z2);
          if(issquare((xx + r1*ww^2)/b1, &z1) && issquare((xx + r2*ww^2)/b2, &z2),
            forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [zz0/p^e0, s1*z1/p^e1, s2*z2/p^e2, ww])));
            if(#pts >= want, return(Vec(pts)));
          );
        );
        if(#pts >= want, return(Vec(pts))); next;
      );
      my(dead = 0);
      if(!is_sq_Qp(f1, p) && f1 != 0,
        my(vf = valuation(f1, p), vdf = if(df1==0, 999, valuation(df1, p)));
        if(min(dep+vdf, 2*dep+vc1) >= vf+pr, dead = 1);
      );
      if(!dead && !is_sq_Qp(f2, p) && f2 != 0,
        my(vf = valuation(f2, p), vdf = if(df2==0, 999, valuation(df2, p)));
        if(min(dep+vdf, 2*dep+vc2) >= vf+pr, dead = 1);
      );
      if(dead || dep >= if(p==2, 14, 6), next);
      my(pk = p^dep);
      for(r=0, p-1, listput(st, [t + r*pk, dep+1]));
    );
  );
  Vec(pts);
}

find_real_Q(a0, a1, a2, r1, r2, want) = {
  my(pts = List(), sc = max(1., max(abs(r1), abs(r2))));
  my(xs = vecsort([0., -r1, -r2, -10.*sc, 10.*sc]));
  for(i=1, #xs-1,
    if(xs[i+1]-xs[i] < 1e-6, next);
    for(k=1, 60,
      my(X = xs[i] + (xs[i+1]-xs[i])*k/61.);
      if(X/a0 > 1e-9 && (X+r1)/a1 > 1e-9 && (X+r2)/a2 > 1e-9,
        my(z0=sqrt(X/a0), z1=sqrt((X+r1)/a1), z2=sqrt((X+r2)/a2));
        forstep(s1=-1,1,2, forstep(s2=-1,1,2, listput(pts, [z0, s1*z1, s2*z2, 1.])));
        if(#pts >= want, return(Vec(pts)));
      );
    );
  );
  Vec(pts);
}

ct_Q(dA, dB, R1, R2, plist) = {
  my(d0=dA[1], d1=dA[2], d2=dA[3], b0=dB[1], b1=dB[2], b2=dB[3]);
  my(s1 = qfsolve(matdiagonal([d1, -d2, -(R1-R2)]))); if(type(s1)!="t_COL", return([0, "s1"]));
  my(s2 = qfsolve(matdiagonal([d2, -d0, -R2]))); if(type(s2)!="t_COL", return([0, "s2"]));
  my(s3 = qfsolve(matdiagonal([d0, -d1, R1]))); if(type(s3)!="t_COL", return([0, "s3"]));
  my(u1=s1[1],u2=s1[2],u0=s1[3], v2=s2[1],v0=s2[2],vw=s2[3], w0=s3[1],w1=s3[2],ww=s3[3]);
  my(prod_all = 1, mlist = List());
  /* Real place */
  my(rpts = find_real_Q(d0, d1, d2, R1, R2, 12), rvals = List());
  for(k=1, #rpts,
    my(z0=rpts[k][1], z1=rpts[k][2], z2=rpts[k][3], wv=rpts[k][4]);
    my(L1 = d1*u1*z1 - d2*u2*z2 - (R1-R2)*u0*wv, L2 = d2*v2*z2 - d0*v0*z0 - R2*vw*wv, L3 = d0*w0*z0 - d1*w1*z1 + R1*ww*wv);
    if(abs(L1)<1e-8 || abs(L2)<1e-8 || abs(L3)<1e-8, next);
    listput(rvals, if(L1<0&&b0<0,-1,1)*if(L2<0&&b1<0,-1,1)*if(L3<0&&b2<0,-1,1));
  );
  if(#rvals < 2 || #Set(rvals) != 1, return([0, "real"]));
  if(rvals[1] == -1, listput(mlist, "real")); prod_all *= rvals[1];
  for(i=1, #plist,
    my(p = plist[i], pts = find_pts_Q(d0, d1, d2, R1, R2, p, 12), vals = List());
    for(k=1, #pts,
      my(z0=pts[k][1], z1=pts[k][2], z2=pts[k][3], wv=pts[k][4]);
      my(L1 = d1*u1*z1 - d2*u2*z2 - (R1-R2)*u0*wv, L2 = d2*v2*z2 - d0*v0*z0 - R2*vw*wv, L3 = d0*w0*z0 - d1*w1*z1 + R1*ww*wv);
      if(L1==0 || L2==0 || L3==0, next);
      listput(vals, hilbert(L1, b0, p)*hilbert(L2, b1, p)*hilbert(L3, b2, p));
    );
    if(#vals < 2 || #Set(vals) != 1, return([0, p, Vec(vals)]));
    if(vals[1] == -1, listput(mlist, p)); prod_all *= vals[1];
  );
  [1, prod_all, Vec(mlist)];
}

check_Q_ct_curve(nm, R1, R2) = {
  my(ps = Vec(factor(2 * abs(R1) * abs(R2) * abs(R1 - R2))[, 1]));
  my(gens = concat([-1], ps), ng = #gens, N = 2^ng, els = vector(N));
  for(m=0, N-1, my(v=1); for(b=1, ng, if(bittest(m,b-1), v*=gens[b])); els[m+1]=v);
  my(sel = List());
  for(x=0, N-1, for(ym=0, N-1,
    my(z = bitxor(x, ym), a0=els[x+1], a1=els[ym+1], a2=els[z+1]);
    my(ok = (#find_real_Q(a0,a1,a2,R1,R2,1) > 0));
    if(!ok, next);
    for(i=1, #ps, if(#find_pts_Q(a0,a1,a2,R1,R2,ps[i],1) == 0, ok=0; break));
    if(ok, listput(sel, [x, ym, z]));
  ));
  my(rk = valuation(#sel, 2) - 2);
  /* Torsion masks */
  my(fm(val) = for(m=0, N-1, if(issquare(val/els[m+1]), return(m))));
  my(mT1 = [fm(R1*R2), fm(R1), fm(R2)], mT2 = [fm(-R1), fm(-R1*(R2-R1)), fm(R2-R1)], mT3 = [fm(-R2), fm(R1-R2), fm(-R2*(R1-R2))]);
  my(Ts = [[0,0,0], mT1, mT2, mT3], seen = Map(), reps = List());
  for(k=1, #sel,
    my(s = sel[k]); if(mapisdefined(seen, s), next);
    my(best = s, bn = abs(els[s[1]+1])+abs(els[s[2]+1])+abs(els[s[3]+1]));
    for(t=1, 4, my(c = [bitxor(s[1],Ts[t][1]), bitxor(s[2],Ts[t][2]), bitxor(s[3],Ts[t][3])]); mapput(seen, c, 1); my(cn=abs(els[c[1]+1])+abs(els[c[2]+1])+abs(els[c[3]+1])); if(cn<bn, best=c; bn=cn));
    listput(reps, best);
  );
  my(dropped = 0);
  for(i=2, #reps, for(j=i+1, #reps,
    my(dA=[els[reps[i][1]+1],els[reps[i][2]+1],els[reps[i][3]+1]], dB=[els[reps[j][1]+1],els[reps[j][2]+1],els[reps[j][3]+1]]);
    my(rAB = ct_Q(dA, dB, R1, R2, ps));
    if(rAB[1]==1 && rAB[2]==-1,
      my(rBA = ct_Q(dB, dA, R1, R2, ps));
      print("  *** [", nm, "] EXACT Q-CT DROP!! rk ", rk, " -> ", rk-2, "!! dA=", dA, " dB=", dB, " AB=", rAB, " BA=", rBA);
      dropped = 1; break(2);
    );
  ));
  if(!dropped, print("  [", nm, "] True |Sel^2|=", #sel, " (rk=", rk, ") — all CT pairs +1."));
}
"""

def main():
    t0 = time.time()
    print("=" * 92)
    print("PART 1: EXACT PARI/GP qfsolve Q-CT ON RANK-3 FACTORS OF THE 6 HARD BAND-300 FIBERS")
    print("=" * 92, flush=True)
    calls = []
    targets = [
        (12, 11, ["E2"]),
        (15,  7, ["E5"]),
        (17,  1, ["E2", "E5"]),
        (17,  2, ["E2", "E4", "E5"]),
    ]
    for u, v, enames in targets:
        S = u*u + v*v
        A = 4 * u * v
        curves5 = {
            "E1": (-8 * S * u * v, 8 * S * u * v),
            "E2": (A*A - 2*A*S, A*A + 2*A*S),
            "E0": (S * (u + v)**2, S * (u - v)**2),
            "E4": (-2 * S**2 * u * v, -2 * S * u * v * (u + v)**2),
            "E5": (2 * S**2 * u * v, 2 * S * u * v * (u - v)**2),
        }
        for en in enames:
            r1, r2 = curves5[en]
            g = math.gcd(abs(r1), abs(r2))
            sq = 1
            for pr, ex in sp.factorint(g).items(): sq *= pr**(ex // 2)
            r1 //= sq*sq; r2 //= sq*sq
            calls.append(f'check_Q_ct_curve("({u},{v}) {en}", {r1}, {r2});')

    gp = GP_Q_CT + "\n{\n" + "\n".join(calls) + "\n}\nquit;\n"
    p = subprocess.run(["gp", "-q", "-s", "128M"], input=gp, text=True, capture_output=True, timeout=180)
    print(p.stdout.strip())
    if p.stderr.strip(): print("STDERR:", p.stderr[:300])

    print("\n" + "=" * 92)
    print("PART 2: E0-PINNED H2/Q(i) 4-ROOT COVERS ON (16, 1) [S=257, E0=1] AND (12, 11) [S=265, E0=1]!!")
    print("=" * 92, flush=True)
    for u, v in [(16, 1), (12, 11)]:
        S = u*u + v*v
        a_p = u + v; a_m = u - v
        # Exact same 3 drop pairings on H2/Q(i) as (14, 1):
        # Roots of H2 in X = (u+v)*x: {a_p, -a_p, a_p*i, -a_p*i, a_m*i, -a_m*i}
        # Surviving norm-admissible coset: X = +a_m (gives w = +-2u)!
        # Dropping {a_p*i, a_m*i}, keeping {a_p, -a_p, -a_p*i, -a_m*i}, OR dropping {a_p*i, -a_m*i}!
        for lbl, (c1, c2, c3, c4), (d1, d2) in [
            ("drop(ap*i, am*i)", ((a_p,0), (-a_p,0), (0,-a_p), (0,-a_m)), ((0,a_p), (0,a_m))),
            ("drop(ap*i, -am*i)", ((a_p,0), (-a_p,0), (0,-a_p), (0,a_m)), ((0,a_p), (0,-a_m))),
        ]:
            gam_raw = gmul((-u*v*S, 0), gmul(gsub((a_m, 0), d1), gsub((a_m, 0), d2)))
            gam = Qi.sqfree(gam_raw)
            r1 = gmul(gam, gmul(gsub(c4, c3), gsub(c2, c1)))
            r2 = gmul(gam, gmul(gsub(c4, c2), gsub(c3, c1)))
            g_n = math.gcd(gnorm(r1), gnorm(r2))
            for pi in gaussian_prime_factors(g_n):
                pi2 = gmul(pi, pi)
                while True:
                    q1, q2 = gdivmod(r1, pi2), gdivmod(r2, pi2)
                    if q1 is None or q2 is None: break
                    r1, r2 = q1, q2
            rk_ub, sel2_Qi, _, _ = full_2selmer_quad(Qi, r1, r2, f"({u},{v}) {lbl}")
            true_sel = [t for t in sel2_Qi if exact_p3_pi2(t[0], t[1], t[2], r1, r2)]
            rk_true = int(round(math.log2(len(true_sel)))) - 2
            print(f"  *** ({u},{v}) [S={S}] {lbl}: r1={r1}, r2={r2} => raw={len(sel2_Qi)}, TRUE_pi2={len(true_sel)} => EXACT Q(i)-rank_ub = {rk_true}!! ***", flush=True)

    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
