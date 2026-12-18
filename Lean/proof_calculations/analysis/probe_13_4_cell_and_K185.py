#!/usr/bin/env python3
"""
ATTACK FIBER (13, 4) [S = 185] FROM TWO INDEPENDENT ANGLES AT ONCE:
  1. Single remaining Q(i) cell ((2405, 0), (221, 0)):
     - Check E_C^((221, 0)) (NEVER TESTED with general bilinear Gaussian CT!)
     - Fix pair (1, 2) of E_A^((3145, 0)) (try z3 chart!)
     - Check whether E_D^((2405, 0)) or E_A^((3145, 0)) actually has rank 2 (search for small Q(i) points!)
       or rank 0 with Sha[4] (compute L(E, 1) in PARI/GP!).
  2. ALL 15 4-root degree-4 covers of X_{E1, E2}(13, 4) over K = Q(sqrt(185)) [h = 2]:
     - Check BOTH 1-param AND 2-param covers (remember G2/G3 hit FullSel2 = 1 on (10, 1)!!)
       for PARI/GP conductor & rootno & 3-center 2-isogeny rank_ub!
"""
import math, random, subprocess, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from test_13_4_h2_descent import QuadH2PID2
from test_full_selmer2_quad_14_1_13_4 import full_2selmer_quad
from certify_Qi_series_41_53_65 import make_cover_model_only, minimize_r1_r2
from certify_v10_frontier_progress import exact_p3_pi2
from deep_descent_d5_10_13 import gmul, gadd, gsub, gnorm
import fix_and_run_general_ct_Qi as fct

Qi = QuadUFD(-1)


def check_13_4_Qi_EC_and_EA():
    print("=" * 90)
    print("1. FIBER (13, 4) SINGLE OPEN Q(i) CELL ((2405, 0), (221, 0)): E_C^(221) + E_A^(3145) + GP!")
    print("=" * 90, flush=True)
    # First check E_C^((221, 0))!
    r1, r2, _, _ = make_cover_model_only(13, 4, "C", (221, 0))
    r1m, r2m, _ = minimize_r1_r2(r1, r2)
    rk_old, sel2, R1, R2 = full_2selmer_quad(Qi, r1m, r2m, "(13,4) E_C^(221)")
    tr = [t for t in sel2 if exact_p3_pi2(t[0], t[1], t[2], R1, R2)]
    rk = int(round(math.log2(len(tr)))) - 2
    A, B = gadd(R1, R2), gmul(R1, R2)
    gp = f"""{{
nf = nfinit(y^2 + 1); w = Mod(y, y^2 + 1);
E = ellinit([0, ({A[0]})+({A[1]})*w, 0, ({B[0]})+({B[1]})*w, 0], nf);
gred = ellglobalred(E);
print("N=", idealnorm(nf, gred[1]), " rn=", ellrootno(E));
}}
quit;
"""
    p = subprocess.run(["gp", "-q"], input=gp, text=True, capture_output=True, timeout=30)
    print(f"  E_C^(221): R1={R1}, R2={R2} | Sel2={rk_old} -> TrueSel2={rk} | {p.stdout.strip()}", flush=True)
    fct.attack_curve("(13,4) E_C^(221)", 13, 4, "C", (221, 0))

    # Check PARI/GP conductor & rootno & L(1) for E_D^(2405) [R1=(1989,-1352), R2=(0,-740)]!
    r1d, r2d, _, _ = make_cover_model_only(13, 4, "D", (2405, 0))
    r1dm, r2dm, _ = minimize_r1_r2(r1d, r2d)
    Ad, Bd = gadd(r1dm, r2dm), gmul(r1dm, r2dm)
    gpd = f"""{{
default(realprecision, 12);
default(parisizemax, 1000000000);
nf = nfinit(y^2 + 1); w = Mod(y, y^2 + 1);
E = ellinit([0, ({Ad[0]})+({Ad[1]})*w, 0, ({Bd[0]})+({Bd[1]})*w, 0], nf);
gred = ellglobalred(E);
print("E_D^(2405): N=", idealnorm(nf, gred[1]), " rn=", ellrootno(E));
}}
quit;
"""
    pd = subprocess.run(["gp", "-q"], input=gpd, text=True, capture_output=True, timeout=30)
    print(" ", pd.stdout.strip(), flush=True)


def check_13_4_K185_2param():
    print("\n" + "=" * 90)
    print("2. FIBER (13, 4) [S=185] — ALL 2-PARAM 4-ROOT COVERS OF X_{E1, E2}(13, 4) OVER Q(sqrt(185))!!")
    print("=" * 90, flush=True)
    K = QuadH2PID2(185)
    u, v, S, k = 13, 4, 185, 26
    sqS = (-1, 2)
    rt = {
        "p1": (u*u - v*v, 0), "m1": (-(u*u - v*v), 0),
        "ps": K.mul((u + v, 0), sqS), "ms": K.mul((-(u + v), 0), sqS),
        "p2": K.mul((u - v, 0), sqS), "m2": K.mul((-(u - v), 0), sqS),
    }
    L1_deg = (2 * v * v, 0)
    L3_deg = K.sub(K.mul((u + v, 0), sqS), (S, 0))
    L6_deg = K.add((S, 0), K.mul((u - v, 0), sqS))
    def strip_sq(z):
        g = math.gcd(abs(z[0]), abs(z[1]))
        sq = 1
        for pr, ex in sp.factorint(g).items(): sq *= pr**(ex // 2)
        return (z[0]//(sq*sq), z[1]//(sq*sq))
    r3 = strip_sq(K.mul(L3_deg, L1_deg))
    r6 = strip_sq(K.mul(L6_deg, L1_deg))
    r6c = K.conj(r6)
    for tag6, r6_cur in [("r6_deg", r6), ("conj(r6_deg)", r6c)]:
        r36 = strip_sq(K.mul(r3, r6_cur))
        kr36 = strip_sq(K.mul((k, 0), r36))
        for nm, (c1, c2, c3, c4), gm in [
            (f"G1 {tag6} (p1,m1,ps,p2)", ("p1","m1","ps","p2"), K.neg(kr36)),
            (f"G2 {tag6} (p1,m1,ps,m2)", ("p1","m1","ps","m2"), K.neg(r36)),
            (f"G3 {tag6} (p1,m1,ms,p2)", ("p1","m1","ms","p2"), r36),
            (f"G4 {tag6} (p1,m1,ms,m2)", ("p1","m1","ms","m2"), kr36),
        ]:
            R1 = K.mul(gm, K.mul(K.sub(rt[c4], rt[c3]), K.sub(rt[c2], rt[c1])))
            R2 = K.mul(gm, K.mul(K.sub(rt[c4], rt[c2]), K.sub(rt[c3], rt[c1])))
            g = math.gcd(abs(R1[0]), math.gcd(abs(R1[1]), math.gcd(abs(R2[0]), abs(R2[1]))))
            sq = 1
            for pr, ex in sp.factorint(g).items(): sq *= pr**(ex // 2)
            R1 = (R1[0]//(sq*sq), R1[1]//(sq*sq)); R2 = (R2[0]//(sq*sq), R2[1]//(sq*sq))
            c_ubs = []
            for A_c, B_c in [
                (K.add(R1, R2), K.mul(R1, R2)),
                (K.sub(R2, K.mul((2,0), R1)), K.mul(K.neg(R1), K.sub(R2, R1))),
                (K.sub(R1, K.mul((2,0), R2)), K.mul(K.neg(R2), K.sub(R1, R2))),
            ]:
                ub_c, _, _ = K.two_isogeny_rank_ub_h2(A_c, B_c)
                c_ubs.append(ub_c)
            A, B = K.add(R1, R2), K.mul(R1, R2)
            gp = f"""{{
nf = nfinit(y^2 - y - 46); w = Mod(y, y^2 - y - 46);
E = ellinit([0, ({A[0]})+({A[1]})*w, 0, ({B[0]})+({B[1]})*w, 0], nf);
gred = ellglobalred(E);
print("N=", idealnorm(nf, gred[1]), " rn=", ellrootno(E));
}}
quit;
"""
            pr = subprocess.run(["gp", "-q"], input=gp, text=True, capture_output=True, timeout=20)
            mub = min(c_ubs)
            mark = " *** JACKPOT <= 1!! ***" if mub <= 1 else (" <-- CT!" if (mub <= 3 and "rn=-1" in pr.stdout) else "")
            print(f"  {nm:30s}: 3-ctr ub={mub} {c_ubs} | {pr.stdout.strip()}{mark}", flush=True)


if __name__ == "__main__":
    check_13_4_Qi_EC_and_EA()
    check_13_4_K185_2param()
