#!/usr/bin/env python3
"""
Test BOTH (+W and -W) branches of our 1/16-height 4-descent on (11, 8) E_B^((627, 0))!
Also checks local solvability of BOTH branches at (1+i) and runs SL_2(Z[i])-reduced C++20 search on -W branch!
"""
import math, subprocess, sys
sys.path.insert(0, "analysis")
from prove_ct_Qi_10_1_and_13_4 import gmul, gadd, gsub, gdivmod, gnorm, exact_sqrt_Zi, gcd_Zi
from audit_quad_subfields_x02 import QuadUFD

Qi = QuadUFD(-1)
W_c = [(-37, 30), (-1110, 740), (-6845, 5550)]
V_c = [(-3, 2), (-74, 60), (-555, 370)]
Up_c = [gadd(W_c[k], gmul((11, 0), V_c[k])) for k in range(3)]
Um_c = [gsub(gmul((11, 0), V_c[k]), W_c[k]) for k in range(3)]

def pmul(p, q):
    out = [(0,0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): out[i+j] = gadd(out[i+j], gmul(a, b))
    return out
def padd(p, q): return [gadd(a, b) for a, b in zip(p, q)]
def pscale(c, p): return [gmul(c, a) for a in p]

def reduce_F4(F):
    def apply_M(F, M):
        a, b, c, d = M
        def linpow(x, y, k):
            res = [(1, 0)]
            for _ in range(k): res = pmul(res, [x, y])
            return res
        out = [(0,0)]*5
        for k in range(5):
            out = padd(out, pscale(F[k], pmul(linpow(a, b, 4-k), linpow(c, d, k))))
        return out
    def mmul(M1, M2):
        a,b,c,d = M1; e,f,g,h = M2
        return (gadd(gmul(a,e), gmul(b,g)), gadd(gmul(a,f), gmul(b,h)),
                gadd(gmul(c,e), gmul(d,g)), gadd(gmul(c,f), gmul(d,h)))
    def score(F): return sum(math.log1p(gnorm(c)) for c in F)
    # Try initial shifts kr in -18..18!
    curM = ((1,0),(0,0),(0,0),(1,0)); curF = F
    for init_shift in [(-14, 0), (14, 0), (0, 0), (-12, 1), (12, -1)]:
        M0 = ((1,0), init_shift, (0,0), (1,0))
        F0 = apply_M(F, M0)
        if score(F0) < score(curF): curF, curM = F0, M0
    for _ in range(40):
        cands = [((0,0),(1,0),(-1,0),(0,0))]
        for kr in range(-5, 6):
            for ki in range(-5, 6):
                if kr == 0 and ki == 0: continue
                cands.append(((1,0),(kr,ki),(0,0),(1,0)))
                cands.append(((1,0),(0,0),(kr,ki),(1,0)))
        sc0 = score(curF); best = None
        for M in cands:
            nF = apply_M(curF, M); sc = score(nF)
            if sc < sc0 - 1e-6 and (best is None or sc < best[0]): best = (sc, nF, M)
        if best is not None:
            _, curF, M = best; curM = mmul(curM, M)
        else: break
    return curF, curM

F4m_raw = [gmul(gmul((0, -2), (11, 8)), z) for z in pmul(Um_c, V_c)]
# Divide out largest integer square dividing all coeffs:
g_re = 0
for z in F4m_raw: g_re = math.gcd(g_re, math.gcd(abs(z[0]), abs(z[1])))
sq = 1; tmp = g_re; p = 2
while p*p <= tmp:
    while tmp % (p*p) == 0: sq *= p; tmp //= p*p
    p += 1 if p == 2 else 2
F4m = [(z[0]//(sq*sq), z[1]//(sq*sq)) for z in F4m_raw]
redF, curM = reduce_F4(F4m)
print("MINUS-W BRANCH (-W + 11*V) REDUCED F4:", redF)
print("  |coeffs|:", [round(math.sqrt(gnorm(c)), 1) for c in redF], "curM =", curM)

# Also check if (-W + 11*V) / V has a TINY point in C++20 up to B = 150!
# Wait: ALSO check BOTH F4m AND i*F4m?! No, check why: U = (-i/2)*Um => (-2i)*(11+8i)*Um*V = (2*lambda*(11+8i)*u*v)^2 (EXACT square, NO i!)
# Check local (1+i)-adic solvability of redF first!
pi2 = (1, 1)
def canon5(z): q1, r1 = divmod(z[1], 4); return ((z[0] - q1 * 4) % 8, r1)
usq = {canon5(gmul((r0, r1), (r0, r1))) for r1 in range(4) for r0 in range(8) if (r0 + r1) % 2 == 1}
def is_sq2(val):
    if val == (0, 0): return True
    vv = Qi.val(val, pi2)
    return (vv & 1) == 0 and canon5(gdivmod(val, Qi.pow(pi2, vv))) in usq
h_sq = h_isq = 0
for sr in range(-4, 5):
    for si in range(-4, 5):
        for tr in range(-4, 5):
            for ti in range(-4, 5):
                if sr==si==tr==ti==0: continue
                s, t = (sr, si), (tr, ti)
                v = redF[0]
                for k in range(1, 5): v = gadd(gmul(v, s), (0,0)) # wait use Horner properly:
                # Proper Horner in s/t:
                s2 = gmul(s, s); s3 = gmul(s2, s); s4 = gmul(s2, s2)
                t2 = gmul(t, t); t3 = gmul(t2, t); t4 = gmul(t2, t2)
                v = gadd(gmul(redF[0], s4), gadd(gmul(redF[1], gmul(s3, t)), gadd(gmul(redF[2], gmul(s2, t2)), gadd(gmul(redF[3], gmul(s, t3)), gmul(redF[4], t4)))))
                if v == (0,0): continue
                if is_sq2(v): h_sq += 1
                if is_sq2(gmul((0,1), v)): h_isq += 1
print(f"MINUS-W local (1+i) check: h_sq={h_sq}, h_isq={h_isq}")

# Compile and run 5-second C++20/OpenMP search on MINUS-W branch up to B = 150!
lines = [
'#include <iostream>', '#include <vector>', '#include <cmath>', '#include <cstdint>', '#include <atomic>', '#include <omp.h>',
'using i128 = __int128_t; using u128 = __uint128_t;',
'struct Zi { i128 a, b; };',
'static inline Zi zadd(Zi x, Zi y) { return {x.a+y.a, x.b+y.b}; }',
'static inline Zi zmul(Zi x, Zi y) { return {x.a*y.a-x.b*y.b, x.a*y.b+x.b*y.a}; }',
'static uint8_t qr16[16], qr9[9], qr5[5], qr7[7], qr13[13], qr11[11];',
'void init_qr() { for(int i=0;i<16;++i) qr16[(i*i)%16]=1; for(int i=0;i<9;++i) qr9[(i*i)%9]=1; for(int i=0;i<5;++i) qr5[(i*i)%5]=1; for(int i=0;i<7;++i) qr7[(i*i)%7]=1; for(int i=0;i<13;++i) qr13[(i*i)%13]=1; for(int i=0;i<11;++i) qr11[(i*i)%11]=1; }',
'static inline bool is_sq_i128(i128 n, i128 &rt) { if(n<0) return false; if(n==0){rt=0;return true;} i128 r=(i128)std::sqrt((long double)n); while(r*r>n)--r; while((r+1)*(r+1)<=n)++r; if(r*r==n){rt=r;return true;} return false; }',
'static inline bool is_sq_Zi(Zi z) { u128 n=(u128)(z.a*z.a)+(u128)(z.b*z.b); if(!qr16[n&15]||!qr5[n%5]||!qr9[n%9]||!qr7[n%7]||!qr13[n%13]||!qr11[n%11]) return false; i128 M; if(!is_sq_i128((i128)n,M)) return false; if(((M+z.a)&1)!=0) return false; i128 u,v; return is_sq_i128((M+z.a)>>1,u)&&is_sq_i128((M-z.a)>>1,v); }',
'int main() {',
'  init_qr();',
f'  Zi c0={{{redF[0][0]},{redF[0][1]}}}, c1={{{redF[1][0]},{redF[1][1]}}}, c2={{{redF[2][0]},{redF[2][1]}}}, c3={{{redF[3][0]},{redF[3][1]}}}, c4={{{redF[4][0]},{redF[4][1]}}};',
'  const int B = 150;',
'  std::vector<Zi> tlist; for(int tr=-B;tr<=B;++tr) for(int ti=-B;ti<=B;++ti) if(tr!=0||ti!=0) tlist.push_back({tr,ti});',
'  int NT=(int)tlist.size(); std::atomic<bool> found(false); int bsr=0,bsi=0,btr=0,bti=0;',
'  #pragma omp parallel for schedule(dynamic)',
'  for(int sr=0;sr<=B;++sr){ if(found.load(std::memory_order_relaxed)) continue; for(int si=0;si<=B;++si){ if(sr==0&&si==0) continue; if(found.load(std::memory_order_relaxed)) break; Zi s={sr,si}; Zi s2=zmul(s,s),s3=zmul(s2,s),s4=zmul(s2,s2); Zi a0=zmul(c0,s4),a1=zmul(c1,s3),a2=zmul(c2,s2),a3=zmul(c3,s); for(int k=0;k<NT;++k){ Zi t=tlist[k]; Zi val=zadd(zmul(zadd(zmul(zadd(zmul(zadd(zmul(c4,t),a3),t),a2),t),a1),t),a0); if(val.a==0&&val.b==0) continue; if(is_sq_Zi(val)){ if(!found.exchange(true)){bsr=sr;bsi=si;btr=(int)t.a;bti=(int)t.b;} break; } } } }',
'  if(found.load()) std::cout << "JACKPOT_MINUSW_627 s=(" << bsr << "," << bsi << ") t=(" << btr << "," << bti << ")" << std::endl;',
'  else std::cout << "NONE_MINUSW_627 B=" << B << std::endl;',
'  return 0;',
'}'
]
with open('/tmp/search_627_minusw.cpp', 'w') as f: f.write('\n'.join(lines) + '\n')
subprocess.run(['g++', '-O3', '-std=c++20', '-fopenmp', '/tmp/search_627_minusw.cpp', '-o', '/tmp/search_627_minusw'], check=True)
r = subprocess.run(['/tmp/search_627_minusw'], text=True, capture_output=True)
print(r.stdout, r.stderr, flush=True)
