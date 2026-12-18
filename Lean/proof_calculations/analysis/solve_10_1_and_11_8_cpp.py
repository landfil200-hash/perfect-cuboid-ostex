#!/usr/bin/env python3
"""
100% AUTOMATED EXACT SELMER + C++20/OPENMP GENERATOR FINDER FOR:
  1. Fiber (10, 1) [S=101] over K = Q(sqrt(101)), mu = (10, 2):
       Dual E': Y^2 = X*(X + (-90, -20))*(X + (0, -2)) = X*(X^2 + (-90,-22)*X + (1000, 220))
     Computes exact Sel^2(Dual E' / K) across ALL 3 centers + unit-balanced scaling -> compiles C++20/OpenMP!
  2. Fiber (11, 8) [S=185] over K = Q(sqrt(-11)), Orbit B:
       mu = (14, -1):  E: W^2 = U*(U^2 + (-128, 432)*U + (-139346, 19494))
       mu = (-14, 1):  E: W^2 = U*(U^2 + (128, -432)*U + (-139346, 19494))
     Computes exact S1, S2 + PARI/GP rootno/conductor -> compiles C++20/OpenMP!
"""
import math, subprocess, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from certify_partial2tor_quad_chabauty import QuadPartial2TorChabauty


def get_exact_selmer_list(K: QuadUFD, aa, bb):
    aa, bb = K.minimize_ab(aa, bb)
    facs_b, _ = K.factor(bb)
    gens = list(K.unit_gens) + list(facs_b.keys())
    disc_q = K.sub(K.mul(aa, aa), K.mul((4, 0), bb))
    bad_norm = abs(K.norm(bb)) * abs(K.norm(disc_q))
    odd_primes = []
    for p in sorted(sp.factorint(bad_norm).keys()):
        if p == 2: continue
        for pi, qn in K.primes_above(p):
            if K.val(bb, pi) > 0 or K.val(disc_q, pi) > 0:
                odd_primes.append((pi, qn))
    sols = []
    for mask in range(1 << len(gens)):
        d = (1, 0)
        for bit in range(len(gens)):
            if (mask >> bit) & 1:
                d = K.mul(d, gens[bit])
        b2 = K.div_exact(bb, d)
        if b2 is None: continue
        if not K._local_solvable_2_and_real(d, aa, b2): continue
        ok = True
        for pi, qn in odd_primes:
            if not K._local_solvable_odd(d, aa, b2, pi, qn):
                ok = False; break
        if ok:
            sols.append((d, b2))
    return aa, bb, sols


def run_10_1_mu10_2():
    print("=" * 88)
    print("1. FIBER (10, 1) mu = (10, 2) OVER K = Q(sqrt(101)) — EXACT 3-CENTER DUAL E' C++20 SEARCH")
    print("=" * 88, flush=True)
    K = QuadUFD(101)
    R1, R2 = (-90, -20), (0, -2)
    # Unit-balance (R1, R2) by eps^{2k} for k=-1:
    eps = (9, 2)
    eps_inv = K.neg(K.conj(eps))
    # Build all 3 centers of Dual E': Y^2 = X*(X+R1)*(X+R2)
    centers = [
        ("C0", (0, 0), R1, R2),
        ("C1", R1, K.neg(R1), K.sub(R2, R1)),
        ("C2", R2, K.neg(R2), K.sub(R1, R2)),
    ]
    quartics = []
    for cname, sh, s1, s2 in centers:
        aa = K.add(s1, s2); bb = K.mul(s1, s2)
        # Try k in (-1, 0, 1) to pick best balanced model!
        best = None
        for k in range(-2, 3):
            uk = K.pow(eps, 2*k) if k >= 0 else K.pow(eps_inv, -2*k)
            uk2 = K.mul(uk, uk)
            ak = K.mul(aa, uk); bk = K.mul(bb, uk2)
            sc = sum(abs(z) for z in K.real_emb(ak)) + math.sqrt(sum(abs(z) for z in K.real_emb(bk)))
            if best is None or sc < best[0]:
                best = (sc, k, uk, ak, bk)
        _, bk_exp, uk, ak, bk = best
        ak_m, bk_m, sols = get_exact_selmer_list(K, ak, bk)
        print(f"  {cname} (k={bk_exp}): ak={ak_m}, bk={bk_m} | |Sel|={len(sols)}", flush=True)
        for idx, (d, b2) in enumerate(sols):
            # Also unit-balance (d, b2) -> (d*eps^{2j}, b2*eps^{-2j})!
            best_j = None
            for j in range(-3, 4):
                ej = K.pow(eps, 2*j) if j >= 0 else K.pow(eps_inv, -2*j)
                ej_i = K.pow(eps_inv, 2*j) if j >= 0 else K.pow(eps, -2*j)
                dj = K.mul(d, ej); b2j = K.mul(b2, ej_i)
                ed = K.real_emb(dj); eb = K.real_emb(b2j)
                sc_j = max(abs(ed[0]), abs(ed[1]), abs(eb[0]), abs(eb[1]))
                if best_j is None or sc_j < best_j[0]:
                    best_j = (sc_j, dj, b2j)
            _, dj, b2j = best_j
            quartics.append((f"{cname}_k{bk_exp}_d{idx}", dj, ak_m, b2j, bk_exp, sh))
            print(f"    d={dj}, b2={b2j}")

    # Generate C++20 code and run!
    cpp = r"""
#include <iostream>
#include <vector>
#include <cmath>
#include <cstdint>
#include <algorithm>
#include <atomic>
#include <omp.h>
using i64 = long long; using i128 = __int128_t;
struct OK { i64 a, b; };
struct OK128 { i128 a, b; };
static inline OK128 to128(OK x) { return {x.a, x.b}; }
static inline OK128 ok_add(OK128 x, OK128 y) { return {x.a+y.a, x.b+y.b}; }
static inline OK128 ok_mul(OK128 x, OK128 y) { return {x.a*y.a + 25*x.b*y.b, x.a*y.b + x.b*y.a + x.b*y.b}; }
static bool exact_sqrt_ok128(OK128 val, OK &rt_out) {
    static const long double S101 = std::sqrt(101.0L), TH1 = (1.0L+S101)*0.5L, TH2 = (1.0L-S101)*0.5L;
    long double e1 = (long double)val.a + (long double)val.b * TH1;
    long double e2 = (long double)val.a + (long double)val.b * TH2;
    if (e1 < -1e-6L || e2 < -1e-6L) return false;
    long double r1 = std::sqrt(std::max(0.0L, e1)), r2 = std::sqrt(std::max(0.0L, e2));
    for (int sgn : {1, -1}) {
        long double u2 = sgn * r2;
        i64 b = llround((r1 - u2) / S101), a = llround(r1 - b * TH1);
        OK cand{a, b}; OK128 sq = ok_mul(to128(cand), to128(cand));
        if (sq.a == val.a && sq.b == val.b) { rt_out = cand; return true; }
    }
    return false;
}
struct ModF {
    int p, rth, b1m, am, b2m; uint8_t qr[128];
    void init(int prime, int r, OK b1, OK a, OK b2) {
        p = prime; rth = r;
        for(int i=0;i<p;++i) qr[i]=0;
        for(int i=0;i<p;++i) qr[(i*i)%p]=1;
        b1m=ev(b1); am=ev(a); b2m=ev(b2);
    }
    inline int ev(OK x) const { i64 v = (x.a%p) + (x.b%p)*rth; v %= p; return (int)(v<0?v+p:v); }
};
static std::vector<OK> gen_ok(long double max_t2) {
    int lim_b = (int)std::sqrt(2.0L * max_t2 / 101.0L) + 1;
    std::vector<std::pair<i64, OK>> tmp;
    for (int b = -lim_b; b <= lim_b; ++b) {
        long double rem = 2.0L * max_t2 - 101.0L * (long double)b * b;
        if (rem < 0) continue;
        int ra = (int)(std::sqrt(rem)*0.5L) + 2, ca = -(b/2);
        for (int a = ca - ra; a <= ca + ra; ++a) {
            if (a==0 && b==0) continue;
            i64 t2 = 2LL*a*a + 2LL*a*b + 51LL*b*b;
            if (t2 > (i64)max_t2) continue;
            if (a < 0 || (a == 0 && b < 0)) continue;
            tmp.push_back({t2, {a, b}});
        }
    }
    std::sort(tmp.begin(), tmp.end(), [](const auto &x, const auto &y){ return x.first < y.first; });
    std::vector<OK> out; out.reserve(tmp.size());
    for (auto &kv : tmp) out.push_back(kv.second);
    return out;
}
static void search_q(const char* name, OK b1, OK a, OK b2, const std::vector<OK> &U, const std::vector<OK> &V) {
    const int primes[6] = {13, 17, 19, 23, 31, 37};
    ModF F[12]; int nf = 0;
    for (int j=0;j<6;++j) {
        int p = primes[j];
        for (int r=0;r<p;++r) if ((r*r - r - 25)%p == 0) F[nf++].init(p, r, b1, a, b2);
    }
    size_t nU = U.size(), nV = V.size();
    std::vector<uint8_t> u2m(nf*nU), u4m(nf*nU);
    for (int f=0;f<nf;++f) { int p=F[f].p; for(size_t i=0;i<nU;++i){ int um=F[f].ev(U[i]), u2=(um*um)%p; u2m[f*nU+i]=u2; u4m[f*nU+i]=(u2*u2)%p; } }
    std::atomic<int> hits{0};
    OK128 b1_128=to128(b1), a_128=to128(a), b2_128=to128(b2);
    #pragma omp parallel for schedule(dynamic, 4)
    for (size_t vi=0; vi<nV; ++vi) {
        if (hits.load(std::memory_order_relaxed) >= 4) continue;
        OK vv = V[vi];
        int av2[12], b2v4[12];
        for(int f=0;f<nf;++f){ int p=F[f].p, vm=F[f].ev(vv), v2=(vm*vm)%p, v4=(v2*v2)%p; av2[f]=(F[f].am*v2)%p; b2v4[f]=(F[f].b2m*v4)%p; }
        for (size_t ui=0; ui<nU; ++ui) {
            bool ok = true;
            for(int f=0;f<nf;++f){ int p=F[f].p; if(!F[f].qr[(F[f].b1m*u4m[f*nU+ui]+av2[f]*u2m[f*nU+ui]+b2v4[f])%p]){ok=false;break;} }
            if (!ok) continue;
            OK uu = U[ui];
            OK128 u2=ok_mul(to128(uu),to128(uu)), u4=ok_mul(u2,u2), v2=ok_mul(to128(vv),to128(vv)), v4=ok_mul(v2,v2);
            OK128 val=ok_add(ok_mul(b1_128,u4), ok_add(ok_mul(a_128,ok_mul(u2,v2)), ok_mul(b2_128,v4)));
            OK rt{};
            if (exact_sqrt_ok128(val, rt) && !(rt.a==0 && rt.b==0)) {
                int h = hits.fetch_add(1);
                #pragma omp critical
                { if (h < 4) std::cout << "HIT " << name << " b1=(" << b1.a << "," << b1.b << ") u=(" << uu.a << "," << uu.b << ") v=(" << vv.a << "," << vv.b << ") w=(" << rt.a << "," << rt.b << ")" << std::endl; }
                if (h+1 >= 4) break;
            }
        }
    }
}
int main() {
    auto U = gen_ok(80000.0L);
    auto V = gen_ok(20000.0L);
    std::cout << "10_1 search |U|=" << U.size() << " x |V|=" << V.size() << std::endl;
"""
    for nm, dj, ak_m, b2j, _, _ in quartics:
        cpp += f'    search_q("{nm}", {{{dj[0]},{dj[1]}}}, {{{ak_m[0]},{ak_m[1]}}}, {{{b2j[0]},{b2j[1]}}}, U, V);\n'
    cpp += "    return 0;\n}\n"
    with open("/tmp/search_10_1_exact.cpp", "w") as f:
        f.write(cpp)
    subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", "-fopenmp", "/tmp/search_10_1_exact.cpp", "-o", "/tmp/search_10_1_exact"], check=True)
    r = subprocess.run(["/tmp/search_10_1_exact"], text=True, capture_output=True)
    print(r.stdout, r.stderr, flush=True)


def run_11_8_orbitB():
    print("\n" + "=" * 88)
    print("2. FIBER (11, 8) ORBIT B OVER K = Q(sqrt(-11)) — EXACT SELMER + C++20 SEARCH")
    print("=" * 88, flush=True)
    K = QuadUFD(-11)
    # Build curves for mu = (14, -1) and (-14, 1) (other 2 are their complex conjugates!)
    rk_num = (-4, 8)
    quartics = []
    for mu in [(14, -1), (-14, 1)]:
        md = mu
        c0_raw = K.mul((2, 0), md)
        A_raw = K.mul((4, 0), K.mul(rk_num, md))
        B_raw = K.mul((2 * (-9 - 2*176), 0), K.mul(md, md))
        facs_c0, _ = K.factor(c0_raw)
        sc = (1, 0)
        for pi, ex in facs_c0.items():
            if ex // 2 > 0: sc = K.mul(sc, K.pow(pi, ex // 2))
        sc2 = K.mul(sc, sc)
        A_K = K.div_exact(A_raw, sc2)
        B_K = K.div_exact(B_raw, K.mul(sc2, sc2))
        Ah = K.mul((-2, 0), A_K)
        Bh = K.sub(K.mul(A_K, A_K), K.mul((4, 0), B_K))
        a1, b1, s1 = get_exact_selmer_list(K, A_K, B_K)
        a2, b2, s2 = get_exact_selmer_list(K, Ah, Bh)
        # Also query PARI/GP rootno and conductor norm!
        gp_code = f"""{{
nf = nfinit(y^2 - y + 3);
w = Mod(y, y^2 - y + 3);
E = ellinit([0, ({A_K[0]})+({A_K[1]})*w, 0, ({B_K[0]})+({B_K[1]})*w, 0], nf);
gred = ellglobalred(E);
print("NORM=", idealnorm(nf, gred[1]), " ROOTNO=", ellrootno(E));
}}
quit;
"""
        gp = subprocess.run(["gp", "-q"], input=gp_code, text=True, capture_output=True, timeout=30)
        print(f"  mu={mu}: A_K={A_K}, B_K={B_K} | |S1|={len(s1)}, |S2|={len(s2)} | GP: {gp.stdout.strip()}", flush=True)
        for idx, (d, bb2) in enumerate(s1):
            quartics.append((f"m{mu[0]}_{mu[1]}_E_d{idx}", d, a1, bb2))
            print(f"    E   d={d}, b2={bb2}")
        for idx, (d, bb2) in enumerate(s2):
            quartics.append((f"m{mu[0]}_{mu[1]}_Eh_d{idx}", d, a2, bb2))
            print(f"    E'  d={d}, b2={bb2}")

    # Compile and run C++20/OpenMP search over O_{Q(sqrt(-11))} (norm <= 30000 -> ~6000 x 2500 pairs in 2s!)
    cpp = r"""
#include <iostream>
#include <vector>
#include <cmath>
#include <cstdint>
#include <algorithm>
#include <atomic>
#include <omp.h>
using i64 = long long; using i128 = __int128_t;
struct OK { i64 a, b; }; // w^2 = w - 3
struct OK128 { i128 a, b; };
static inline OK128 to128(OK x) { return {x.a, x.b}; }
static inline OK128 ok_add(OK128 x, OK128 y) { return {x.a+y.a, x.b+y.b}; }
static inline OK128 ok_mul(OK128 x, OK128 y) { return {x.a*y.a - 3*x.b*y.b, x.a*y.b + x.b*y.a + x.b*y.b}; }
static bool exact_sqrt_ok128(OK128 val, OK &rt_out) {
    static const long double S11 = std::sqrt(11.0L);
    // z = (a + b/2) + i*(b*S11/2)
    long double re = (long double)val.a + 0.5L*(long double)val.b;
    long double im = 0.5L*S11*(long double)val.b;
    long double m = std::hypot(re, im);
    long double wr = std::sqrt(std::max(0.0L, (m + re)*0.5L));
    long double wi = std::sqrt(std::max(0.0L, (m - re)*0.5L));
    if (im < 0) wi = -wi;
    i64 b = llround(2.0L * wi / S11);
    i64 a = llround(wr - 0.5L * b);
    OK cand{a, b}; OK128 sq = ok_mul(to128(cand), to128(cand));
    if (sq.a == val.a && sq.b == val.b) { rt_out = cand; return true; }
    return false;
}
struct ModF {
    int p, rth, b1m, am, b2m; uint8_t qr[128];
    void init(int prime, int r, OK b1, OK a, OK b2) {
        p = prime; rth = r;
        for(int i=0;i<p;++i) qr[i]=0;
        for(int i=0;i<p;++i) qr[(i*i)%p]=1;
        b1m=ev(b1); am=ev(a); b2m=ev(b2);
    }
    inline int ev(OK x) const { i64 v = (x.a%p) + (x.b%p)*rth; v %= p; return (int)(v<0?v+p:v); }
};
static std::vector<OK> gen_ok(int max_n) {
    int lim_b = (int)std::sqrt(max_n / 2.7) + 1;
    std::vector<std::pair<int, OK>> tmp;
    for (int b = -lim_b; b <= lim_b; ++b) {
        double rem = max_n - 2.75 * b * b;
        if (rem < 0) continue;
        int ra = (int)std::sqrt(rem) + 2, ca = -(b/2);
        for (int a = ca - ra; a <= ca + ra; ++a) {
            int n = a*a + a*b + 3*b*b;
            if (n <= 0 || n > max_n) continue;
            if (a < 0 || (a == 0 && b < 0)) continue;
            tmp.push_back({n, {a, b}});
        }
    }
    std::sort(tmp.begin(), tmp.end(), [](const auto &x, const auto &y){ return x.first < y.first; });
    std::vector<OK> out; out.reserve(tmp.size());
    for (auto &kv : tmp) out.push_back(kv.second);
    return out;
}
static void search_q(const char* name, OK b1, OK a, OK b2, const std::vector<OK> &U, const std::vector<OK> &V) {
    const int primes[6] = {23, 31, 47, 53, 59, 67};
    ModF F[12]; int nf = 0;
    for (int j=0;j<6;++j) {
        int p = primes[j];
        for (int r=0;r<p;++r) if ((r*r - r + 3)%p == 0) F[nf++].init(p, r, b1, a, b2);
    }
    size_t nU = U.size(), nV = V.size();
    std::vector<uint8_t> u2m(nf*nU), u4m(nf*nU);
    for (int f=0;f<nf;++f) { int p=F[f].p; for(size_t i=0;i<nU;++i){ int um=F[f].ev(U[i]), u2=(um*um)%p; u2m[f*nU+i]=u2; u4m[f*nU+i]=(u2*u2)%p; } }
    std::atomic<int> hits{0};
    OK128 b1_128=to128(b1), a_128=to128(a), b2_128=to128(b2);
    #pragma omp parallel for schedule(dynamic, 4)
    for (size_t vi=0; vi<nV; ++vi) {
        if (hits.load(std::memory_order_relaxed) >= 4) continue;
        OK vv = V[vi];
        int av2[12], b2v4[12];
        for(int f=0;f<nf;++f){ int p=F[f].p, vm=F[f].ev(vv), v2=(vm*vm)%p, v4=(v2*v2)%p; av2[f]=(F[f].am*v2)%p; b2v4[f]=(F[f].b2m*v4)%p; }
        for (size_t ui=0; ui<nU; ++ui) {
            bool ok = true;
            for(int f=0;f<nf;++f){ int p=F[f].p; if(!F[f].qr[(F[f].b1m*u4m[f*nU+ui]+av2[f]*u2m[f*nU+ui]+b2v4[f])%p]){ok=false;break;} }
            if (!ok) continue;
            OK uu = U[ui];
            OK128 u2=ok_mul(to128(uu),to128(uu)), u4=ok_mul(u2,u2), v2=ok_mul(to128(vv),to128(vv)), v4=ok_mul(v2,v2);
            OK128 val=ok_add(ok_mul(b1_128,u4), ok_add(ok_mul(a_128,ok_mul(u2,v2)), ok_mul(b2_128,v4)));
            OK rt{};
            if (exact_sqrt_ok128(val, rt) && !(rt.a==0 && rt.b==0)) {
                int h = hits.fetch_add(1);
                #pragma omp critical
                { if (h < 4) std::cout << "HIT " << name << " b1=(" << b1.a << "," << b1.b << ") u=(" << uu.a << "," << uu.b << ") v=(" << vv.a << "," << vv.b << ") w=(" << rt.a << "," << rt.b << ")" << std::endl; }
                if (h+1 >= 4) break;
            }
        }
    }
}
int main() {
    auto U = gen_ok(40000);
    auto V = gen_ok(10000);
    std::cout << "11_8 OrbitB search |U|=" << U.size() << " x |V|=" << V.size() << std::endl;
"""
    for nm, d, aa, bb2 in quartics:
        cpp += f'    search_q("{nm}", {{{d[0]},{d[1]}}}, {{{aa[0]},{aa[1]}}}, {{{bb2[0]},{bb2[1]}}}, U, V);\n'
    cpp += "    return 0;\n}\n"
    with open("/tmp/search_11_8_orbB.cpp", "w") as f:
        f.write(cpp)
    subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", "-fopenmp", "/tmp/search_11_8_orbB.cpp", "-o", "/tmp/search_11_8_orbB"], check=True)
    r = subprocess.run(["/tmp/search_11_8_orbB"], text=True, capture_output=True)
    print(r.stdout, r.stderr, flush=True)


if __name__ == "__main__":
    run_10_1_mu10_2()
    run_11_8_orbitB()
