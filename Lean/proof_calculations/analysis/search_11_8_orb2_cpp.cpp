// Fast C++20/OpenMP 4D Biquadratic Quartic Finder over O_L = Z[(1+sqrt(-11))/2][i], L = Q(i, sqrt(11))!
// Finds the SINGLE missing generator P_2 on Orb2 of fiber (11, 8) [S = 185, q = 11],
// where Full Sel^2(Orb2 / L) has EXACT rank_ub = 2 < 4 = [L : Q]!!
// O_L basis: (a + b*th) + (c + d*th)*i,  where th^2 = th - 3, i^2 = -1.
// T2(a,b,c,d) = |z1|^2 + |z2|^2 = 2*a^2 + 2*a*b + 6*b^2 + 2*c^2 + 2*c*d + 6*d^2 (EXACT INTEGER!).
// Totally split primes in L = Q(i, sqrt(11)): p = 1 mod 4 AND (-11/p) = +1:
//   p in {37, 53, 89, 97} -> 4 primes x 4 embeddings = 16 independent F_p QR filters!

#include <iostream>
#include <vector>
#include <cmath>
#include <cstdint>
#include <algorithm>
#include <atomic>
#include <omp.h>

using i64 = long long;
using i128 = __int128_t;

struct OL { i64 a, b, c, d; };
struct OL128 { i128 a, b, c, d; };

static inline OL128 to128(OL x) { return {x.a, x.b, x.c, x.d}; }
static inline OL128 ol128_add(OL128 x, OL128 y) { return {x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d}; }
// th^2 = th - 3 => n_th = 3, tr_th = 1: (a + b*th)(c + d*th) = (ac - 3bd) + (ad + bc + bd)*th
static inline OL128 ol128_mul(OL128 x, OL128 y) {
    i128 bd0 = x.b*y.b, bd1 = x.d*y.d, bd2 = x.b*y.d, bd3 = x.d*y.b;
    i128 p0a = x.a*y.a - 3*bd0, p0b = x.a*y.b + x.b*y.a + bd0;
    i128 p1a = x.c*y.c - 3*bd1, p1b = x.c*y.d + x.d*y.c + bd1;
    i128 q0a = x.a*y.c - 3*bd2, q0b = x.a*y.d + x.b*y.c + bd2;
    i128 q1a = x.c*y.a - 3*bd3, q1b = x.c*y.b + x.d*y.a + bd3;
    return {p0a - p1a, p0b - p1b, q0a + q1a, q0b + q1b};
}

// Exact sqrt in O_L (q = 11) via complex embeddings (z1, z2):
//   th1 = (1 + i*sqrt(11))/2, th2 = (1 - i*sqrt(11))/2
//   z1 = (a + b/2 - d*s11/2) + i*(c + d/2 + b*s11/2)
//   z2 = (a + b/2 + d*s11/2) + i*(c + d/2 - b*s11/2)
//   So: z1.real + z2.real = 2*a + b,   z2.real - z1.real = d*s11
//       z1.imag + z2.imag = 2*c + d,   z1.imag - z2.imag = b*s11!!
static bool exact_sqrt_ol128(OL128 val, OL &root_out) {
    static const long double S11 = std::sqrt(11.0L);
    long double r1 = (long double)val.a + 0.5L*(long double)val.b - 0.5L*S11*(long double)val.d;
    long double i1 = (long double)val.c + 0.5L*(long double)val.d + 0.5L*S11*(long double)val.b;
    long double r2 = (long double)val.a + 0.5L*(long double)val.b + 0.5L*S11*(long double)val.d;
    long double i2 = (long double)val.c + 0.5L*(long double)val.d - 0.5L*S11*(long double)val.b;
    long double m1 = std::hypot(r1, i1);
    long double w1r = std::sqrt(std::max(0.0L, (m1 + r1) * 0.5L));
    long double w1i = std::sqrt(std::max(0.0L, (m1 - r1) * 0.5L));
    if (i1 < 0) w1i = -w1i;
    long double m2 = std::hypot(r2, i2);
    long double w2r = std::sqrt(std::max(0.0L, (m2 + r2) * 0.5L));
    long double w2i = std::sqrt(std::max(0.0L, (m2 - r2) * 0.5L));
    if (i2 < 0) w2i = -w2i;
    for (int sgn : {1, -1}) {
        long double u2r = sgn * w2r, u2i = sgn * w2i;
        i64 dd = llround((u2r - w1r) / S11);
        i64 bb = llround((w1i - u2i) / S11);
        i64 aa = llround((w1r + u2r - bb) * 0.5L);
        i64 cc = llround((w1i + u2i - dd) * 0.5L);
        OL cand{aa, bb, cc, dd};
        OL128 sq = ol128_mul(to128(cand), to128(cand));
        if (sq.a == val.a && sq.b == val.b && sq.c == val.c && sq.d == val.d) {
            root_out = cand;
            return true;
        }
    }
    return false;
}

struct ModFilter {
    int p, r_i, r_th;
    int b1m, am, b2m;
    uint8_t is_qr[128];
    void init(int prime, int ri, int rth, OL b1, OL a, OL b2) {
        p = prime; r_i = ri; r_th = rth;
        for (int k = 0; k < p; ++k) is_qr[k] = 0;
        for (int k = 0; k < p; ++k) is_qr[(k * k) % p] = 1;
        b1m = eval_mod(b1); am = eval_mod(a); b2m = eval_mod(b2);
    }
    inline int eval_mod(OL x) const {
        i64 v = (x.a % p) + (x.b % p) * r_th + ((x.c % p) + (x.d % p) * r_th) * r_i;
        v %= p;
        return (int)(v < 0 ? v + p : v);
    }
};

// Verify roots mod p in {53, 89, 97, 113} (skip 37 since 37 | disc(11, 8)!):
//   53: 23^2 = 529 = -1 mod 53; (-11) = 42 = 22^2? Check: 22^2=484=7 (no); 42: 19^2=361=43; 20^2=400=29;
//   Compute ri and rth dynamically at startup so ZERO arithmetic typos!
static void find_roots_mod_p(int p, int &ri_out, int &rth_out) {
    ri_out = -1; rth_out = -1;
    for (int x = 1; x < p; ++x) {
        if ((x * x + 1) % p == 0) { ri_out = x; break; }
    }
    for (int x = 0; x < p; ++x) {
        if ((x * x - x + 3) % p == 0) { rth_out = x; break; }
    }
}

static void solve_quartic(const char* name, OL b1, OL a, OL b2, int max_u_t2, int max_v_t2) {
    const int primes[4] = {53, 89, 97, 113};
    ModFilter F[16];
    int nf = 0;
    for (int j = 0; j < 4; ++j) {
        int p = primes[j], ri, rth;
        find_roots_mod_p(p, ri, rth);
        int rth2 = (1 - rth + p) % p;
        int ri2  = p - ri;
        F[nf++].init(p, ri,  rth,  b1, a, b2);
        F[nf++].init(p, ri2, rth,  b1, a, b2);
        F[nf++].init(p, ri,  rth2, b1, a, b2);
        F[nf++].init(p, ri2, rth2, b1, a, b2);
    }

    auto gen_els = [](int max_t2) {
        std::vector<std::pair<int, OL>> tmp;
        int lim_b = (int)std::sqrt(max_t2 / 5.5) + 1;
        int lim_a = (int)std::sqrt(max_t2 / 1.5) + 1;
        for (int b = -lim_b; b <= lim_b; ++b) {
            for (int a = -lim_a; a <= lim_a; ++a) {
                int t_ab = 2*a*a + 2*a*b + 6*b*b;
                if (t_ab > max_t2) continue;
                int rem = max_t2 - t_ab;
                int lim_d = (int)std::sqrt(rem / 5.5) + 1;
                int lim_c = (int)std::sqrt(rem / 1.5) + 1;
                for (int d = -lim_d; d <= lim_d; ++d) {
                    for (int c = -lim_c; c <= lim_c; ++c) {
                        int t2 = t_ab + 2*c*c + 2*c*d + 6*d*d;
                        if (t2 == 0 || t2 > max_t2) continue;
                        if (a < 0 || (a == 0 && b < 0) || (a == 0 && b == 0 && (c < 0 || (c == 0 && d < 0))))
                            continue;
                        tmp.push_back({t2, {a, b, c, d}});
                    }
                }
            }
        }
        std::sort(tmp.begin(), tmp.end(), [](const auto &x, const auto &y){ return x.first < y.first; });
        std::vector<OL> out;
        out.reserve(tmp.size());
        for (auto &kv : tmp) out.push_back(kv.second);
        return out;
    };

    auto U_els = gen_els(max_u_t2);
    auto V_els = gen_els(max_v_t2);
    std::cout << "=== Searching " << name << ": |U|=" << U_els.size() << " (T2<=" << max_u_t2
              << ") x |V|=" << V_els.size() << " (T2<=" << max_v_t2 << ") ===" << std::endl;

    size_t nU = U_els.size(), nV = V_els.size();
    std::vector<uint8_t> u2m(16 * nU), u4m(16 * nU);
    for (int f = 0; f < 16; ++f) {
        int p = F[f].p;
        for (size_t i = 0; i < nU; ++i) {
            int um = F[f].eval_mod(U_els[i]);
            int u2 = (um * um) % p;
            int u4 = (u2 * u2) % p;
            u2m[f * nU + i] = (uint8_t)u2;
            u4m[f * nU + i] = (uint8_t)u4;
        }
    }

    std::atomic<bool> found{false};
    OL ans_u{}, ans_v{}, ans_w{};
    OL128 b1_128 = to128(b1), a_128 = to128(a), b2_128 = to128(b2);

    #pragma omp parallel for schedule(dynamic, 4)
    for (size_t vi = 0; vi < nV; ++vi) {
        if (found.load(std::memory_order_relaxed)) continue;
        OL vv = V_els[vi];
        int av2_m[16], b2v4_m[16];
        for (int f = 0; f < 16; ++f) {
            int p = F[f].p;
            int vm = F[f].eval_mod(vv);
            int v2 = (vm * vm) % p;
            int v4 = (v2 * v2) % p;
            av2_m[f]  = (F[f].am  * v2) % p;
            b2v4_m[f] = (F[f].b2m * v4) % p;
        }
        const uint8_t* u2_0 = &u2m[0*nU]; const uint8_t* u4_0 = &u4m[0*nU];
        const uint8_t* u2_1 = &u2m[1*nU]; const uint8_t* u4_1 = &u4m[1*nU];
        const uint8_t* u2_2 = &u2m[2*nU]; const uint8_t* u4_2 = &u4m[2*nU];
        const uint8_t* u2_3 = &u2m[3*nU]; const uint8_t* u4_3 = &u4m[3*nU];
        int p0=F[0].p, b1_0=F[0].b1m, av2_0=av2_m[0], b2v4_0=b2v4_m[0];
        int p1=F[1].p, b1_1=F[1].b1m, av2_1=av2_m[1], b2v4_1=b2v4_m[1];
        int p2=F[2].p, b1_2=F[2].b1m, av2_2=av2_m[2], b2v4_2=b2v4_m[2];
        int p3=F[3].p, b1_3=F[3].b1m, av2_3=av2_m[3], b2v4_3=b2v4_m[3];
        const uint8_t* qr0=F[0].is_qr; const uint8_t* qr1=F[1].is_qr;
        const uint8_t* qr2=F[2].is_qr; const uint8_t* qr3=F[3].is_qr;

        for (size_t ui = 0; ui < nU; ++ui) {
            if (!qr0[(b1_0*u4_0[ui] + av2_0*u2_0[ui] + b2v4_0) % p0]) continue;
            if (!qr1[(b1_1*u4_1[ui] + av2_1*u2_1[ui] + b2v4_1) % p1]) continue;
            if (!qr2[(b1_2*u4_2[ui] + av2_2*u2_2[ui] + b2v4_2) % p2]) continue;
            if (!qr3[(b1_3*u4_3[ui] + av2_3*u2_3[ui] + b2v4_3) % p3]) continue;
            bool ok = true;
            for (int f = 4; f < 16; ++f) {
                int p = F[f].p;
                int v_mod = (F[f].b1m*u4m[f*nU + ui] + av2_m[f]*u2m[f*nU + ui] + b2v4_m[f]) % p;
                if (!F[f].is_qr[v_mod]) { ok = false; break; }
            }
            if (!ok) continue;
            OL uu = U_els[ui];
            OL128 u2 = ol128_mul(to128(uu), to128(uu)), u4 = ol128_mul(u2, u2);
            OL128 v2 = ol128_mul(to128(vv), to128(vv)), v4 = ol128_mul(v2, v2);
            OL128 val = ol128_add(ol128_mul(b1_128, u4), ol128_add(ol128_mul(a_128, ol128_mul(u2, v2)), ol128_mul(b2_128, v4)));
            OL w_rt{};
            if (exact_sqrt_ol128(val, w_rt) && !(w_rt.a==0 && w_rt.b==0 && w_rt.c==0 && w_rt.d==0)) {
                #pragma omp critical
                {
                    if (!found.load()) {
                        found.store(true);
                        ans_u = uu; ans_v = vv; ans_w = w_rt;
                    }
                }
                break;
            }
        }
    }
    if (found.load()) {
        std::cout << "  >>> FOUND EXACT SOLUTION on " << name << ": u=(" << ans_u.a << "," << ans_u.b << "," << ans_u.c << "," << ans_u.d
                  << "), v=(" << ans_v.a << "," << ans_v.b << "," << ans_v.c << "," << ans_v.d
                  << "), w=(" << ans_w.a << "," << ans_w.b << "," << ans_w.c << "," << ans_w.d << ") <<<" << std::endl;
    } else {
        std::cout << "  [none found in search box]" << std::endl;
    }
}

int main() {
    // 1. Self-test on Center 2 dual d = -57i (known P_deg!)
    solve_quartic("11_8_C2d_m57i",  {0,0,-57,0},     {9120,-6688,-5510,-4864}, {-10032,0,3249,0},               300, 100);
    // 2. Center 2 dual d = 1 (check!)
    solve_quartic("11_8_C2d_1",     {1,0,0,0},       {9120,-6688,-5510,-4864}, {185193,0,571824,0},             500,  80);
    // 3. Target [P_2] and [P_2 + P_deg] on Center 2: d = (-26,20,27,10) and d = (-27,-10,-26,20)
    //    Notice |b2/d|^{1/4} ~ 20! So search ASYMMETRIC box T2(u) <= 900, T2(v) <= 60!
    solve_quartic("11_8_C2_P2a",    {-26,20,27,10},  {-5510,-4864,-9120,6688}, {37468,-1115224,1078554,-1134452},  800, 60);
    solve_quartic("11_8_C2_P2b",    {-27,-10,-26,20},{-5510,-4864,-9120,6688}, {1078554,-1134452,-37468,1115224},  800, 60);
    return 0;
}
