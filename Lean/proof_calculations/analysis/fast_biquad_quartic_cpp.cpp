// Fast C++20/OpenMP 4D Biquadratic Quartic Finder over O_L = Z[phi][i], L = Q(i, sqrt(5))!
// Finds exact solutions (u, v) in O_L^2 to:  w^2 = b1*u^4 + a*u^2*v^2 + b2*v^4
// using 4 totally-split primes p in {29, 41, 61, 89} (each splits into 4 primes of norm p in O_L,
// giving 16 independent F_p quadratic-residue filters -> rejects >99.998% in nanoseconds!!).
// Compile: g++ -O3 -march=native -fopenmp fast_biquad_quartic_cpp.cpp -o fast_biquad_quartic_cpp

#include <iostream>
#include <vector>
#include <cmath>
#include <cstdint>
#include <algorithm>
#include <atomic>
#include <omp.h>

using i64 = long long;
using i128 = __int128_t;

struct OL {
    i64 a, b, c, d; // (a + b*phi) + (c + d*phi)*i, phi^2 = phi + 1
};

static inline OL ol_add(OL x, OL y) { return {x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d}; }
static inline OL ol_mul(OL x, OL y) {
    i64 bd0 = x.b * y.b, bd1 = x.d * y.d, bd2 = x.b * y.d, bd3 = x.d * y.b;
    i64 p0a = x.a * y.a + bd0, p0b = x.a * y.b + x.b * y.a + bd0;
    i64 p1a = x.c * y.c + bd1, p1b = x.c * y.d + x.d * y.c + bd1;
    i64 q0a = x.a * y.c + bd2, q0b = x.a * y.d + x.b * y.c + bd2;
    i64 q1a = x.c * y.a + bd3, q1b = x.c * y.b + x.d * y.a + bd3;
    return {p0a - p1a, p0b - p1b, q0a + q1a, q0b + q1b};
}

// Wide 128-bit O_L for exact final verification!
struct OL128 { i128 a, b, c, d; };
static inline OL128 ol128_add(OL128 x, OL128 y) { return {x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d}; }
static inline OL128 ol128_mul(OL128 x, OL128 y) {
    i128 bd0 = x.b * y.b, bd1 = x.d * y.d, bd2 = x.b * y.d, bd3 = x.d * y.b;
    i128 p0a = x.a * y.a + bd0, p0b = x.a * y.b + x.b * y.a + bd0;
    i128 p1a = x.c * y.c + bd1, p1b = x.c * y.d + x.d * y.c + bd1;
    i128 q0a = x.a * y.c + bd2, q0b = x.a * y.d + x.b * y.c + bd2;
    i128 q1a = x.c * y.a + bd3, q1b = x.c * y.b + x.d * y.a + bd3;
    return {p0a - p1a, p0b - p1b, q0a + q1a, q0b + q1b};
}
static inline OL128 to128(OL x) { return {x.a, x.b, x.c, x.d}; }

// Exact sqrt check in O_L using long double embeddings (exact up to |val| < 10^18, verified in i128!)
static bool exact_sqrt_ol128(OL128 val, OL &root_out) {
    static const long double SQ5 = std::sqrt(5.0L);
    static const long double TH1 = (1.0L + SQ5) * 0.5L;
    static const long double TH2 = (1.0L - SQ5) * 0.5L;
    long double r1 = (long double)val.a + (long double)val.b * TH1;
    long double i1 = (long double)val.c + (long double)val.d * TH1;
    long double r2 = (long double)val.a + (long double)val.b * TH2;
    long double i2 = (long double)val.c + (long double)val.d * TH2;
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
        i64 bb = llround((w1r - u2r) / SQ5);
        i64 dd = llround((w1i - u2i) / SQ5);
        i64 aa = llround(w1r - bb * TH1);
        i64 cc = llround(w1i - dd * TH1);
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
    int p;
    int r_i;     // r_i^2 = -1 mod p
    int r_th;    // r_th^2 = r_th + 1 mod p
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

// Totally split primes p = 1 mod 20: p in {41, 61, 89? no 89%5=4, 101 bad -> {41, 61, 101 bad -> 29%4=1 & 29%5=4 -> 29 IS 1 mod 20? 29%5=4 -> 5 is QR mod 29 since 29=4 mod 5!}}
// Check: 29: 12^2=144=-1 mod 29, 11^2=121=5 mod 29 => phi=(1+11)/2=6 mod 29 (6^2=36=7=6+1!)
// 41: 9^2=81=-1 mod 41, 13^2=169=5 mod 41 => phi=(1+13)/2=7 mod 41 (7^2=49=8=7+1!)
// 61: 11^2=121=-1 mod 61, 26^2=676=5 mod 61 => phi=(1+26)/2=44? 27/2 = 44 mod 61 (44^2=1936=45=44+1!)
// 89: 34^2=1156=-1 mod 89, 19^2=361=5 mod 89 => phi=(1+19)/2=10 mod 89 (10^2=100=11=10+1!)

static void solve_quartic(const char* name, OL b1, OL a, OL b2, double max_u_norm2, double max_v_norm2) {
    // Build 16 split-prime F_p filters (4 primes x 4 embeddings each)!
    const int primes[4] = {29, 41, 61, 89};
    const int ris[4]    = {12,  9, 11, 34};
    const int rths[4]   = { 6,  7, 44, 10};
    ModFilter F[16];
    int nf = 0;
    for (int j = 0; j < 4; ++j) {
        int p = primes[j], ri = ris[j], rth = rths[j];
        int rth2 = (1 - rth + p) % p;
        int ri2  = p - ri;
        F[nf++].init(p, ri,  rth,  b1, a, b2);
        F[nf++].init(p, ri2, rth,  b1, a, b2);
        F[nf++].init(p, ri,  rth2, b1, a, b2);
        F[nf++].init(p, ri2, rth2, b1, a, b2);
    }

    // Generate elements of O_L with |z1|^2 + |z2|^2 <= max_norm2!
    // Note: in O_L, |z1|^2 + |z2|^2 = (2*a^2 + 2*a*b + 3*b^2) + (2*c^2 + 2*c*d + 3*d^2)!
    // Check: th1^2 + th2^2 = 3, th1 + th2 = 1 => (a + b*th1)^2 + (a + b*th2)^2 = 2*a^2 + 2*a*b + 3*b^2!!
    // SO T2(a,b,c,d) = 2*a^2 + 2*a*b + 3*b^2 + 2*c^2 + 2*c*d + 3*d^2 IS AN EXACT INTEGER QUADRATIC FORM!!
    auto gen_els = [](int max_t2, bool dedup_neg) {
        std::vector<std::pair<int, OL>> tmp;
        int lim_b = (int)std::sqrt(max_t2 / 2.5) + 1;
        int lim_a = (int)std::sqrt(max_t2 / 1.5) + 1;
        for (int b = -lim_b; b <= lim_b; ++b) {
            for (int a = -lim_a; a <= lim_a; ++a) {
                int t_ab = 2*a*a + 2*a*b + 3*b*b;
                if (t_ab > max_t2) continue;
                int rem = max_t2 - t_ab;
                int lim_d = (int)std::sqrt(rem / 2.5) + 1;
                int lim_c = (int)std::sqrt(rem / 1.5) + 1;
                for (int d = -lim_d; d <= lim_d; ++d) {
                    for (int c = -lim_c; c <= lim_c; ++c) {
                        int t2 = t_ab + 2*c*c + 2*c*d + 3*d*d;
                        if (t2 == 0 || t2 > max_t2) continue;
                        if (dedup_neg) {
                            // Keep canonical sign under {+-1, +-i}: require (a,b) >= (0,0) lex or (a==0&&b==0&&c>0...)
                            if (a < 0 || (a == 0 && b < 0) || (a == 0 && b == 0 && (c < 0 || (c == 0 && d < 0))))
                                continue;
                        }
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

    auto U_els = gen_els((int)max_u_norm2, true);
    auto V_els = gen_els((int)max_v_norm2, true);
    std::cout << "=== Searching " << name << ": |U|=" << U_els.size()
              << " (T2<=" << max_u_norm2 << ") x |V|=" << V_els.size()
              << " (T2<=" << max_v_norm2 << ") = " << (double)U_els.size()*V_els.size() << " pairs ===" << std::endl;

    // Precompute u^2 and u^4 mod each of the 16 primes!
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
        const uint8_t* u2_0 = &u2m[0 * nU]; const uint8_t* u4_0 = &u4m[0 * nU];
        const uint8_t* u2_1 = &u2m[1 * nU]; const uint8_t* u4_1 = &u4m[1 * nU];
        const uint8_t* u2_2 = &u2m[2 * nU]; const uint8_t* u4_2 = &u4m[2 * nU];
        const uint8_t* u2_3 = &u2m[3 * nU]; const uint8_t* u4_3 = &u4m[3 * nU];
        int p0 = F[0].p, b1_0 = F[0].b1m, av2_0 = av2_m[0], b2v4_0 = b2v4_m[0];
        int p1 = F[1].p, b1_1 = F[1].b1m, av2_1 = av2_m[1], b2v4_1 = b2v4_m[1];
        int p2 = F[2].p, b1_2 = F[2].b1m, av2_2 = av2_m[2], b2v4_2 = b2v4_m[2];
        int p3 = F[3].p, b1_3 = F[3].b1m, av2_3 = av2_m[3], b2v4_3 = b2v4_m[3];
        const uint8_t* qr0 = F[0].is_qr; const uint8_t* qr1 = F[1].is_qr;
        const uint8_t* qr2 = F[2].is_qr; const uint8_t* qr3 = F[3].is_qr;

        for (size_t ui = 0; ui < nU; ++ui) {
            if (!qr0[(b1_0 * u4_0[ui] + av2_0 * u2_0[ui] + b2v4_0) % p0]) continue;
            if (!qr1[(b1_1 * u4_1[ui] + av2_1 * u2_1[ui] + b2v4_1) % p1]) continue;
            if (!qr2[(b1_2 * u4_2[ui] + av2_2 * u2_2[ui] + b2v4_2) % p2]) continue;
            if (!qr3[(b1_3 * u4_3[ui] + av2_3 * u2_3[ui] + b2v4_3) % p3]) continue;
            bool ok = true;
            for (int f = 4; f < 16; ++f) {
                int p = F[f].p;
                int v_mod = (F[f].b1m * u4m[f * nU + ui] + av2_m[f] * u2m[f * nU + ui] + b2v4_m[f]) % p;
                if (!F[f].is_qr[v_mod]) { ok = false; break; }
            }
            if (!ok) continue;
            // Exact 128-bit check!
            OL uu = U_els[ui];
            OL128 u2 = ol128_mul(to128(uu), to128(uu)), u4 = ol128_mul(u2, u2);
            OL128 v2 = ol128_mul(to128(vv), to128(vv)), v4 = ol128_mul(v2, v2);
            OL128 val = ol128_add(ol128_mul(b1_128, u4), ol128_add(ol128_mul(a_128, ol128_mul(u2, v2)), ol128_mul(b2_128, v4)));
            OL w_rt{};
            if (exact_sqrt_ol128(val, w_rt) && !(w_rt.a == 0 && w_rt.b == 0 && w_rt.c == 0 && w_rt.d == 0)) {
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
    // 1. Self-test [P_deg] on C2_Pdeg and C2d_11i (MUST FIND NON-ZERO w!)
    solve_quartic("C2_Pdeg",     {0,0,1,0},       {62,-160,188,-16},  {4688,-14256,13518,-2880}, 200.0, 120.0);
    solve_quartic("C2d_11i",     {0,0,11,0},      {-188,16,62,-160},  {-220,0,1089,0},           200.0, 120.0);
    // 2. [G_phi] & [G_phi * P_deg] (need ONE of these -> gives P_2!)
    solve_quartic("C2d_phi",     {0,1,0,0},       {-188,16,62,-160},  {11979,-11979,2420,-2420}, 200.0, 120.0);
    solve_quartic("C2d_11iphi",  {0,0,0,11},      {-188,16,62,-160},  {220,-220,-1089,1089},     200.0, 120.0);
    // 3. [G_101] family (need ONE of these -> gives P_3!)
    solve_quartic("C2_G101_a",   {9,4,0,0},       {62,-160,188,-16},  {-1854,792,1168,-1456},    200.0, 120.0);
    solve_quartic("C2_G101_b",   {0,0,9,4},       {62,-160,188,-16},  {1168,-1456,1854,-792},    200.0, 120.0);
    solve_quartic("C2_G101_c",   {-11,4,-7,-4},   {62,-160,188,-16},  {913,316,-949,476},        200.0, 120.0);
    solve_quartic("C2_G101_d",   {7,4,-11,4},     {62,-160,188,-16},  {-949,476,-913,-316},      200.0, 120.0);
    solve_quartic("C0_G101",     {-9,8,-4,6},     {518,-219,-130,69}, {622,-150,6102,-4358},     200.0, 120.0);
    solve_quartic("C0_G101_phi", {8,-1,6,2},      {299,80,-61,8},     {322,794,-2614,-870},      200.0, 120.0);
    solve_quartic("C0_G101_T2",  {-5,2,-13,14},   {518,-219,-130,69}, {3362,-2254,2740,-2104},   200.0, 120.0);
    return 0;
}
