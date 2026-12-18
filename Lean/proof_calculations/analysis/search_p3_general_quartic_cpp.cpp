// Blazing-Fast C++20/OpenMP General P^3 Quartic Finder over Biquadratic UFDs
// L = Q(i, sqrt(5)) and L = Q(i, sqrt(11))!
// Searches w^2 = c4*s^4 + c3*s^3*t + c2*s^2*t^2 + c1*s*t^3 + c0*t^4
// using 16 totally-split F_p QR filters (4 primes x 4 embeddings).
// Since (s, t) on the P^3 quadric intersection has height (1/4)*h(X), searching T2(s), T2(t) <= 200
// reaches |X| ~ 10^{10} (equivalent to T2(u) ~ 40,000 on 2-isogeny quartics)!!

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

template<int N_TH>
static inline OL128 ol128_mul(OL128 x, OL128 y) {
    i128 bd0 = x.b*y.b, bd1 = x.d*y.d, bd2 = x.b*y.d, bd3 = x.d*y.b;
    i128 p0a = x.a*y.a - N_TH*bd0, p0b = x.a*y.b + x.b*y.a + bd0;
    i128 p1a = x.c*y.c - N_TH*bd1, p1b = x.c*y.d + x.d*y.c + bd1;
    i128 q0a = x.a*y.c - N_TH*bd2, q0b = x.a*y.d + x.b*y.c + bd2;
    i128 q1a = x.c*y.a - N_TH*bd3, q1b = x.c*y.b + x.d*y.a + bd3;
    return {p0a - p1a, p0b - p1b, q0a + q1a, q0b + q1b};
}

template<int Q>
static bool exact_sqrt_ol128(OL128 val, OL &root_out) {
    if (val.a == 0 && val.b == 0 && val.c == 0 && val.d == 0) { root_out = {0,0,0,0}; return true; }
    if constexpr (Q == 5) {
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
            OL128 sq = ol128_mul<-1>(to128(cand), to128(cand));
            if (sq.a == val.a && sq.b == val.b && sq.c == val.c && sq.d == val.d) { root_out = cand; return true; }
        }
        return false;
    } else {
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
            OL128 sq = ol128_mul<3>(to128(cand), to128(cand));
            if (sq.a == val.a && sq.b == val.b && sq.c == val.c && sq.d == val.d) { root_out = cand; return true; }
        }
        return false;
    }
}

struct ModFilter5 {
    int p, r_i, r_th;
    int cm[5];
    uint8_t is_qr[128];
    void init(int prime, int ri, int rth, const OL c[5]) {
        p = prime; r_i = ri; r_th = rth;
        for (int k = 0; k < p; ++k) is_qr[k] = 0;
        for (int k = 0; k < p; ++k) is_qr[(k * k) % p] = 1;
        for (int k = 0; k < 5; ++k) cm[k] = eval_mod(c[k]);
    }
    inline int eval_mod(OL x) const {
        i64 v = (x.a % p) + (x.b % p) * r_th + ((x.c % p) + (x.d % p) * r_th) * r_i;
        v %= p;
        return (int)(v < 0 ? v + p : v);
    }
};

static void find_roots_mod_p(int p, int n_th, int &ri_out, int &rth_out) {
    ri_out = -1; rth_out = -1;
    for (int x = 1; x < p; ++x) if ((x*x + 1) % p == 0) { ri_out = x; break; }
    for (int x = 0; x < p; ++x) if (((x*x - x + n_th) % p + p) % p == 0) { rth_out = x; break; }
}

template<int Q>
static std::vector<OL> gen_els(int max_t2, bool dedup_neg, bool include_zero) {
    constexpr int K_B = (Q == 5) ? 3 : 6;
    std::vector<std::pair<int, OL>> tmp;
    if (include_zero) tmp.push_back({0, {0,0,0,0}});
    int lim_b = (int)std::sqrt(max_t2 / (K_B - 0.5)) + 1;
    int lim_a = (int)std::sqrt(max_t2 / 1.5) + 1;
    for (int b = -lim_b; b <= lim_b; ++b) {
        for (int a = -lim_a; a <= lim_a; ++a) {
            int t_ab = 2*a*a + 2*a*b + K_B*b*b;
            if (t_ab > max_t2) continue;
            int rem = max_t2 - t_ab;
            int lim_d = (int)std::sqrt(rem / (K_B - 0.5)) + 1;
            int lim_c = (int)std::sqrt(rem / 1.5) + 1;
            for (int d = -lim_d; d <= lim_d; ++d) {
                for (int c = -lim_c; c <= lim_c; ++c) {
                    int t2 = t_ab + 2*c*c + 2*c*d + K_B*d*d;
                    if (t2 == 0 || t2 > max_t2) continue;
                    if (dedup_neg) {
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
}

template<int Q>
static void solve_gen_quartic(const char* name, const OL c[5], const std::vector<OL> &S_els, const std::vector<OL> &T_els, int want_max = 2) {
    constexpr int N_TH = (Q == 5) ? -1 : 3;
    int p_list[4];
    if constexpr (Q == 5) { p_list[0]=29; p_list[1]=41; p_list[2]=61; p_list[3]=89; }
    else                  { p_list[0]=53; p_list[1]=89; p_list[2]=97; p_list[3]=113; }

    ModFilter5 F[16];
    int nf = 0;
    for (int j = 0; j < 4; ++j) {
        int p = p_list[j], ri, rth;
        find_roots_mod_p(p, N_TH, ri, rth);
        int rth2 = (1 - rth + p) % p, ri2 = p - ri;
        F[nf++].init(p, ri,  rth,  c);
        F[nf++].init(p, ri2, rth,  c);
        F[nf++].init(p, ri,  rth2, c);
        F[nf++].init(p, ri2, rth2, c);
    }

    size_t nS = S_els.size(), nT = T_els.size();
    std::cout << "=== Searching " << name << ": |S|=" << nS << " x |T|=" << nT
              << " = " << (double)nS * nT << " pairs ===" << std::endl;

    // Precompute s^1, s^2, s^3, s^4 mod each of the 16 primes!
    std::vector<uint8_t> sm1(16*nS), sm2(16*nS), sm3(16*nS), sm4(16*nS);
    for (int f = 0; f < 16; ++f) {
        int p = F[f].p;
        for (size_t i = 0; i < nS; ++i) {
            int s1 = F[f].eval_mod(S_els[i]);
            int s2 = (s1 * s1) % p;
            int s3 = (s2 * s1) % p;
            int s4 = (s2 * s2) % p;
            sm1[f*nS + i] = (uint8_t)s1;
            sm2[f*nS + i] = (uint8_t)s2;
            sm3[f*nS + i] = (uint8_t)s3;
            sm4[f*nS + i] = (uint8_t)s4;
        }
    }

    OL128 c128[5];
    for (int k = 0; k < 5; ++k) c128[k] = to128(c[k]);
    std::atomic<int> nfound{0};

    #pragma omp parallel for schedule(dynamic, 4)
    for (size_t ti = 0; ti < nT; ++ti) {
        if (nfound.load(std::memory_order_relaxed) >= want_max) continue;
        OL tt = T_els[ti];
        int k4[16], k3[16], k2[16], k1[16], k0[16];
        for (int f = 0; f < 16; ++f) {
            int p = F[f].p;
            int t1 = F[f].eval_mod(tt);
            int t2 = (t1 * t1) % p;
            int t3 = (t2 * t1) % p;
            int t4 = (t2 * t2) % p;
            k4[f] = F[f].cm[0];
            k3[f] = (F[f].cm[1] * t1) % p;
            k2[f] = (F[f].cm[2] * t2) % p;
            k1[f] = (F[f].cm[3] * t3) % p;
            k0[f] = (F[f].cm[4] * t4) % p;
        }
        int p0=F[0].p, p1=F[1].p, p2=F[2].p, p3=F[3].p;
        const uint8_t *q0=F[0].is_qr, *q1=F[1].is_qr, *q2=F[2].is_qr, *q3=F[3].is_qr;
        const uint8_t *s1_0=&sm1[0*nS], *s2_0=&sm2[0*nS], *s3_0=&sm3[0*nS], *s4_0=&sm4[0*nS];
        const uint8_t *s1_1=&sm1[1*nS], *s2_1=&sm2[1*nS], *s3_1=&sm3[1*nS], *s4_1=&sm4[1*nS];
        const uint8_t *s1_2=&sm1[2*nS], *s2_2=&sm2[2*nS], *s3_2=&sm3[2*nS], *s4_2=&sm4[2*nS];
        const uint8_t *s1_3=&sm1[3*nS], *s2_3=&sm2[3*nS], *s3_3=&sm3[3*nS], *s4_3=&sm4[3*nS];

        for (size_t si = 0; si < nS; ++si) {
            if (!q0[(k4[0]*s4_0[si] + k3[0]*s3_0[si] + k2[0]*s2_0[si] + k1[0]*s1_0[si] + k0[0]) % p0]) continue;
            if (!q1[(k4[1]*s4_1[si] + k3[1]*s3_1[si] + k2[1]*s2_1[si] + k1[1]*s1_1[si] + k0[1]) % p1]) continue;
            if (!q2[(k4[2]*s4_2[si] + k3[2]*s3_2[si] + k2[2]*s2_2[si] + k1[2]*s1_2[si] + k0[2]) % p2]) continue;
            if (!q3[(k4[3]*s4_3[si] + k3[3]*s3_3[si] + k2[3]*s2_3[si] + k1[3]*s1_3[si] + k0[3]) % p3]) continue;
            bool ok = true;
            for (int f = 4; f < 16; ++f) {
                int p = F[f].p;
                int vm = (k4[f]*sm4[f*nS+si] + k3[f]*sm3[f*nS+si] + k2[f]*sm2[f*nS+si] + k1[f]*sm1[f*nS+si] + k0[f]) % p;
                if (!F[f].is_qr[vm]) { ok = false; break; }
            }
            if (!ok) continue;
            OL ss = S_els[si];
            if (ss.a==0 && ss.b==0 && ss.c==0 && ss.d==0 && tt.a==0 && tt.b==0 && tt.c==0 && tt.d==0) continue;
            OL128 s1 = to128(ss), s2 = ol128_mul<N_TH>(s1, s1), s3 = ol128_mul<N_TH>(s2, s1), s4 = ol128_mul<N_TH>(s2, s2);
            OL128 t1 = to128(tt), t2 = ol128_mul<N_TH>(t1, t1), t3 = ol128_mul<N_TH>(t2, t1), t4 = ol128_mul<N_TH>(t2, t2);
            OL128 val = ol128_mul<N_TH>(c128[0], s4);
            val = ol128_add(val, ol128_mul<N_TH>(c128[1], ol128_mul<N_TH>(s3, t1)));
            val = ol128_add(val, ol128_mul<N_TH>(c128[2], ol128_mul<N_TH>(s2, t2)));
            val = ol128_add(val, ol128_mul<N_TH>(c128[3], ol128_mul<N_TH>(s1, t3)));
            val = ol128_add(val, ol128_mul<N_TH>(c128[4], t4));
            OL w_rt{};
            if (exact_sqrt_ol128<Q>(val, w_rt)) {
                int idx = nfound.fetch_add(1);
                #pragma omp critical
                {
                    if (idx < want_max) {
                        std::cout << "  >>> HIT #" << (idx+1) << " on " << name << ": s=(" << ss.a << "," << ss.b << "," << ss.c << "," << ss.d
                                  << "), t=(" << tt.a << "," << tt.b << "," << tt.c << "," << tt.d
                                  << "), w=(" << w_rt.a << "," << w_rt.b << "," << w_rt.c << "," << w_rt.d << ") <<<" << std::endl;
                    }
                }
                if (idx + 1 >= want_max) break;
            }
        }
    }
    if (nfound.load() == 0) std::cout << "  [none found]" << std::endl;
}

int main() {
    // 1. Fiber (10, 1) Orb1 over L = Q(i, sqrt(5))!
    auto S5 = gen_els<5>(160, false, true);  // ~25,000 elements (both +-s!)
    auto T5 = gen_els<5>(90,  true,  true);  // ~4,000 elements
    const OL f10_Pdeg[5]    = {{0,0,-11,0},{0,0,0,0},{124,-320,376,-32},{0,0,0,0},{-880,0,4356,0}};
    const OL f10_G101_Pdg[5]= {{-35,205,-440,-20},{-20,-194,-100,90},{58,-68,-220,-130},{-28,70,88,-66},{1,-5,-12,4}};
    const OL f10_G101[5]    = {{-1424,448,-102,570},{320,-328,-1584,1664},{92,-90,-112,294},{44,-8,-36,80},{-117,78,-42,28}};
    const OL f10_G101_phi[5]= {{-164,260,-140,60},{1200,-928,160,624},{1412,-1752,-1772,552},{1064,-616,-416,-184},{1496,-713,-476,21}};
    const OL f10_Gphi[5]    = {{-1,1,0,0},{0,0,0,0},{-124,320,-376,32},{0,0,0,0},{0,47916,0,9680}};
    const OL f10_Pdeg_phi[5]= {{0,0,11,-11},{0,0,0,0},{124,-320,376,-32},{0,0,0,0},{0,-880,0,4356}};

    solve_gen_quartic<5>("10_1_Pdeg (selftest)", f10_Pdeg,     S5, T5, 1);
    solve_gen_quartic<5>("10_1_G101_Pdg",        f10_G101_Pdg, S5, T5, 2);
    solve_gen_quartic<5>("10_1_G101",            f10_G101,     S5, T5, 2);
    solve_gen_quartic<5>("10_1_G101_phi",        f10_G101_phi, S5, T5, 2);
    solve_gen_quartic<5>("10_1_Pdeg_phi",        f10_Pdeg_phi, S5, T5, 2);
    solve_gen_quartic<5>("10_1_Gphi",            f10_Gphi,     S5, T5, 2);

    // 2. Fiber (11, 8) Orb2 over L = Q(i, sqrt(11))!
    auto S11 = gen_els<11>(260, false, true);
    auto T11 = gen_els<11>(140, true,  true);
    const OL f11_Pdeg[5] = {{570,114,513,-57},{0,0,0,0},{9120,-6688,-5510,-4864},{0,0,0,0},{684,-114,456,57}};
    const OL f11_P2_b[5] = {{-413,417,638,156},{-4186,-320,-1234,1820},{1908,1298,-3068,4574},{-16600,-5228,-324,-4404},{1392,-2832,2538,7794}};
    const OL f11_P2_a[5] = {{743,1555,-2826,-1110},{-24376,-452,-1168,-2936},{-2458,18784,786,-17578},{20484,-15984,-17248,21288},{1155,12768,-8924,2800}};

    solve_gen_quartic<11>("11_8_Pdeg (selftest)", f11_Pdeg, S11, T11, 1);
    solve_gen_quartic<11>("11_8_P2_b",            f11_P2_b, S11, T11, 2);
    solve_gen_quartic<11>("11_8_P2_a",            f11_P2_a, S11, T11, 2);
    return 0;
}
