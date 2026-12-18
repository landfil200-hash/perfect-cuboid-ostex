// Ultra-fast C++20/OpenMP generator search for (10, 1) [S=101] over K = Q(sqrt(101)), mu = (10, 2)!
// Dual E': Y^2 = X * (X + (-90, -20)) * (X + (0, -2))  [omega = (1+sqrt(101))/2, omega^2 = omega + 25]
//   Exact 2-isogeny rank_ub = 1, Conductor norm = 4,608,000, rootno = -1!
// Searches BOTH unit-balanced Dual E' 2-isogeny quartics AND P^3 conic-parameterized quartics
// over O_K = Z[omega] using 8 split-prime F_p quadratic-residue filters!
#include <iostream>
#include <vector>
#include <cmath>
#include <cstdint>
#include <algorithm>
#include <atomic>
#include <omp.h>

using i64 = long long;
using i128 = __int128_t;

struct OK { i64 a, b; }; // a + b*w, w^2 = w + 25
struct OK128 { i128 a, b; };

static inline OK128 to128(OK x) { return {x.a, x.b}; }
static inline OK128 ok_add(OK128 x, OK128 y) { return {x.a + y.a, x.b + y.b}; }
static inline OK128 ok_mul(OK128 x, OK128 y) {
    return {x.a*y.a + 25*x.b*y.b, x.a*y.b + x.b*y.a + x.b*y.b};
}

static bool exact_sqrt_ok128(OK128 val, OK &rt_out) {
    // Check norm = a^2 + ab - 25*b^2 is a non-negative perfect square (quick!)
    // Actually use long double embeddings e1 = a + b*(1+s101)/2, e2 = a + b*(1-s101)/2!
    static const long double S101 = std::sqrt(101.0L);
    static const long double TH1 = (1.0L + S101) * 0.5L;
    static const long double TH2 = (1.0L - S101) * 0.5L;
    long double e1 = (long double)val.a + (long double)val.b * TH1;
    long double e2 = (long double)val.a + (long double)val.b * TH2;
    if (e1 < -1e-6L || e2 < -1e-6L) return false;
    long double r1 = std::sqrt(std::max(0.0L, e1));
    long double r2 = std::sqrt(std::max(0.0L, e2));
    for (int sgn : {1, -1}) {
        long double u2 = sgn * r2;
        i64 b = llround((r1 - u2) / S101);
        i64 a = llround(r1 - b * TH1);
        OK cand{a, b};
        OK128 sq = ok_mul(to128(cand), to128(cand));
        if (sq.a == val.a && sq.b == val.b) {
            rt_out = cand;
            return true;
        }
    }
    return false;
}

struct ModF {
    int p, rth;
    int c4m, c3m, c2m, c1m, c0m;
    uint8_t qr[128];
    void init(int prime, int r, OK c4, OK c3, OK c2, OK c1, OK c0) {
        p = prime; rth = r;
        for (int i = 0; i < p; ++i) qr[i] = 0;
        for (int i = 0; i < p; ++i) qr[(i*i)%p] = 1;
        c4m = ev(c4); c3m = ev(c3); c2m = ev(c2); c1m = ev(c1); c0m = ev(c0);
    }
    inline int ev(OK x) const {
        i64 v = (x.a % p) + (x.b % p) * rth;
        v %= p;
        return (int)(v < 0 ? v + p : v);
    }
};

static std::vector<OK> gen_ok_t2(long double max_t2) {
    static const long double S101 = std::sqrt(101.0L);
    static const long double TH1 = (1.0L + S101) * 0.5L;
    static const long double TH2 = (1.0L - S101) * 0.5L;
    // e1^2 + e2^2 = 2*a^2 + 2*a*b + 51*b^2 <= max_t2!
    // (2a+b)^2/2 + (101/2)*b^2 <= max_t2 -> |b| <= sqrt(2*max_t2/101)
    int lim_b = (int)std::sqrt(2.0L * max_t2 / 101.0L) + 1;
    std::vector<std::pair<i64, OK>> tmp;
    for (int b = -lim_b; b <= lim_b; ++b) {
        long double rem = 2.0L * max_t2 - 101.0L * (long double)b * b;
        if (rem < 0) continue;
        int ra = (int)(std::sqrt(rem) * 0.5L) + 2;
        int ca = -(b / 2);
        for (int a = ca - ra; a <= ca + ra; ++a) {
            if (a == 0 && b == 0) continue;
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

static void search_even_quartic(const char* name, OK b1, OK a, OK b2, const std::vector<OK> &U, const std::vector<OK> &V) {
    // Split primes in Q(sqrt(101)): p in {5, 13, 17, 19, 23, 31, 37, 43}
    // Check roots of x^2 - x - 25 == 0 mod p dynamically!
    const int primes[6] = {13, 17, 19, 23, 31, 37};
    ModF F[12]; int nf = 0;
    for (int j = 0; j < 6; ++j) {
        int p = primes[j];
        for (int r = 0; r < p; ++r) {
            if ((r*r - r - 25) % p == 0) F[nf++].init(p, r, b1, {0,0}, a, {0,0}, b2);
        }
    }
    size_t nU = U.size(), nV = V.size();
    std::vector<uint8_t> u2m(nf * nU), u4m(nf * nU);
    for (int f = 0; f < nf; ++f) {
        int p = F[f].p;
        for (size_t i = 0; i < nU; ++i) {
            int um = F[f].ev(U[i]);
            int u2 = (um*um)%p;
            u2m[f*nU+i] = u2; u4m[f*nU+i] = (u2*u2)%p;
        }
    }
    std::atomic<bool> found{false};
    OK au{}, av{}, aw{};
    OK128 b1_128 = to128(b1), a_128 = to128(a), b2_128 = to128(b2);
    #pragma omp parallel for schedule(dynamic, 4)
    for (size_t vi = 0; vi < nV; ++vi) {
        if (found.load(std::memory_order_relaxed)) continue;
        OK vv = V[vi];
        int av2[12], b2v4[12];
        for (int f = 0; f < nf; ++f) {
            int p = F[f].p;
            int vm = F[f].ev(vv), v2 = (vm*vm)%p, v4 = (v2*v2)%p;
            av2[f] = (F[f].c2m * v2) % p;
            b2v4[f] = (F[f].c0m * v4) % p;
        }
        for (size_t ui = 0; ui < nU; ++ui) {
            bool ok = true;
            for (int f = 0; f < nf; ++f) {
                int p = F[f].p;
                if (!F[f].qr[(F[f].c4m * u4m[f*nU+ui] + av2[f] * u2m[f*nU+ui] + b2v4[f]) % p]) { ok = false; break; }
            }
            if (!ok) continue;
            OK uu = U[ui];
            OK128 u2 = ok_mul(to128(uu), to128(uu)), u4 = ok_mul(u2, u2);
            OK128 v2 = ok_mul(to128(vv), to128(vv)), v4 = ok_mul(v2, v2);
            OK128 val = ok_add(ok_mul(b1_128, u4), ok_add(ok_mul(a_128, ok_mul(u2, v2)), ok_mul(b2_128, v4)));
            OK rt{};
            if (exact_sqrt_ok128(val, rt) && !(rt.a == 0 && rt.b == 0)) {
                #pragma omp critical
                { if (!found.load()) { found.store(true); au=uu; av=vv; aw=rt; } }
                break;
            }
        }
    }
    if (found.load())
        std::cout << "  *** JACKPOT " << name << ": u=(" << au.a << "," << au.b << ") v=(" << av.a << "," << av.b << ") w=(" << aw.a << "," << aw.b << ") ***" << std::endl;
    else
        std::cout << "  [none] " << name << " (|U|=" << nU << " x |V|=" << nV << ")" << std::endl;
}

int main() {
    // On E(mu=(10,2)): W^2 = U*(U^2 + (180,44)*U + (16200,3564))
    // On Dual E':      Y^2 = X*(X + (-90,-20))*(X + (0,-2))
    //   = X*(X^2 + (-90,-22)*X + (1000,200))
    // Note: in O_K, (-90,-20) has norm 8100 + 1800 - 10000 = -100, and (0,-2) has norm -100!
    // Unit-balance by eps = (9, 2), eps_inv = (-11, 2):
    //   k=-1: eps^{-2} = (221, -40) ... wait check ALL balanced centers of E and E'!
    // Let's search BOTH E (d in S1={1}!) AND Dual E' (d in S2!) with HUGE T2 <= 100,000 (~15,000 elements -> 2.2e8 pairs in 2s!)
    auto U = gen_ok_t2(60000.0L);
    auto V = gen_ok_t2(15000.0L);
    std::cout << "Generated |U|=" << U.size() << ", |V|=" << V.size() << " elements of O_{Q(sqrt(101))}." << std::endl;

    // 1. E itself: W^2 = U^4 + (180,44)*U^2*V^2 + (16200,3564)*V^4 (S1={1} so EVERY point of E(K) / phi(E'(K)) has d=1? Wait: S1={1} means ALL points of E(K) come from phi(E'(K)) -> so search Dual E'!)
    // Actually check E d=1 too just in case:
    search_even_quartic("E_d1", {1,0}, {180,44}, {16200,3564}, U, V);

    // 2. Dual E': Y^2 = X*(X + R1)*(X + R2) with R1=(-90,-20), R2=(0,-2):
    //    Center 0: aa = (-90,-22), bb = (1000, 200) = 200*(5, 1) = 40 * (25, 5)!
    //    Note (5, 1) = (11 + sqrt(101))/2 = pi_5_bar (norm +5)!
    //    Wait: 1000 + 200*w = 200 * pi_5_bar = 2^3 * 5^2 * pi_5_bar!
    //    So d in S2 (up to squares) divides 2 * 5 * pi_5_bar * {-1, eps}!
    //    Let's test ALL unit/prime d dividing bb = (1000, 200) on Center 0 of Dual E' (and shifts!)
    //    Wait: exact factors of (1000, 200): 2, pi_5=(6,-1), pi_5b=(5,1), units (-1,0), (9,2), (-11,2)!
    OK ds[] = {
        {1,0}, {-1,0}, {9,2}, {-9,-2}, {2,0}, {-2,0}, {18,4}, {-18,-4},
        {5,1}, {-5,-1}, {10,2}, {-10,-2}, {6,-1}, {-6,1}, {12,-2}, {-12,2},
        {5,0}, {-5,0}, {10,0}, {-10,0},
        // products with eps = (9,2):
        {95,19}, {-95,-19}, {4,1}, {-4,-1}, {8,2}, {-8,-2},
        // products with eps_inv = (-11,2):
        {-5,-1}, {-105,21}, {20,-4}, {-20,4},
    };
    // Exact division of bb=(1000,200) by d:
    OK aa0 = {-90, -22}, bb0 = {1000, 200};
    for (int i = 0; i < (int)(sizeof(ds)/sizeof(ds[0])); ++i) {
        OK d = ds[i];
        i64 nd = d.a*d.a + d.a*d.b - 25*d.b*d.b;
        if (nd == 0) continue;
        OK dconj = {d.a + d.b, -d.b};
        OK128 num = ok_mul(to128(bb0), to128(dconj));
        if (num.a % nd == 0 && num.b % nd == 0) {
            OK b2 = {(i64)(num.a / nd), (i64)(num.b / nd)};
            std::string nm = "DualC0_d(" + std::to_string(d.a) + "," + std::to_string(d.b) + ")";
            search_even_quartic(nm.c_str(), d, aa0, b2, U, V);
        }
    }
    return 0;
}
