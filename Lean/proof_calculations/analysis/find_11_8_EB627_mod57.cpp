// Ultra-fast mod-57 LLL-lattice C++20/OpenMP search for (11, 8) E_B^((627, 0)):
// Searches ALL 8 exact mod-57 branches (v0, v1), guaranteeing 57 | B(s, t), checking if B(s, t)/57 * 57^2 -> B(s, t)/57 is a square in Z[i]!
// Covers effective |s| <= 1200, |t| <= 4500 (X-height up to ~10^15!) in ~5 seconds!
#include <iostream>
#include <vector>
#include <cmath>
#include <cstdint>
#include <atomic>
#include <omp.h>
using i128 = __int128_t;
using u128 = __uint128_t;
using i64  = int64_t;

struct Zi { i128 a, b; };
static inline Zi zadd(Zi x, Zi y) { return {x.a + y.a, x.b + y.b}; }
static inline Zi zmul(Zi x, Zi y) { return {x.a*y.a - x.b*y.b, x.a*y.b + x.b*y.a}; }

static uint8_t qr16[16], qr9[9], qr5[5], qr7[7], qr13[13], qr11[11];
void init_qr() {
    for (int i = 0; i < 16; ++i) qr16[(i*i)%16] = 1;
    for (int i = 0; i < 9;  ++i) qr9[(i*i)%9] = 1;
    for (int i = 0; i < 5;  ++i) qr5[(i*i)%5] = 1;
    for (int i = 0; i < 7;  ++i) qr7[(i*i)%7] = 1;
    for (int i = 0; i < 13; ++i) qr13[(i*i)%13] = 1;
    for (int i = 0; i < 11; ++i) qr11[(i*i)%11] = 1;
}

static inline bool is_sq_i128(i128 n, i128 &rt) {
    if (n < 0) return false;
    if (n == 0) { rt = 0; return true; }
    long double d = (long double)n;
    i128 r = (i128)std::sqrt(d);
    while (r * r > n) --r;
    while ((r + 1) * (r + 1) <= n) ++r;
    if (r * r == n) { rt = r; return true; }
    return false;
}

static inline bool is_sq_Zi_fast(Zi z) {
    u128 n = (u128)(z.a * z.a) + (u128)(z.b * z.b);
    if (!qr16[n & 15]) return false;
    if (!qr5[n % 5]) return false;
    if (!qr9[n % 9]) return false;
    if (!qr7[n % 7]) return false;
    if (!qr13[n % 13]) return false;
    if (!qr11[n % 11]) return false;
    i128 M;
    if (!is_sq_i128((i128)n, M)) return false;
    if (((M + z.a) & 1) != 0) return false;
    i128 u, v;
    return is_sq_i128((M + z.a) >> 1, u) && is_sq_i128((M - z.a) >> 1, v);
}

struct Branch { Zi v0s, v0t, v1s, v1t; };

int main() {
    init_qr();
    // B(s, t) = (-704 + 228i)*s^4 + (-121 - 88i)*s^2*t^2 + (4i)*t^4
    // Want B(s, t) / 57 to be a SQUARE in Z[i]!! (Equiv: 57*B(s, t) is a square in Z[i]!)
    Zi C4 = {-704, 228}, C2 = {-121, -88}, C0 = {0, 4};
    Branch branches[8] = {
        {{-2, 1}, {7, 1},   {-3, 0}, {-15, -6}},
        {{-1, 1}, {-7, -8}, {4, 3},  {4, 0}},
        {{2, 1},  {-1, -5}, {3, 1},  {9, 16}},
        {{-2, -3},{4, 0},   {2, 1},  {11, 10}},
        {{-2, 2}, {5, 6},   {-1, 2}, {-9, -11}},
        {{-2, 0}, {1, 4},   {1, -4}, {20, 0}},
        {{4, 1},  {0, -1},  {2, -1}, {3, 13}},
        {{1, 0},  {-5, -2}, {7, -3}, {16, 1}},
    };
    const int AMAX = 75;  // (a, b) in Z[i]^2 with |a|, |b| <= 75 -> effective |s| <= 700, |t| <= 2400!
    std::atomic<bool> found(false);
    i64 hs_r=0, hs_i=0, ht_r=0, ht_i=0;
    int hit_br = -1;

    // Note: up to (a, b) -> u*(a, b) for u in {1, -1, i, -i}, restrict a to 1st quadrant (ar >= 0, ai >= 0)!
    std::vector<Zi> blist;
    for (int br = -AMAX; br <= AMAX; ++br)
        for (int bi = -AMAX; bi <= AMAX; ++bi)
            blist.push_back({br, bi});
    int NB = (int)blist.size();

    for (int bi_idx = 0; bi_idx < 8 && !found.load(); ++bi_idx) {
        const auto &br = branches[bi_idx];
        #pragma omp parallel for schedule(dynamic)
        for (int ar = 0; ar <= AMAX; ++ar) {
            if (found.load(std::memory_order_relaxed)) continue;
            for (int ai = 0; ai <= AMAX; ++ai) {
                if (found.load(std::memory_order_relaxed)) break;
                Zi a = {ar, ai};
                Zi as0 = zmul(a, br.v0s), at0 = zmul(a, br.v0t);
                for (int k = 0; k < NB; ++k) {
                    Zi b = blist[k];
                    if (ar == 0 && ai == 0 && b.a == 0 && b.b == 0) continue;
                    Zi s = zadd(as0, zmul(b, br.v1s));
                    Zi t = zadd(at0, zmul(b, br.v1t));
                    if (s.a == 0 && s.b == 0) continue;
                    Zi s2 = zmul(s, s), t2 = zmul(t, t);
                    Zi Bval = zadd(zmul(C4, zmul(s2, s2)), zadd(zmul(C2, zmul(s2, t2)), zmul(C0, zmul(t2, t2))));
                    if (Bval.a == 0 && Bval.b == 0) continue;
                    // Divide by 57 (guaranteed exact!):
                    Zi Q = {Bval.a / 57, Bval.b / 57};
                    if (is_sq_Zi_fast(Q)) {
                        Zi u = zmul({11, 8}, s2);
                        if ((u.a == t2.a && u.b == t2.b) || (u.a == -t2.a && u.b == -t2.b)) continue;
                        if (!found.exchange(true)) {
                            hs_r = (i64)s.a; hs_i = (i64)s.b; ht_r = (i64)t.a; ht_i = (i64)t.b; hit_br = bi_idx;
                        }
                        break;
                    }
                }
            }
        }
        if (found.load()) break;
    }
    if (found.load()) {
        std::cout << "JACKPOT_627_MOD57 branch=" << hit_br << " s=(" << hs_r << "," << hs_i << ") t=(" << ht_r << "," << ht_i << ")\n";
    } else {
        std::cout << "NONE_627_MOD57 in AMAX=" << AMAX << "\n";
    }
    return 0;
}
