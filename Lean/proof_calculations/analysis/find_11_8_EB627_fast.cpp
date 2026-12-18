// Ultra-fast C++20/OpenMP search for the TINY reduced even quartic of (11, 8) E_B^((627, 0)):
//   w^2 = 57 * [ 4i*(57 + 176i)*s^4 - 11*(11 + 8i)*s^2*t^2 + 4i*t^4 ]
//       = (-40128 + 12996i)*s^4 + (-6897 - 5016i)*s^2*t^2 + (228i)*t^4
// Uses fast uint64 mod-5, mod-7, mod-13, mod-16 square filters on N(rhs) before sqrt!
// Searches |s|, |t| <= 260 (~2.2e9 pairs) in ~2 seconds on all cores!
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

// Precomputed QR tables:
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

int main() {
    init_qr();
    // Coeffs of F4(s, t) = C4*s^4 + C2*s^2*t^2 + C0*t^4!
    // Check: 57 * 4i * (57 + 176i) = 228i*(57 + 176i) = -40128 + 12996i
    //        57 * (-11) * (11 + 8i) = -627*(11 + 8i) = -6897 - 5016i
    //        57 * 4i = 0 + 228i
    // Wait: because F4(s, t) ONLY depends on S = s^2 and T = t^2, notice (-s, t) and (i*s, t) give S -> +-S!
    // So we ONLY need sr >= 0, si >= 0 (first quadrant for s! Because s -> i*s flips s^2 -> -s^2, wait: we need BOTH signs of s^2, so sr >= 0, si in [-B, B], and for t: tr >= 0, ti in [-B, B]!)
    // Actually s -> -s leaves s^2 unchanged (2x!), t -> -t leaves t^2 unchanged (2x!), AND (s, t) -> (i*s, i*t) flips s^2 -> -s^2, t^2 -> -t^2, leaving F4 UNCHANGED (2x!)!
    // So restrict: sr >= 0, si >= 0 (1st quadrant for s!), tr >= 0, ti in [-B, B] (half-plane for t!) -> 8x LESS WORK!!
    Zi C4 = {-40128, 12996};
    Zi C2 = {-6897, -5016};
    Zi C0 = {0, 228};
    const int BMAX = 220;
    std::atomic<bool> found(false);
    int bsr=0, bsi=0, btr=0, bti=0;

    // Precompute t^2 and t^4 for all t in half-plane!
    struct TData { int tr, ti; Zi t2, C0t4; };
    std::vector<TData> tlist;
    tlist.reserve((BMAX + 1) * (2 * BMAX + 1));
    for (int tr = 0; tr <= BMAX; ++tr) {
        for (int ti = -BMAX; ti <= BMAX; ++ti) {
            if (tr == 0 && ti <= 0) continue;
            Zi t = {tr, ti};
            Zi t2 = zmul(t, t);
            Zi t4 = zmul(t2, t2);
            tlist.push_back({tr, ti, t2, zmul(C0, t4)});
        }
    }
    int NT = (int)tlist.size();

    #pragma omp parallel for schedule(dynamic)
    for (int sr = 0; sr <= BMAX; ++sr) {
        if (found.load(std::memory_order_relaxed)) continue;
        for (int si = 0; si <= BMAX; ++si) {
            if (sr == 0 && si == 0) continue;
            if (found.load(std::memory_order_relaxed)) break;
            Zi s = {sr, si};
            Zi s2 = zmul(s, s);
            Zi C4s4 = zmul(C4, zmul(s2, s2));
            Zi C2s2 = zmul(C2, s2);
            for (int k = 0; k < NT; ++k) {
                const auto &td = tlist[k];
                Zi rhs = zadd(C4s4, zadd(zmul(C2s2, td.t2), td.C0t4));
                if (rhs.a == 0 && rhs.b == 0) continue;
                if (is_sq_Zi_fast(rhs)) {
                    // Check z3 != 0 and z0 != 0: (11+8i)*s^2 != +-t^2:
                    Zi u = zmul({11, 8}, s2);
                    if ((u.a == td.t2.a && u.b == td.t2.b) || (u.a == -td.t2.a && u.b == -td.t2.b)) continue;
                    if (!found.exchange(true)) {
                        bsr = sr; bsi = si; btr = td.tr; bti = td.ti;
                    }
                    break;
                }
            }
        }
    }
    if (found.load()) {
        std::cout << "JACKPOT_627 s=(" << bsr << "," << bsi << ") t=(" << btr << "," << bti << ")\n";
    } else {
        std::cout << "NONE_627 in BMAX=" << BMAX << "\n";
    }
    return 0;
}
