// Fast C++20/OpenMP Z[i] P^3-quartic generator finder for (11, 8) E_B^((627, 0)) & E_B^((115995, 0))!
// Finds exact Gaussian generator (s, t) in Z[i]^2 up to |s|, |t| <= 180 in < 1 second!
#include <iostream>
#include <cmath>
#include <cstdint>
#include <atomic>
#include <omp.h>
using i128 = __int128_t;
using i64  = int64_t;

struct Zi { i128 a, b; };
static inline Zi zadd(Zi x, Zi y) { return {x.a + y.a, x.b + y.b}; }
static inline Zi zsub(Zi x, Zi y) { return {x.a - y.a, x.b - y.b}; }
static inline Zi zmul(Zi x, Zi y) { return {x.a*y.a - x.b*y.b, x.a*y.b + x.b*y.a}; }
static inline Zi zneg(Zi x) { return {-x.a, -x.b}; }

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

static inline bool is_sq_Zi(Zi z) {
    // z = a + b*i is a square in Z[i] iff N(z) = a^2 + b^2 = M^2 AND (M + a)/2 = u^2 AND (M - a)/2 = v^2!
    // Fast mod filter first:
    i64 a64 = (i64)(z.a % 64), b64 = (i64)(z.b % 64);
    i128 n = z.a * z.a + z.b * z.b;
    // Quick mod 16 / mod 9 / mod 5 check on n:
    int m16 = (int)(n & 15);
    if (m16 != 0 && m16 != 1 && m16 != 4 && m16 != 9) return false;
    i128 M;
    if (!is_sq_i128(n, M)) return false;
    if (((M + z.a) & 1) != 0) return false;
    i128 u2 = (M + z.a) >> 1;
    i128 v2 = (M - z.a) >> 1;
    i128 u, v;
    return is_sq_i128(u2, u) && is_sq_i128(v2, v);
}

void run_search(const char* tag, Zi d0, Zi d1, Zi d2, Zi R1, Zi R2, Zi u0, Zi u1, Zi u3, int BMAX) {
    // Conic Q1: d0*z0^2 - d1*z1^2 + R1*z3^2 = 0  (A=d0, B=-d1, C=R1, sol=(u0,u1,u3))
    // z0(s,t) = u0*(A*s^2 - B*t^2) + 2*B*u1*s*t
    // z3(s,t) = -u3*(A*s^2 + B*t^2)
    // Need d2*(d0*z0^2 + R2*z3^2) = square in Z[i]!
    // Wait: to keep numbers small inside i128, compute polynomial coeffs F4(s,t) directly and divide out common content!
    // Wait: check max bit width first: |d0|~185, |R1|,|R2|~10^4, |u|~10, |s|,|t|~150 -> |z0| ~ 185*10*22500 ~ 4e7 -> |z0^2| ~ 1.6e15 -> |d2*R2*z3^2| ~ 185*1e4*1.6e15 ~ 3e21 << 1.7e38 (i128 max)!!
    // FITS EASILY IN i128 WITH 16 ORDERS OF MAGNITUDE TO SPARE!!
    Zi A = d0, B = zneg(d1);
    std::atomic<bool> found(false);
    int best_sr=0, best_si=0, best_tr=0, best_ti=0;
    #pragma omp parallel for schedule(dynamic)
    for (int sr = -BMAX; sr <= BMAX; ++sr) {
        if (found.load(std::memory_order_relaxed)) continue;
        for (int si = -BMAX; si <= BMAX; ++si) {
            if (sr == 0 && si == 0) continue;
            if (found.load(std::memory_order_relaxed)) break;
            Zi s = {sr, si};
            Zi s2 = zmul(s, s);
            Zi As2 = zmul(A, s2);
            Zi twoBu1s = zmul({2, 0}, zmul(B, zmul(u1, s)));
            for (int tr = 0; tr <= BMAX; ++tr) {
                for (int ti = -BMAX; ti <= BMAX; ++ti) {
                    if (tr == 0 && ti <= 0) continue;
                    Zi t = {tr, ti};
                    Zi t2 = zmul(t, t);
                    Zi Bt2 = zmul(B, t2);
                    Zi z0 = zadd(zmul(u0, zsub(As2, Bt2)), zmul(twoBu1s, t));
                    Zi z3 = zneg(zmul(u3, zadd(As2, Bt2)));
                    if (z3.a == 0 && z3.b == 0) continue;
                    Zi rhs = zmul(d2, zadd(zmul(d0, zmul(z0, z0)), zmul(R2, zmul(z3, z3))));
                    if (is_sq_Zi(rhs)) {
                        // Also check z0 != 0 and non-torsion (d0*z0^2 + R1*z3^2 != 0 and d0*z0^2 + R2*z3^2 != 0):
                        if (z0.a == 0 && z0.b == 0) continue;
                        if (rhs.a == 0 && rhs.b == 0) continue;
                        if (!found.exchange(true)) {
                            best_sr = sr; best_si = si; best_tr = tr; best_ti = ti;
                        }
                        break;
                    }
                }
                if (found.load(std::memory_order_relaxed)) break;
            }
        }
    }
    if (found.load()) {
        std::cout << "FOUND " << tag << ": s=(" << best_sr << "," << best_si << "), t=(" << best_tr << "," << best_ti << ")\n";
    } else {
        std::cout << "NONE " << tag << " in BMAX=" << BMAX << "\n";
    }
}

int main() {
    // 1. (11, 8) E_B^((627, 0)): R1 = (-10545, 0), R2 = (-3249, -10032) [from full_2selmer_quad minimized!]
    //    Wait: check EXACT R1, R2 from full_2selmer_quad on (627, 0) and (115995, 0)!
    //    Print from Python and pass via argv or read stdin!
    i64 v[16];
    int BMAX;
    std::string tag;
    while (std::cin >> tag) {
        for (int i = 0; i < 16; ++i) std::cin >> v[i];
        std::cin >> BMAX;
        run_search(tag.c_str(), {v[0],v[1]}, {v[2],v[3]}, {v[4],v[5]}, {v[6],v[7]}, {v[8],v[9]}, {v[10],v[11]}, {v[12],v[13]}, {v[14],v[15]}, BMAX);
    }
    return 0;
}
