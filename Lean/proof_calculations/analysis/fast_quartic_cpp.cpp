// Fast C++20/OpenMP exact quartic point finder: d1*x^4 + a*x^2*z^2 + d2*z^4 = y^2
#include <atomic>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <string>

using i64 = int64_t;
using i128 = __int128;
using u64 = uint64_t;
using u128 = unsigned __int128;

static u64 QR64 = 0, QR63 = 0, QR61 = 0, QR55 = 0;

static inline bool is_sq128(i128 v, u64& r_out) {
    if (v <= 0) return false;
    u128 n = (u128)v;
    if (!((QR64 >> ((u64)n & 63)) & 1ULL)) return false;
    if (!((QR63 >> (u64)(n % 63)) & 1ULL)) return false;
    if (!((QR61 >> (u64)(n % 61)) & 1ULL)) return false;
    if (!((QR55 >> (u64)(n % 55)) & 1ULL)) return false;
    long double ap = std::sqrt((long double)n);
    u128 x = (ap >= 18446744073709551615.0L) ? (u128)UINT64_MAX : (u128)ap;
    if (x == 0) x = 1;
    for (int i = 0; i < 3; ++i) x = (x + n / x) >> 1;
    while (x * x > n) --x;
    while ((x + 1) * (x + 1) <= n) ++x;
    if (x * x == n) { r_out = (u64)x; return true; }
    return false;
}

int main(int argc, char** argv) {
    if (argc < 5) { std::cerr << "usage: d1 a d2 max_xz\n"; return 1; }
    for (u64 i = 0; i < 64; ++i) QR64 |= (1ULL << ((i * i) & 63));
    for (u64 i = 0; i < 63; ++i) QR63 |= (1ULL << ((i * i) % 63));
    for (u64 i = 0; i < 61; ++i) QR61 |= (1ULL << ((i * i) % 61));
    for (u64 i = 0; i < 55; ++i) QR55 |= (1ULL << ((i * i) % 55));

    i128 d1 = std::stoll(argv[1]);
    i128 a  = std::stoll(argv[2]);
    i128 d2 = std::stoll(argv[3]);
    int max_xz = std::stoi(argv[4]);

    std::atomic<bool> found{false};
    int fx = 0, fz = 0;
    u64 fy = 0;

    #pragma omp parallel for schedule(dynamic, 16)
    for (int s = 2; s <= 2 * max_xz; ++s) {
        if (found.load(std::memory_order_relaxed)) continue;
        int xlo = std::max(1, s - max_xz);
        int xhi = std::min(max_xz, s - 1);
        for (int x = xlo; x <= xhi; ++x) {
            int z = s - x;
            if (std::gcd(x, z) != 1) continue;
            i128 x2 = (i128)x * x, z2 = (i128)z * z;
            i128 val = d1 * x2 * x2 + a * x2 * z2 + d2 * z2 * z2;
            u64 r = 0;
            if (is_sq128(val, r)) {
                #pragma omp critical
                {
                    if (!found.load()) {
                        found.store(true);
                        fx = x; fz = z; fy = r;
                    }
                }
                break;
            }
        }
    }
    if (found.load()) {
        std::cout << "FOUND " << fx << " " << fz << " " << fy << "\n";
    } else {
        std::cout << "NONE\n";
    }
    return 0;
}
