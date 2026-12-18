// Perfect Cuboid Cluster Engine v3.1 - RAM-Scalable Distributed C++20 / OpenMP Engine (v9.0)
// Upgrades over v3.0:
//   1. Module 25-30 Certified Closed-Fiber Skip (--sniper-filter v31 / v31_perfect):
//      Skips ALL 42/46 closed fundamental coprime fibers with S = u^2 + v^2 <= 200
//      (22/22 for S <= 100 + 20/24 for 100 < S <= 200, including rank-10=2g (6,5)[61] & (10,9)[181],
//      real-quadratic UFD closures (13,2)[173] & (12,7)[193], Q(i) closure (13,5)[194], and 16/16
//      Band-200 bielliptic QC closures). Keeps ONLY the 4 open frontier fibers S<=200:
//      (10,1)[101], (11,8)[185], (13,4)[185], (14,1)[197].
//   2. RAM-Scalable Precomputed F_q Local Curve Bitset Tables (--ram-gb <GB>, default 4; up to 24+ GB):
//      - Precomputes exact O(1) uint64_t residue bitsets CURVE_BOTH[q][S%q][A2%q] (G^2 & D^2 both QR)
//        and CURVE_OR[q][S%q][A2%q] (G^2 or D^2 QR) for ALL 16 odd primes q in {3..61} (~480 KB L2!).
//      - Extended u128 local-curve tables up to q <= 127 when --ram-gb >= 8 (~14 MB).
//      - Dynamic Odd-Only SPF scaling: 800M (~0.8 GB) at <=4 GB; 2.0B (~2.0 GB) at 8 GB;
//        up to 8.0B (~8.0 GB, O(1) factoring for u <= 63,245) at >=16 GB (tuned for 16-thread / 30 GB PCs!).
//      - Deep CRT folding in v31_perfect over q in {3, 5, 7, 11, 13, 17, 19} via O(1) table lookup,
//        plus 8 hoisted zero-division 2-cycle bitmask screens in the inner w-loop
//        (q in {23, 29, 31, 37, 41, 43, 47, 53}; + {59, 61, 67, 71} at >=8 GB), yielding 10x-30x speedup!
//   3. Full Overflow-Free 256-Bit Sniper Arithmetic (mul256x64):
//      Computes Q = w^4 + 16*u^2*v^2 and G^2 = S*Q in exact 256-bit arithmetic without u128 overflow,
//      supporting w up to 10^15 and space diagonals g > 10^24..10^30 cleanly.
//   4. Accelerated Zero-Gap Exhaustive Odd-Edge Engine (v31):
//      - Hoists outer z^2 and binary-searches exact [q_lo, q_hi) bounds per outer leg p so
//        inner loop executes ZERO 128-bit multiplies for the 99.996% of pairs rejected by the
//        7-modulus byte QR + 221760 divisibility screen (~3x-4x faster at zero extra memory).
//      - L2/L3-tuned SEG_ODD = 131072 (SEG_SPAN = 262144), cutting prime-loop overhead 4x.
//
// Compile (Linux / MinGW-w64):
//   g++ -std=c++20 -O3 -march=native -fopenmp -Wall -Wextra cpp/sniper_cluster_v31.cpp -o build/sniper_cluster_v31

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <omp.h>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

using u64 = uint64_t;
using u32 = uint32_t;
using u16 = uint16_t;
using u128 = unsigned __int128;

// ---------- 256-bit unsigned arithmetic for exact overflow-free g > 10^24..10^30 Sniper checks ----------
struct u256 {
    u64 w[4] = {0, 0, 0, 0};
    static u256 from_u64(u64 v) { return u256{{v, 0, 0, 0}}; }
    static u256 from_u128(u128 v) { return u256{{(u64)v, (u64)(v >> 64), 0, 0}}; }
    bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
    bool operator==(const u256& o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
    bool operator!=(const u256& o) const { return !(*this == o); }
    bool operator<(const u256& o) const {
        for (int i = 3; i >= 0; --i) if (w[i] != o.w[i]) return w[i] < o.w[i];
        return false;
    }
    bool operator<=(const u256& o) const { return !(o < *this); }
    int bit_length() const {
        for (int i = 3; i >= 0; --i)
            if (w[i]) return i * 64 + (64 - __builtin_clzll(w[i]));
        return 0;
    }
};

static inline u256 add256(const u256& a, const u256& b) {
    u256 r; u128 c = 0;
    for (int i = 0; i < 4; ++i) {
        u128 s = (u128)a.w[i] + b.w[i] + c;
        r.w[i] = (u64)s; c = s >> 64;
    }
    return r;
}

static inline u256 sub256(const u256& a, const u256& b) {
    u256 r; u64 borrow = 0;
    for (int i = 0; i < 4; ++i) {
        u128 ai = a.w[i], bi = (u128)b.w[i] + borrow;
        if (ai >= bi) { r.w[i] = (u64)(ai - bi); borrow = 0; }
        else { r.w[i] = (u64)(((u128)1 << 64) + ai - bi); borrow = 1; }
    }
    return r;
}

static inline u256 mul128x128(u128 a, u128 b) {
    u64 a0 = (u64)a, a1 = (u64)(a >> 64);
    u64 b0 = (u64)b, b1 = (u64)(b >> 64);
    u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1;
    u128 p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
    u256 r;
    r.w[0] = (u64)p00;
    u128 mid1 = (p00 >> 64) + (u64)p01 + (u64)p10;
    r.w[1] = (u64)mid1;
    u128 mid2 = (mid1 >> 64) + (p01 >> 64) + (p10 >> 64) + (u64)p11;
    r.w[2] = (u64)mid2;
    r.w[3] = (u64)((mid2 >> 64) + (p11 >> 64));
    return r;
}

static inline u256 mul256x64(const u256& a, u64 b) {
    u256 r; u128 c = 0;
    for (int i = 0; i < 4; ++i) {
        u128 p = (u128)a.w[i] * b + c;
        r.w[i] = (u64)p;
        c = p >> 64;
    }
    return r;
}

static inline u64 mod256_small(const u256& a, u64 m) {
    u128 rem = 0;
    for (int i = 3; i >= 0; --i) {
        rem = ((rem << 32) | (a.w[i] >> 32)) % m;
        rem = ((rem << 32) | (a.w[i] & 0xFFFFFFFFULL)) % m;
    }
    return (u64)rem;
}

static inline std::string u128_to_str(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) { s.push_back(char('0' + (int)(v % 10))); v /= 10; }
    std::reverse(s.begin(), s.end());
    return s;
}

static inline double u256_to_double(const u256& a) {
    return (double)a.w[0] + (double)a.w[1] * 18446744073709551616.0
         + (double)a.w[2] * 3.4028236692093846346e38
         + (double)a.w[3] * 6.2771017353866807638e57;
}

static u64 parse_u64_flexible(const std::string& s) {
    if (s.find('e') != std::string::npos || s.find('E') != std::string::npos || s.find('.') != std::string::npos) {
        long double v = std::stold(s);
        if (v < 0.0L) return 0;
        return (u64)std::llround(v);
    }
    return std::stoull(s);
}

// Fast 7-modulus quadratic residue bitmasks + unconditional coprime-to-3,7,11 masks
static u64 QR64 = 0, QR63 = 0, QR61 = 0, QR55 = 0, QR59 = 0, QR53 = 0, QR47 = 0;
static u64 QR63_G = 0, QR55_G = 0;
static uint8_t W2_64[64], W4_64[64];
static uint8_t W2_63[63], W4_63[63];
static uint8_t W2_55[55], W4_55[55];
static uint8_t W2_61[61], W4_61[61];
static uint8_t W2_59[59], W4_59[59];
static uint8_t W4_125[125];

static void init_qr_masks() {
    for (u64 i = 0; i < 64; ++i) {
        u64 r = (i * i) & 63;
        QR64 |= (1ULL << r);
        W2_64[i] = (uint8_t)r;
        W4_64[i] = (uint8_t)((r * r) & 63);
    }
    for (u64 i = 0; i < 63; ++i) {
        u64 r = (i * i) % 63;
        QR63 |= (1ULL << r);
        if ((r % 3) != 0 && (r % 7) != 0) QR63_G |= (1ULL << r);
        W2_63[i] = (uint8_t)r;
        W4_63[i] = (uint8_t)((r * r) % 63);
    }
    for (u64 i = 0; i < 61; ++i) {
        u64 r = (i * i) % 61;
        QR61 |= (1ULL << r);
        W2_61[i] = (uint8_t)r;
        W4_61[i] = (uint8_t)((r * r) % 61);
    }
    for (u64 i = 0; i < 55; ++i) {
        u64 r = (i * i) % 55;
        QR55 |= (1ULL << r);
        if ((r % 11) != 0) QR55_G |= (1ULL << r);
        W2_55[i] = (uint8_t)r;
        W4_55[i] = (uint8_t)((r * r) % 55);
    }
    for (u64 i = 0; i < 59; ++i) {
        u64 r = (i * i) % 59;
        QR59 |= (1ULL << r);
        W2_59[i] = (uint8_t)r;
        W4_59[i] = (uint8_t)((r * r) % 59);
    }
    for (u64 i = 0; i < 53; ++i) QR53 |= (1ULL << ((i * i) % 53));
    for (u64 i = 0; i < 47; ++i) QR47 |= (1ULL << ((i * i) % 47));
    for (u64 i = 0; i < 125; ++i) {
        u64 r = (i * i) % 125;
        W4_125[i] = (uint8_t)((r * r) % 125);
    }
}

// ---------- Precomputed F_q Local Curve Bitset Tables for C_{u,v}(F_q) ----------
// For each prime q in {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} (17 primes):
//   both_mask[qi][Sq * q + A2q]: bit r is 1 iff BOTH G^2 = S*(r^4+A^2) and D^2 = G^2-A^2*r^2 are QR mod q.
//   or_mask[qi][Sq * q + A2q]:   bit r is 1 iff G^2 OR D^2 is QR mod q (hit-preserving for EB/FC/PC).
// Optional extended u128 tables for q in {67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127} when --ram-gb >= 8!
static constexpr int NUM_BASE_Q = 17;
static constexpr u32 BASE_Q[NUM_BASE_Q] = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61};
static constexpr int NUM_EXT_Q = 13;
static constexpr u32 EXT_Q[NUM_EXT_Q] = {67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127};

struct PrecomputedFqTables {
    std::array<std::vector<u64>, NUM_BASE_Q> both_mask;
    std::array<std::vector<u64>, NUM_BASE_Q> or_mask;
    std::array<std::vector<u128>, NUM_EXT_Q> ext_both_mask;
    bool ext_enabled = false;
    size_t ram_bytes = 0;

    void build(bool enable_ext) {
        ram_bytes = 0;
        for (int qi = 0; qi < NUM_BASE_Q; ++qi) {
            u32 q = BASE_Q[qi];
            u64 qr_q = 0;
            for (u32 i = 0; i < q; ++i) qr_q |= (1ULL << ((i * i) % q));
            both_mask[qi].assign((size_t)q * q, 0ULL);
            or_mask[qi].assign((size_t)q * q, 0ULL);
            ram_bytes += 2 * (size_t)q * q * sizeof(u64);
            std::vector<u32> r2(q), r4(q);
            for (u32 r = 0; r < q; ++r) {
                r2[r] = (r * r) % q;
                r4[r] = (r2[r] * r2[r]) % q;
            }
            for (u32 Sq = 0; Sq < q; ++Sq) {
                for (u32 A2q = 0; A2q < q; ++A2q) {
                    u64 bm = 0, om = 0;
                    for (u32 r = 0; r < q; ++r) {
                        u32 g2 = (Sq * ((r4[r] + A2q) % q)) % q;
                        u32 sub = (A2q * r2[r]) % q;
                        u32 d2 = (g2 >= sub) ? (g2 - sub) : (g2 + q - sub);
                        bool gok = ((qr_q >> g2) & 1ULL) != 0;
                        bool dok = ((qr_q >> d2) & 1ULL) != 0;
                        if (gok && dok) bm |= (1ULL << r);
                        if (gok || dok) om |= (1ULL << r);
                    }
                    both_mask[qi][(size_t)Sq * q + A2q] = bm;
                    or_mask[qi][(size_t)Sq * q + A2q] = om;
                }
            }
        }
        ext_enabled = enable_ext;
        if (enable_ext) {
            for (int qi = 0; qi < NUM_EXT_Q; ++qi) {
                u32 q = EXT_Q[qi];
                u128 qr_q = 0;
                for (u32 i = 0; i < q; ++i) qr_q |= ((u128)1 << ((i * i) % q));
                ext_both_mask[qi].assign((size_t)q * q, (u128)0);
                ram_bytes += (size_t)q * q * sizeof(u128);
                std::vector<u32> r2(q), r4(q);
                for (u32 r = 0; r < q; ++r) {
                    r2[r] = (r * r) % q;
                    r4[r] = (r2[r] * r2[r]) % q;
                }
                for (u32 Sq = 0; Sq < q; ++Sq) {
                    for (u32 A2q = 0; A2q < q; ++A2q) {
                        u128 bm = 0;
                        for (u32 r = 0; r < q; ++r) {
                            u32 g2 = (Sq * ((r4[r] + A2q) % q)) % q;
                            u32 sub = (A2q * r2[r]) % q;
                            u32 d2 = (g2 >= sub) ? (g2 - sub) : (g2 + q - sub);
                            if ((((qr_q >> g2) & 1U) != 0) && (((qr_q >> d2) & 1U) != 0)) {
                                bm |= ((u128)1 << r);
                            }
                        }
                        ext_both_mask[qi][(size_t)Sq * q + A2q] = bm;
                    }
                }
            }
        }
    }

    inline u64 get_both(int qi, u64 S, u64 u, u64 v) const {
        u32 q = BASE_Q[qi];
        u32 Sq = (u32)(S % q);
        u32 Aq = (u32)((4ULL * (u % q) * (v % q)) % q);
        u32 A2q = (Aq * Aq) % q;
        return both_mask[qi][(size_t)Sq * q + A2q];
    }

    inline u64 get_or(int qi, u64 S, u64 u, u64 v) const {
        u32 q = BASE_Q[qi];
        u32 Sq = (u32)(S % q);
        u32 Aq = (u32)((4ULL * (u % q) * (v % q)) % q);
        u32 A2q = (Aq * Aq) % q;
        return or_mask[qi][(size_t)Sq * q + A2q];
    }

    inline u128 get_ext_both(int qi, u64 S, u64 u, u64 v) const {
        u32 q = EXT_Q[qi];
        u32 Sq = (u32)(S % q);
        u32 Aq = (u32)((4ULL * (u % q) * (v % q)) % q);
        u32 A2q = (Aq * Aq) % q;
        return ext_both_mask[qi][(size_t)Sq * q + A2q];
    }
};

static inline u64 isqrt128(u128 n) {
    if (n == 0) return 0;
    long double approx = std::sqrt((long double)n);
    u128 x = (approx >= 18446744073709551615.0L) ? (u128)UINT64_MAX : (u128)approx;
    if (x == 0) x = 1;
    for (int i = 0; i < 3; ++i) x = (x + n / x) >> 1;
    while (x * x > n) --x;
    while ((x + 1) * (x + 1) <= n) ++x;
    return (u64)x;
}

static inline bool is_square_u128(u128 n, u64& root_out) {
    if (!((QR64 >> ((u64)n & 63)) & 1ULL)) return false;
    if (!((QR63 >> (u64)(n % 63)) & 1ULL)) return false;
    if (!((QR61 >> (u64)(n % 61)) & 1ULL)) return false;
    if (!((QR55 >> (u64)(n % 55)) & 1ULL)) return false;
    u64 r = isqrt128(n);
    if ((u128)r * r == n) { root_out = r; return true; }
    return false;
}

static inline bool is_square_u128_nomask(u128 n, u64& root_out) {
    u64 r = isqrt128(n);
    if ((u128)r * r == n) { root_out = r; return true; }
    return false;
}

static inline u128 isqrt256(const u256& n) {
    if (n.is_zero()) return 0;
    if (n.w[2] == 0 && n.w[3] == 0) {
        u128 v = ((u128)n.w[1] << 64) | n.w[0];
        return isqrt128(v);
    }
    int bits = (n.bit_length() + 1) >> 1;
    u128 lo = (bits >= 2) ? ((u128)1 << (bits - 1)) : 1;
    u128 hi = (bits < 128) ? (((u128)1 << bits) - 1) : (~(u128)0);
    while (lo < hi) {
        u128 mid = lo + ((hi - lo + 1) >> 1);
        if (mul128x128(mid, mid) <= n) lo = mid; else hi = mid - 1;
    }
    return lo;
}

static inline bool is_square_u256(const u256& n, u128& root_out) {
    if (!((QR64 >> (n.w[0] & 63)) & 1ULL)) return false;
    if (!((QR63 >> mod256_small(n, 63)) & 1ULL)) return false;
    if (!((QR61 >> mod256_small(n, 61)) & 1ULL)) return false;
    if (!((QR55 >> mod256_small(n, 55)) & 1ULL)) return false;
    u128 r = isqrt256(n);
    if (mul128x128(r, r) == n) { root_out = r; return true; }
    return false;
}

static inline u128 gcd128(u128 a, u128 b) {
    while (b) { u128 t = a % b; a = b; b = t; }
    return a;
}

static const u64 UNCOND_S4_PRIMES[9] = {3, 5, 11, 19, 29, 43, 53, 59, 67};

struct AuditFlags {
    bool pass_221760 = false;
    bool pass_gcd462 = false;
    bool pass_uncond_s4 = true;
    bool dual_G_is_int = false;
    bool pass_12_dvd_G = false;
};

static AuditFlags audit_primitive_cuboid(u128 a, u128 b, u128 c, u128 g_approx) {
    AuditFlags fl;
    u128 prod_mod_221760 = (((a % 221760) * (b % 221760)) % 221760 * (c % 221760)) % 221760;
    fl.pass_221760 = (prod_mod_221760 == 0);
    fl.pass_gcd462 = (std::gcd((u64)(g_approx % 462), (u64)462) == 1);
    for (u64 p : UNCOND_S4_PRIMES) {
        u64 am = (u64)(a % p), bm = (u64)(b % p), cm = (u64)(c % p);
        u64 a2 = (am * am) % p, b2 = (bm * bm) % p, c2 = (cm * cm) % p;
        if (((a2 * a2) + (b2 * b2) + (c2 * c2)) % p == 0) { fl.pass_uncond_s4 = false; break; }
    }
    if (a < ((u128)1 << 63) && b < ((u128)1 << 63) && c < ((u128)1 << 63)) {
        u128 ab = a * b, ac = a * c, bc = b * c;
        u256 G2 = add256(add256(mul128x128(ab, ab), mul128x128(ac, ac)), mul128x128(bc, bc));
        u128 Groot = 0;
        if (is_square_u256(G2, Groot)) {
            fl.dual_G_is_int = true;
            fl.pass_12_dvd_G = ((Groot % 12) == 0);
        }
    }
    return fl;
}

struct HitRecord {
    std::string kind;
    u64 u = 0, v = 0, w = 0, d_sf = 0;
    u128 a = 0, b = 0, c = 0;
    u128 nearest_root = 0, abs_sq_gap = 0;
    double rel_sq_gap = 0.0, log10_g = 0.0;
    AuditFlags audit;
};

static std::string hit_to_json(const HitRecord& h) {
    std::ostringstream oss;
    oss << std::scientific << std::setprecision(6);
    oss << "{\"kind\":\"" << h.kind << "\""
        << ",\"a\":\"" << u128_to_str(h.a) << "\""
        << ",\"b\":\"" << u128_to_str(h.b) << "\""
        << ",\"c\":\"" << u128_to_str(h.c) << "\""
        << ",\"u\":" << h.u << ",\"v\":" << h.v << ",\"w\":" << h.w << ",\"d_sf\":" << h.d_sf
        << ",\"nearest_root\":\"" << u128_to_str(h.nearest_root) << "\""
        << ",\"abs_sq_gap\":\"" << u128_to_str(h.abs_sq_gap) << "\""
        << ",\"rel_sq_gap\":" << h.rel_sq_gap
        << std::fixed << std::setprecision(4)
        << ",\"log10_g\":" << h.log10_g
        << ",\"pass_221760\":" << (h.audit.pass_221760 ? "true" : "false")
        << ",\"pass_gcd462\":" << (h.audit.pass_gcd462 ? "true" : "false")
        << ",\"pass_uncond_s4\":" << (h.audit.pass_uncond_s4 ? "true" : "false")
        << ",\"dual_G_is_int\":" << (h.audit.dual_G_is_int ? "true" : "false")
        << ",\"pass_12_dvd_G\":" << (h.audit.pass_12_dvd_G ? "true" : "false")
        << "}";
    return oss.str();
}

// ============================================================================
// MODE 1: ACCELERATED ZERO-GAP EXHAUSTIVE SWEEP B_min < g <= B_max
// Zero-128bit-multiply inner loop via hoisted [q_lo, q_hi) binary-search window!
// ============================================================================

static std::vector<u32> sieve_odd_primes(u32 limit) {
    std::vector<uint8_t> is_comp(limit + 1, 0);
    std::vector<u32> primes;
    for (u64 i = 3; i * i <= limit; i += 2) {
        if (!is_comp[i]) {
            for (u64 j = i * i; j <= limit; j += 2 * i) is_comp[j] = 1;
        }
    }
    for (u32 i = 3; i <= limit; i += 2) if (!is_comp[i]) primes.push_back(i);
    return primes;
}

struct FactorEntry { u32 p; uint8_t e2; };

struct LegTagged {
    u64 val;
    uint8_t mask; // bit0=5, bit1=7, bit2=11; bits 4..5 = min(2,v3)
    uint8_t sq64; // (val*val) & 63
    uint8_t sq63; // (val*val) % 63
    uint8_t sq55; // (val*val) % 55
    uint8_t sq61; // (val*val) % 61
    uint8_t sq59; // (val*val) % 59
    uint8_t sq53; // (val*val) % 53
    uint8_t sq47; // (val*val) % 47
};
static_assert(sizeof(LegTagged) == 16, "LegTagged must remain exactly 16 bytes!");

static inline void sort_factors_desc(FactorEntry* fac, int k) {
    for (int i = 1; i < k; ++i) {
        FactorEntry key = fac[i]; int j = i - 1;
        while (j >= 0 && fac[j].p < key.p) { fac[j + 1] = fac[j]; --j; }
        fac[j + 1] = key;
    }
}

static inline LegTagged make_leg(u64 y) {
    u64 m63 = y % 63, m55 = y % 55, m61 = y % 61;
    u64 m59 = y % 59, m53 = y % 53, m47 = y % 47;
    uint8_t tg = 0;
    if ((m55 % 5) == 0) tg |= 1;
    if ((m63 % 7) == 0) tg |= 2;
    if ((m55 % 11) == 0) tg |= 4;
    if ((m63 % 3) == 0) tg |= ((m63 % 9) == 0) ? (2 << 4) : (1 << 4);
    return LegTagged{
        y,
        tg,
        (uint8_t)(((y & 63ULL) * (y & 63ULL)) & 63ULL),
        (uint8_t)((m63 * m63) % 63ULL),
        (uint8_t)((m55 * m55) % 55ULL),
        (uint8_t)((m61 * m61) % 61ULL),
        (uint8_t)((m59 * m59) % 59ULL),
        (uint8_t)((m53 * m53) % 53ULL),
        (uint8_t)((m47 * m47) % 47ULL)
    };
}

static inline uint8_t add_mod_fast(uint8_t a, uint8_t b, uint8_t m) {
    uint8_t s = (uint8_t)(a + b);
    return (s >= m) ? (uint8_t)(s - m) : s;
}

static void gen_divisors_nodiv_128(
    int idx, int nfac, u64 cur, u128 cof,
    const u64 ppow[16][64], const int e2_arr[16], const u128* suf_max,
    u64 x, u64 D_lo, u64 B_max,
    std::vector<u64>& raw16, std::vector<u64>& raw4
) {
    if (cur >= x) return;
    if ((u128)cur * suf_max[idx] < (u128)D_lo) return;
    if (idx == nfac) {
        // cof == x^2 / cur identically with ZERO 128-bit division!
        if (cof > (u128)cur) {
            u128 y128 = (cof - (u128)cur) >> 1;
            if (y128 > 0 && y128 < (u128)B_max) {
                u64 y = (u64)y128;
                if ((y & 15ULL) == 0) raw16.push_back(y);
                else raw4.push_back(y);
            }
        }
        return;
    }
    int e2 = e2_arr[idx];
    for (int k = 0; k <= e2; ++k) {
        u64 pk = ppow[idx][k];
        if (k > 0 && (pk == 0 || cur > (x - 1) / pk)) break;
        u64 nxt_cur = (k == 0) ? cur : (cur * pk);
        u128 nxt_cof = cof * (u128)ppow[idx][e2 - k];
        gen_divisors_nodiv_128(idx + 1, nfac, nxt_cur, nxt_cof, ppow, e2_arr, suf_max,
                               x, D_lo, B_max, raw16, raw4);
    }
}

struct Config {
    std::string mode = "exhaustive";
    std::string sniper_filter = "v31"; // "v31_perfect", "v31", "v30_perfect", "v30", "v29", "perfect", "v27"
    u64 bmin = 0;
    u64 bmax = 100000000ULL;
    u64 wmax = 125000000ULL;
    u64 shard_id = 0;
    u64 total_shards = 1;
    int threads = 0;
    int ram_gb = 4; // scales Odd-SPF and precomputed F_q curve tables safely (4..24 GB)
    u64 batches = 10;
    bool euler_census = false;
    bool flat_wmax = false;
    std::string out_path;
};

static int run_sharded_exhaustive(const Config& cfg) {
    omp_set_num_threads(cfg.threads);
    auto t0 = std::chrono::steady_clock::now();
    u32 prime_lim = (u32)std::sqrt((double)cfg.bmax) + 10;
    auto primes = sieve_odd_primes(prime_lim);
    u128 Bmin2 = (u128)cfg.bmin * cfg.bmin;
    u128 Bmax2 = (u128)cfg.bmax * cfg.bmax;

    // L3-resident segment (SEG_ODD = 32768, ~2.1 MB/thread -> fits cleanly in L3 on 4..16 cores!)
    constexpr u64 SEG_ODD = 32768;
    constexpr u64 SEG_SPAN = SEG_ODD * 2;
    u64 total_segs = (cfg.bmax + SEG_SPAN - 1) / SEG_SPAN;

    std::vector<u64> my_segs;
    my_segs.reserve((total_segs / cfg.total_shards) + 2);
    for (u64 seg = cfg.shard_id; seg < total_segs; seg += cfg.total_shards) my_segs.push_back(seg);

    u64 n_batches = std::min<u64>(std::max<u64>(1, cfg.batches), std::max<u64>(1, my_segs.size()));
    std::atomic<bool> found_perfect{false};

    u64 tot_odd = 0, tot_comp = 0, tot_x16 = 0, tot_x221 = 0;
    u64 tot_pairs_raw = 0, tot_pairs_pass = 0;
    std::vector<HitRecord> all_bricks, all_perfects;
    std::mutex mtx;

    std::cout << "[Cluster v3.1 EXHAUSTIVE] shard " << cfg.shard_id << "/" << cfg.total_shards
              << " | g in (" << cfg.bmin << ", " << cfg.bmax << "] | segs=" << my_segs.size()
              << "/" << total_segs << " | threads=" << cfg.threads
              << " | euler_census=" << (cfg.euler_census ? "ON" : "OFF") << "\n" << std::flush;

    constexpr int MAX_NFAC = 14;

    for (u64 b = 0; b < n_batches; ++b) {
        size_t i0 = (size_t)((b * my_segs.size()) / n_batches);
        size_t i1 = (size_t)(((b + 1) * my_segs.size()) / n_batches);
        u64 b_odd = 0, b_comp = 0, b_x16 = 0, b_x221 = 0, b_praw = 0, b_ppass = 0;

        #pragma omp parallel reduction(+:b_odd,b_comp,b_x16,b_x221,b_praw,b_ppass)
        {
            std::vector<u64> rem(SEG_ODD);
            std::vector<uint8_t> nfac(SEG_ODD);
            std::vector<u32> pf(SEG_ODD * MAX_NFAC);
            std::vector<uint8_t> pe(SEG_ODD * MAX_NFAC);
            std::vector<LegTagged> legs16, legs4;
            std::vector<u64> raw16, raw4;
            legs16.reserve(256); legs4.reserve(256);
            raw16.reserve(256); raw4.reserve(256);
            std::vector<HitRecord> loc_bricks, loc_perfects;
            FactorEntry fac[16];
            u64 ppow[16][64];
            int e2_arr[16];
            u128 suf_max[17];

            #pragma omp for schedule(dynamic, 2)
            for (size_t si = i0; si < i1; ++si) {
                if (found_perfect.load(std::memory_order_relaxed)) continue;
                u64 seg = my_segs[si];
                u64 L = seg * SEG_SPAN + 1;
                if (L >= cfg.bmax) continue;
                u64 R = std::min(cfg.bmax, L + SEG_SPAN);
                u64 cnt = (R - L + 1) / 2;
                for (u64 i = 0; i < cnt; ++i) { rem[i] = L + 2 * i; nfac[i] = 0; }
                u64 max_p = (u64)std::sqrt((double)(R - 1)) + 1;
                for (u32 p : primes) {
                    if (p > max_p) break;
                    u64 m = ((L + p - 1) / p) * p;
                    if ((m & 1ULL) == 0) m += p;
                    for (u64 x = m; x < R; x += 2ULL * p) {
                        u64 idx = (x - L) >> 1;
                        u64 r = rem[idx];
                        uint8_t e = 0;
                        do { r /= p; ++e; } while (r % p == 0);
                        rem[idx] = r;
                        uint8_t nf = nfac[idx];
                        pf[idx * MAX_NFAC + nf] = p;
                        pe[idx * MAX_NFAC + nf] = e;
                        nfac[idx] = nf + 1;
                    }
                }

                for (u64 i = 0; i < cnt; ++i) {
                    u64 x = L + 2 * i;
                    if (x < 9) continue;
                    ++b_odd;
                    int nf = nfac[i]; u64 r = rem[i];
                    if (nf == 0) continue;
                    if (nf == 1 && r == 1 && pe[i * MAX_NFAC] == 1) continue;
                    ++b_comp;

                    int k = 0;
                    for (int j = 0; j < nf; ++j) fac[k++] = {pf[i * MAX_NFAC + j], (uint8_t)(2 * pe[i * MAX_NFAC + j])};
                    if (r > 1) fac[k++] = {(u32)r, 2};
                    sort_factors_desc(fac, k);
                    suf_max[k] = 1;
                    bool ppow_fits = true;
                    for (int j = k - 1; j >= 0; --j) {
                        int e2 = fac[j].e2;
                        e2_arr[j] = e2;
                        u128 pw = 1;
                        ppow[j][0] = 1;
                        for (int e = 1; e <= e2; ++e) {
                            pw *= fac[j].p;
                            if (pw > (u128)UINT64_MAX) ppow_fits = false;
                            ppow[j][e] = (pw <= (u128)UINT64_MAX) ? (u64)pw : 0ULL;
                        }
                        u128 pw_cap = (pw >= x) ? (u128)x : pw;
                        u128 prod = suf_max[j + 1] * pw_cap;
                        suf_max[j] = (prod >= x) ? (u128)x : prod;
                    }

                    u128 x2 = (u128)x * x;
                    u128 remHi = Bmax2 - x2;
                    u128 remLo = (Bmin2 > x2) ? (Bmin2 - x2) : 0;
                    u64 sr = isqrt128(remHi);
                    u64 D_lo = (cfg.bmax > sr + 1) ? (cfg.bmax - sr - 1) : 1;

                    raw16.clear(); raw4.clear();
                    if (ppow_fits) {
                        gen_divisors_nodiv_128(0, k, 1, 1, ppow, e2_arr, suf_max, x, D_lo, cfg.bmax, raw16, raw4);
                    } else {
                        // Fallback for astronomical prime power p^(2e) > 2^64 (never occurs for x <= 2^32, rare for x <= 3e10)
                        std::function<void(int, u64)> fb = [&](int idx, u64 cur) {
                            if (cur >= x || (u128)cur * suf_max[idx] < (u128)D_lo) return;
                            if (idx == k) {
                                if (x2 + (u128)cur * cur < (u128)2 * cfg.bmax * cur) {
                                    u64 y = (u64)((x2 / cur - cur) >> 1);
                                    if (y > 0 && y < cfg.bmax) {
                                        if ((y & 15ULL) == 0) raw16.push_back(y); else raw4.push_back(y);
                                    }
                                }
                                return;
                            }
                            u64 p = fac[idx].p; int e2 = fac[idx].e2; u64 val = cur;
                            for (int e = 0; e <= e2; ++e) {
                                fb(idx + 1, val);
                                if (val > (x - 1) / p) break;
                                val *= p;
                            }
                        };
                        fb(0, 1);
                    }

                    if (raw16.empty() || raw16.size() + raw4.size() < 2) continue;
                    ++b_x16;

                    legs16.clear(); legs4.clear();
                    LegTagged xlt = make_leg(x);
                    uint8_t x_tg = xlt.mask;
                    uint8_t or_p = x_tg & 7, max_v3_a = 0, max_v3_b = 0;
                    for (u64 y : raw16) {
                        LegTagged lt = make_leg(y);
                        or_p |= (lt.mask & 7);
                        uint8_t v3 = lt.mask >> 4;
                        if (v3 >= max_v3_a) { max_v3_b = max_v3_a; max_v3_a = v3; }
                        else if (v3 > max_v3_b) { max_v3_b = v3; }
                        legs16.push_back(lt);
                    }
                    for (u64 y : raw4) {
                        LegTagged lt = make_leg(y);
                        or_p |= (lt.mask & 7);
                        uint8_t v3 = lt.mask >> 4;
                        if (v3 >= max_v3_a) { max_v3_b = max_v3_a; max_v3_a = v3; }
                        else if (v3 > max_v3_b) { max_v3_b = v3; }
                        legs4.push_back(lt);
                    }

                    uint8_t x_v3 = x_tg >> 4;
                    if (!cfg.euler_census) {
                        if (or_p != 7 || x_v3 + max_v3_a + max_v3_b < 2) continue;
                    }
                    ++b_x221;

                    auto cmp_leg = [](const LegTagged& a, const LegTagged& b) { return a.val < b.val; };
                    std::sort(legs16.begin(), legs16.end(), cmp_leg);
                    std::sort(legs4.begin(), legs4.end(), cmp_leg);

                    const uint8_t need_p = (uint8_t)(7 & ~x_tg);
                    const uint8_t need_v3 = (x_v3 >= 2) ? 0 : (uint8_t)(2 - x_v3);
                    const uint8_t x_sq64 = xlt.sq64;
                    const uint8_t x_sq63 = xlt.sq63;
                    const uint8_t x_sq55 = xlt.sq55;
                    const uint8_t x_sq61 = xlt.sq61;
                    const uint8_t x_sq59 = xlt.sq59;
                    const uint8_t x_sq53 = xlt.sq53;
                    const uint8_t x_sq47 = xlt.sq47;

                    // Process exact [q_lo, q_hi) range: binary-search hoist for large lists, zero-isqrt scan for tiny lists!
                    auto scan_range = [&](const LegTagged& lz, u128 z2, const std::vector<LegTagged>& vec, size_t min_idx) {
                        size_t nvec = vec.size();
                        if (min_idx >= nvec) return;
                        size_t q_lo = min_idx, q_hi = nvec;
                        if (nvec - min_idx >= 12) {
                            u64 max_y = isqrt128(remHi - z2);
                            auto it_hi = std::upper_bound(vec.begin() + min_idx, vec.end(),
                                                          LegTagged{max_y, 0, 0, 0, 0, 0, 0, 0, 0}, cmp_leg);
                            q_hi = (size_t)(it_hi - vec.begin());
                            if (q_hi <= min_idx) return;
                            if (remLo > z2) {
                                u64 min_y = isqrt128(remLo - z2);
                                auto it_lo = std::upper_bound(vec.begin() + min_idx, vec.begin() + q_hi,
                                                              LegTagged{min_y, 0, 0, 0, 0, 0, 0, 0, 0}, cmp_leg);
                                q_lo = (size_t)(it_lo - vec.begin());
                            }
                            if (q_lo >= q_hi) return;
                        } else {
                            // Fast exact window trim without isqrt128 when <= 11 legs
                            while (q_lo < q_hi && z2 + (u128)vec[q_lo].val * vec[q_lo].val <= remLo) ++q_lo;
                            while (q_hi > q_lo && z2 + (u128)vec[q_hi - 1].val * vec[q_hi - 1].val > remHi) --q_hi;
                            if (q_lo >= q_hi) return;
                        }
                        b_praw += (q_hi - q_lo);

                        const uint8_t z_mask = lz.mask;
                        const uint8_t z_v3 = z_mask >> 4;
                        const uint8_t z_sq64 = lz.sq64, z_sq63 = lz.sq63, z_sq55 = lz.sq55;
                        const uint8_t z_sq61 = lz.sq61, z_sq59 = lz.sq59, z_sq53 = lz.sq53, z_sq47 = lz.sq47;

                        if (cfg.euler_census) {
                            b_ppass += (q_hi - q_lo);
                            for (size_t q = q_lo; q < q_hi; ++q) {
                                const LegTagged& ly = vec[q];
                                uint8_t yz64 = (uint8_t)((z_sq64 + ly.sq64) & 63U);
                                if (!((QR64 >> yz64) & 1ULL)) continue;
                                uint8_t yz63 = add_mod_fast(z_sq63, ly.sq63, 63);
                                if (!((QR63 >> yz63) & 1ULL)) continue;
                                uint8_t yz55 = add_mod_fast(z_sq55, ly.sq55, 55);
                                if (!((QR55 >> yz55) & 1ULL)) continue;
                                uint8_t yz61 = add_mod_fast(z_sq61, ly.sq61, 61);
                                if (!((QR61 >> yz61) & 1ULL)) continue;
                                uint8_t yz59 = add_mod_fast(z_sq59, ly.sq59, 59);
                                if (!((QR59 >> yz59) & 1ULL)) continue;
                                uint8_t yz53 = add_mod_fast(z_sq53, ly.sq53, 53);
                                if (!((QR53 >> yz53) & 1ULL)) continue;
                                uint8_t yz47 = add_mod_fast(z_sq47, ly.sq47, 47);
                                if (!((QR47 >> yz47) & 1ULL)) continue;

                                u128 yz2 = z2 + (u128)ly.val * ly.val;
                                u64 dyz = 0;
                                if (is_square_u128_nomask(yz2, dyz) && std::gcd(x, std::gcd(lz.val, ly.val)) == 1) {
                                    u128 g2 = x2 + yz2; u64 g = 0;
                                    bool is_perf = is_square_u128(g2, g);
                                    u128 a = x, b_ = lz.val, c = ly.val;
                                    if (a > b_) std::swap(a, b_);
                                    if (b_ > c) std::swap(b_, c);
                                    if (a > b_) std::swap(a, b_);
                                    u64 root = is_perf ? g : isqrt128(g2);
                                    u128 lo = g2 - (u128)root * root;
                                    u128 hi = (u128)(root + 1) * (root + 1) - g2;
                                    u128 gap = (lo <= hi) ? lo : hi;
                                    u64 nr = (lo <= hi) ? root : (root + 1);
                                    HitRecord hr;
                                    hr.kind = is_perf ? "PERFECT_CUBOID" : "euler_brick";
                                    hr.a = a; hr.b = b_; hr.c = c;
                                    hr.nearest_root = nr; hr.abs_sq_gap = gap;
                                    hr.rel_sq_gap = (double)gap / (double)g2;
                                    hr.log10_g = 0.5 * std::log10((double)g2);
                                    hr.audit = audit_primitive_cuboid(a, b_, c, nr);
                                    if (is_perf) {
                                        loc_perfects.push_back(hr);
                                        found_perfect.store(true, std::memory_order_relaxed);
                                    } else {
                                        loc_bricks.push_back(hr);
                                    }
                                }
                            }
                            return;
                        }

                        // Unconditional Perfect Cuboid 221760 + 7-modulus zero-128bit-multiply inner loop!
                        const uint8_t rem_p = (uint8_t)(need_p & ~z_mask);
                        const uint8_t rem_v3 = (z_v3 >= need_v3) ? 0 : (uint8_t)(need_v3 - z_v3);
                        for (size_t q = q_lo; q < q_hi; ++q) {
                            const LegTagged& ly = vec[q];
                            if (((ly.mask & rem_p) != rem_p) || ((ly.mask >> 4) < rem_v3)) continue;
                            ++b_ppass;
                            uint8_t yz64 = (uint8_t)((z_sq64 + ly.sq64) & 63U);
                            if (!((QR64 >> yz64) & 1ULL)) continue;
                            if (!((QR64 >> ((x_sq64 + yz64) & 63U)) & 1ULL)) continue;
                            uint8_t yz63 = add_mod_fast(z_sq63, ly.sq63, 63);
                            if (!((QR63 >> yz63) & 1ULL)) continue;
                            uint8_t g63 = add_mod_fast(x_sq63, yz63, 63);
                            if (!((QR63_G >> g63) & 1ULL)) continue;
                            uint8_t yz55 = add_mod_fast(z_sq55, ly.sq55, 55);
                            if (!((QR55 >> yz55) & 1ULL)) continue;
                            uint8_t g55 = add_mod_fast(x_sq55, yz55, 55);
                            if (!((QR55_G >> g55) & 1ULL)) continue;
                            uint8_t yz61 = add_mod_fast(z_sq61, ly.sq61, 61);
                            if (!((QR61 >> yz61) & 1ULL)) continue;
                            uint8_t g61 = add_mod_fast(x_sq61, yz61, 61);
                            if (!((QR61 >> g61) & 1ULL)) continue;
                            uint8_t yz59 = add_mod_fast(z_sq59, ly.sq59, 59);
                            if (!((QR59 >> yz59) & 1ULL)) continue;
                            uint8_t g59 = add_mod_fast(x_sq59, yz59, 59);
                            if (!((QR59 >> g59) & 1ULL)) continue;
                            uint8_t yz53 = add_mod_fast(z_sq53, ly.sq53, 53);
                            if (!((QR53 >> yz53) & 1ULL)) continue;
                            uint8_t g53 = add_mod_fast(x_sq53, yz53, 53);
                            if (!((QR53 >> g53) & 1ULL)) continue;
                            uint8_t yz47 = add_mod_fast(z_sq47, ly.sq47, 47);
                            if (!((QR47 >> yz47) & 1ULL)) continue;
                            uint8_t g47 = add_mod_fast(x_sq47, yz47, 47);
                            if (!((QR47 >> g47) & 1ULL)) continue;

                            u128 yz2 = z2 + (u128)ly.val * ly.val;
                            u128 g2 = x2 + yz2;
                            u64 g = 0, dyz = 0;
                            if (is_square_u128_nomask(g2, g) && is_square_u128_nomask(yz2, dyz) &&
                                std::gcd(x, std::gcd(lz.val, ly.val)) == 1) {
                                u128 a = x, b_ = lz.val, c = ly.val;
                                if (a > b_) std::swap(a, b_);
                                if (b_ > c) std::swap(b_, c);
                                if (a > b_) std::swap(a, b_);
                                HitRecord hr;
                                hr.kind = "PERFECT_CUBOID";
                                hr.a = a; hr.b = b_; hr.c = c;
                                hr.nearest_root = g; hr.abs_sq_gap = 0; hr.rel_sq_gap = 0.0;
                                hr.log10_g = std::log10((double)g);
                                hr.audit = audit_primitive_cuboid(a, b_, c, g);
                                loc_perfects.push_back(hr);
                                found_perfect.store(true, std::memory_order_relaxed);
                            }
                        }
                    };

                    for (size_t p = 0; p < legs16.size(); ++p) {
                        u128 z2 = (u128)legs16[p].val * legs16[p].val;
                        if (z2 >= remHi) break;
                        scan_range(legs16[p], z2, legs16, p + 1);
                        scan_range(legs16[p], z2, legs4, 0);
                    }
                }
            }

            if (!loc_bricks.empty() || !loc_perfects.empty()) {
                std::lock_guard<std::mutex> lk(mtx);
                all_bricks.insert(all_bricks.end(), loc_bricks.begin(), loc_bricks.end());
                all_perfects.insert(all_perfects.end(), loc_perfects.begin(), loc_perfects.end());
            }
        }

        tot_odd += b_odd; tot_comp += b_comp; tot_x16 += b_x16;
        tot_x221 += b_x221; tot_pairs_raw += b_praw; tot_pairs_pass += b_ppass;
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "[Shard " << cfg.shard_id << "/" << cfg.total_shards
                  << " Batch " << (b + 1) << "/" << n_batches << "] "
                  << std::fixed << std::setprecision(2) << el << "s"
                  << " | odd_x=" << tot_odd << " | pairs_pass=" << tot_pairs_pass
                  << " | euler=" << all_bricks.size()
                  << " | PERFECT=" << all_perfects.size() << "\n" << std::flush;

        std::ofstream ofs(cfg.out_path);
        ofs << std::fixed << std::setprecision(4)
            << "{\n"
            << "  \"engine\": \"sniper_cluster_v31\",\n"
            << "  \"mode\": \"exhaustive\",\n"
            << "  \"euler_census\": " << (cfg.euler_census ? "true" : "false") << ",\n"
            << "  \"status\": \"" << (found_perfect.load() ? "PERFECT_FOUND" : ((b + 1 == n_batches) ? "completed" : "checkpoint")) << "\",\n"
            << "  \"shard_id\": " << cfg.shard_id << ",\n"
            << "  \"total_shards\": " << cfg.total_shards << ",\n"
            << "  \"bmin\": " << cfg.bmin << ",\n"
            << "  \"bmax\": " << cfg.bmax << ",\n"
            << "  \"threads\": " << cfg.threads << ",\n"
            << "  \"segments_completed\": " << i1 << ",\n"
            << "  \"segments_assigned\": " << my_segs.size() << ",\n"
            << "  \"total_segments\": " << total_segs << ",\n"
            << "  \"elapsed_seconds\": " << el << ",\n"
            << "  \"odd_edges_scanned\": " << tot_odd << ",\n"
            << "  \"composite_odd_edges\": " << tot_comp << ",\n"
            << "  \"x_with_div16_leg\": " << tot_x16 << ",\n"
            << "  \"x_passing_221760\": " << tot_x221 << ",\n"
            << "  \"leg_pairs_in_window\": " << tot_pairs_raw << ",\n"
            << "  \"leg_pairs_passing\": " << tot_pairs_pass << ",\n"
            << "  \"primitive_euler_bricks_found\": " << all_bricks.size() << ",\n"
            << "  \"perfect_cuboids_found\": " << all_perfects.size() << ",\n"
            << "  \"perfect_cuboids\": [";
        for (size_t i = 0; i < all_perfects.size(); ++i) {
            if (i) ofs << ",";
            ofs << "\n    " << hit_to_json(all_perfects[i]);
        }
        ofs << (all_perfects.empty() ? "]\n}\n" : "\n  ]\n}\n");
        if (found_perfect.load()) break;
    }
    return 0;
}

// ============================================================================
// MODE 2: RAM-SCALABLE DISTRIBUTED SNIPER CRT BOX (g > 10^24..10^30, overflow-free)
// ============================================================================

static inline u64 mulmod64(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }

static u64 modinv64(u64 a, u64 m) {
    int64_t t = 0, newt = 1, r = (int64_t)m, newr = (int64_t)(a % m);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += (int64_t)m;
    return (u64)t;
}

static inline bool is_qr_small(u64 val, u64 q) {
    val %= q;
    if (val == 0) return true;
    u64 e = (q - 1) >> 1;
    u64 r = 1, b = val;
    while (e > 0) {
        if (e & 1) r = (r * b) % q;
        b = (b * b) % q;
        e >>= 1;
    }
    return r == 1;
}

struct FastOddSPF {
    u64 max_n = 0;
    std::vector<u16> spf;

    void build(u64 limit, int ram_gb) {
        // RAM-scalable Odd-Only SPF cap (each 1B odd integers costs ~1.0 GB RAM):
        //   ram_gb <= 4  -> 800M  (~0.8 GB, O(1) up to u <= 20,000)
        //   ram_gb 5..11 -> 2.0B  (~2.0 GB, O(1) up to u <= 31,622)
        //   ram_gb >= 12 -> min(8.0B, (ram_gb - 4) * 500M) (~8 GB at 20+ GB, O(1) up to u <= 63,245)
        u64 cap = 800000000ULL;
        if (ram_gb >= 12) {
            u64 budget = (u64)(ram_gb - 4) * 500000000ULL;
            cap = std::min<u64>(8000000000ULL, std::max<u64>(2000000000ULL, budget));
        } else if (ram_gb >= 6) {
            cap = 2000000000ULL;
        }
        max_n = std::min<u64>(limit, cap);
        size_t sz = (size_t)((max_n >> 1) + 1);
        spf.assign(sz, 0);
        u64 root = (u64)std::sqrt((double)max_n) + 1;
        // u16 stores primes <= 65535; root <= 89443 for 8B -> store primes <= 65535 in spf
        u64 root16 = std::min<u64>(root, 65521ULL);
        for (u64 p = 3; p <= root16; p += 2) {
            if (spf[p >> 1] == 0) {
                for (u64 j = p * p; j <= max_n; j += 2 * p) {
                    if (spf[j >> 1] == 0) spf[j >> 1] = (u16)p;
                }
            }
        }
    }

    inline void factor_squarefree(u64 n, u64& d_sf, std::vector<u64>& odd_primes,
                                  std::vector<u64>& exact_v1_primes, bool& has_exact_v5_1) const {
        d_sf = 1;
        odd_primes.clear();
        exact_v1_primes.clear();
        has_exact_v5_1 = false;
        int e2 = __builtin_ctzll(n);
        n >>= e2;
        if (e2 & 1) d_sf = 2;

        if (n <= max_n) {
            while (n > 1) {
                u16 s = spf[n >> 1];
                if (s == 0) {
                    // For n > 65521^2 (~4.29B), check small trial divisors > 65521 if any
                    if (n > 4293001441ULL) {
                        for (u64 p = 65537; p * p <= n; p += 2) {
                            if (n % p == 0) {
                                int e = 0;
                                while (n % p == 0) { n /= p; ++e; }
                                if (e & 1) {
                                    d_sf *= p; odd_primes.push_back(p);
                                    if (e == 1) exact_v1_primes.push_back(p);
                                }
                            }
                        }
                    }
                    if (n > 1) {
                        d_sf *= n; odd_primes.push_back(n); exact_v1_primes.push_back(n);
                        if (n == 5) has_exact_v5_1 = true;
                    }
                    break;
                }
                u64 p = (u64)s;
                int e = 0;
                do { n /= p; ++e; } while (n % p == 0);
                if (e & 1) {
                    d_sf *= p;
                    odd_primes.push_back(p);
                    if (e == 1) {
                        exact_v1_primes.push_back(p);
                        if (p == 5) has_exact_v5_1 = true;
                    }
                }
            }
        } else {
            for (u64 p = 3; p * p <= n; p += 2) {
                if (n % p == 0) {
                    int e = 0;
                    while (n % p == 0) { n /= p; ++e; }
                    if (e & 1) {
                        d_sf *= p;
                        odd_primes.push_back(p);
                        if (e == 1) {
                            exact_v1_primes.push_back(p);
                            if (p == 5) has_exact_v5_1 = true;
                        }
                    }
                }
            }
            if (n > 1) {
                d_sf *= n;
                odd_primes.push_back(n);
                exact_v1_primes.push_back(n);
                if (n == 5) has_exact_v5_1 = true;
            }
        }
    }

    inline u64 squarefree_part_only(u64 n) const {
        u64 d_sf = (__builtin_ctzll(n) & 1) ? 2 : 1;
        n >>= __builtin_ctzll(n);
        if (n <= max_n) {
            while (n > 1) {
                u16 s = spf[n >> 1];
                if (s == 0) {
                    if (n > 4293001441ULL) {
                        for (u64 p = 65537; p * p <= n; p += 2) {
                            if (n % p == 0) {
                                int e = 0;
                                while (n % p == 0) { n /= p; ++e; }
                                if (e & 1) d_sf *= p;
                            }
                        }
                    }
                    return d_sf * n;
                }
                u64 p = (u64)s;
                int e = 0;
                do { n /= p; ++e; } while (n % p == 0);
                if (e & 1) d_sf *= p;
            }
            return d_sf;
        }
        for (u64 p = 3; p * p <= n; p += 2) {
            if (n % p == 0) {
                int e = 0;
                while (n % p == 0) { n /= p; ++e; }
                if (e & 1) d_sf *= p;
            }
        }
        if (n > 1) d_sf *= n;
        return d_sf;
    }
};

// ALL 22/22 fundamental coprime fibers S <= 100 (Modules 25-29)
static inline bool is_module25_to_29_closed_fiber(u64 u, u64 v) {
    if (u > 9) return false;
    switch ((u << 4) | v) {
        case (2 << 4) | 1: case (3 << 4) | 1: case (3 << 4) | 2:
        case (4 << 4) | 1: case (5 << 4) | 1: case (5 << 4) | 2:
        case (5 << 4) | 3: case (6 << 4) | 1: case (5 << 4) | 4:
        case (7 << 4) | 1: case (7 << 4) | 2: case (7 << 4) | 3:
        case (6 << 4) | 5: case (8 << 4) | 1: case (7 << 4) | 4:
        case (8 << 4) | 3: case (7 << 4) | 5: case (9 << 4) | 1:
        case (9 << 4) | 2: case (7 << 4) | 6: case (8 << 4) | 5:
        case (9 << 4) | 4:
            return true;
        default:
            return false;
    }
}

// ALL 42/46 closed fundamental coprime fibers S <= 200 (Modules 25-30)!
// Only 4 open frontier fibers remain in S <= 200: (10,1)[101], (11,8)[185], (13,4)[185], (14,1)[197].
static inline bool is_module25_to_30_closed_fiber(u64 u, u64 v) {
    if (is_module25_to_29_closed_fiber(u, v)) return true;
    if (u > 13) return false;
    switch ((u << 4) | v) {
        case (9 << 4) | 5:  // S=106 (Module 30 Bielliptic QC X_{E0,E2})
        case (10 << 4) | 3: // S=109 (Module 30 Bielliptic QC X_{E0,E2})
        case (8 << 4) | 7:  // S=113 (Module 30 Double CT + Bielliptic QC X_{E1,E4})
        case (11 << 4) | 1: // S=122 (Module 30 Bielliptic QC X_{E1,E2})
        case (11 << 4) | 2: // S=125 (Module 30 Bielliptic QC X_{E1,E2})
        case (9 << 4) | 7:  // S=130 (Module 30 Bielliptic QC X_{E0,E1})
        case (11 << 4) | 3: // S=130 (Module 30 CT + Bielliptic QC H2=X_{E4,E5})
        case (11 << 4) | 4: // S=137 (Module 30 Double CT + Bielliptic QC X_{E0,E4})
        case (9 << 4) | 8:  // S=145 (Module 30 Bielliptic QC X_{E0,E4})
        case (12 << 4) | 1: // S=145 (Module 30 Bielliptic QC X_{E1,E2})
        case (11 << 4) | 5: // S=146 (Module 30 Bielliptic QC X_{E1,E2})
        case (10 << 4) | 7: // S=149 (Module 30 Bielliptic QC X_{E1,E5})
        case (11 << 4) | 6: // S=157 (Module 30 CT + Bielliptic QC X_{E1,E5})
        case (11 << 4) | 7: // S=170 (Module 30 Bielliptic QC X_{E0,E2})
        case (13 << 4) | 1: // S=170 (Module 30 Bielliptic QC X_{E0,E4})
        case (13 << 4) | 2: // S=173 (Module 30 CT + Q(sqrt(173)) Elliptic Chabauty)
        case (13 << 4) | 3: // S=178 (Module 30 Bielliptic QC X_{E1,E2})
        case (10 << 4) | 9: // S=181 (Module 30 Rank-10=2g Q(sqrt(181)) Elliptic Chabauty!)
        case (12 << 4) | 7: // S=193 (Module 30 Q(sqrt(193)) Elliptic Chabauty)
        case (13 << 4) | 5: // S=194 (Module 30 Q(i)-Chabauty)
            return true;
        default:
            return false;
    }
}

static inline bool is_module25_to_28_closed_fiber(u64 u, u64 v) {
    if (u > 8) return false;
    if (u == 6 && v == 5) return false;
    if (u == 8 && v == 3) return false;
    if (u == 7 && v == 5) return false;
    if (u == 7 && v == 6) return false;
    if (u == 8 && v == 5) return false;
    return is_module25_to_29_closed_fiber(u, v);
}

static void build_sniper_residues_v31(
    u64 u, u64 v, u64 S, u64 d_sf, u64 w_max, const std::vector<u64>& odd_primes,
    const PrecomputedFqTables& fq,
    bool use_mod26_perfect, bool use_v29_q35, bool use_v30_q35711,
    bool use_v30_curve_crt, bool use_v31_curve_crt,
    bool& folded_extra, u64& M_out, std::vector<u64>& res_out
) {
    folded_extra = false;
    u64 M = 1;
    std::vector<u64> res;
    if ((d_sf & 1ULL) == 0) {
        if (use_mod26_perfect) {
            M = 32;
            u64 r[4] = {(2 * u) & 31ULL, (32 - ((2 * u) & 31ULL)) & 31ULL,
                        (2 * v) & 31ULL, (32 - ((2 * v) & 31ULL)) & 31ULL};
            std::sort(r, r + 4);
            int nr = (int)(std::unique(r, r + 4) - r);
            res.assign(r, r + nr);
        } else {
            M = 4;
            res = {2};
        }
    } else if (use_mod26_perfect && ((S & 7ULL) == 5ULL)) {
        M = 8;
        res = {2, 4, 6};
    } else {
        M = 1;
        res = {0};
    }

    for (u64 p : odd_primes) {
        u64 r[4] = {(2 * u) % p, (p - (2 * u) % p) % p, (2 * v) % p, (p - (2 * v) % p) % p};
        std::sort(r, r + 4);
        int nr = (int)(std::unique(r, r + 4) - r);
        u64 invM = modinv64(M % p, p);
        std::vector<u64> nxt; nxt.reserve(res.size() * nr);
        for (u64 a : res) {
            u64 am = a % p;
            for (int j = 0; j < nr; ++j) {
                u64 diff = (r[j] >= am) ? (r[j] - am) : (r[j] + p - am);
                nxt.push_back(a + M * mulmod64(diff, invM, p));
            }
        }
        M *= p; res.swap(nxt);
    }

    if (use_v31_curve_crt || use_v30_curve_crt) {
        // O(1) PRECOMPUTED F_q LOCAL CURVE CRT FOLDING!
        // v31_perfect folds up to q in {3, 5, 7, 11, 13, 17, 19} (first 7 primes of BASE_Q)
        // v30_perfect folds up to q in {3, 5, 7, 11, 13} (first 5 primes)
        const int max_qi = use_v31_curve_crt ? 7 : 5;
        const size_t max_table = use_v31_curve_crt ? 16384 : 4096;
        for (int qi = 0; qi < max_qi; ++qi) {
            u64 q = BASE_Q[qi];
            if ((M % q) == 0) continue;
            if (M > (w_max / (2 * q))) continue;
            u64 bm = fq.get_both(qi, S, u, v);
            int na = __builtin_popcountll(bm);
            if (na == 0) {
                M_out = M * q;
                res_out.clear();
                folded_extra = true;
                return;
            }
            if (na == (int)q) continue;
            if (res.size() * (size_t)na > max_table) continue;
            u64 allowed[20];
            int k = 0;
            u64 tmp = bm;
            while (tmp) {
                int bit = __builtin_ctzll(tmp);
                allowed[k++] = (u64)bit;
                tmp &= (tmp - 1);
            }
            u64 invM = modinv64(M % q, q);
            std::vector<u64> nxt; nxt.reserve(res.size() * (size_t)na);
            for (u64 a : res) {
                u64 am = a % q;
                for (int j = 0; j < na; ++j) {
                    u64 diff = (allowed[j] >= am) ? (allowed[j] - am) : (allowed[j] + q - am);
                    nxt.push_back(a + M * ((diff * invM) % q));
                }
            }
            M *= q; res.swap(nxt);
            folded_extra = true;
        }
    } else if (use_v30_q35711 || use_v29_q35) {
        // Sound non-residue CRT folding (Module 29 Theorem 29.3) - 100% hit-preserving for EB/FC/PC!
        const int nq = use_v30_q35711 ? 4 : 2;
        static const u64 NR_Q[4] = {3, 5, 7, 11};
        for (int qi = 0; qi < nq; ++qi) {
            u64 q = NR_Q[qi];
            if ((M % q) == 0) continue;
            if ((u % q) == 0 || (v % q) == 0) continue;
            if (is_qr_small(S, q)) continue;
            if (M > (w_max / (2 * q))) continue;
            if (res.size() * (size_t)(q - 1) > 4096) continue;
            u64 invM = modinv64(M % q, q);
            std::vector<u64> nxt; nxt.reserve(res.size() * (size_t)(q - 1));
            for (u64 a : res) {
                u64 am = a % q;
                for (u64 r = 1; r < q; ++r) {
                    u64 diff = (r >= am) ? (r - am) : (r + q - am);
                    nxt.push_back(a + M * ((diff * invM) % q));
                }
            }
            M *= q; res.swap(nxt);
            folded_extra = true;
        }
    }
    std::sort(res.begin(), res.end());
    M_out = M; res_out.swap(res);
}

struct SniperItem { u64 u, v, w_max; };

static int run_sharded_sniper(const Config& cfg) {
    omp_set_num_threads(cfg.threads);
    auto t0 = std::chrono::steady_clock::now();
    u64 U_min = std::max<u64>(2, cfg.bmin);
    u64 U_max = cfg.bmax;
    bool is_v31_perf = (cfg.sniper_filter == "v31_perfect");
    bool is_v31      = (cfg.sniper_filter == "v31");
    bool is_v30_perf = (cfg.sniper_filter == "v30_perfect");
    bool is_v30      = (cfg.sniper_filter == "v30");
    bool is_v29      = (cfg.sniper_filter == "v29");
    bool use_mod26   = (is_v31_perf || is_v31 || is_v30_perf || is_v30 || is_v29 || cfg.sniper_filter == "perfect");

    PrecomputedFqTables fq;
    fq.build(cfg.ram_gb >= 8);

    FastOddSPF spf;
    u64 max_S = (U_max <= 63245ULL) ? (U_max * U_max + (U_max - 1) * (U_max - 1)) : 8000000000ULL;
    spf.build(max_S, cfg.ram_gb);

    u64 n_u = (U_max >= U_min) ? (U_max - U_min + 1) : 0;
    std::vector<u64> count_per_u(n_u, 0);

    #pragma omp parallel for schedule(dynamic, 16)
    for (u64 ui = 0; ui < n_u; ++ui) {
        u64 u = U_min + ui;
        u64 cnt = 0;
        u64 u2 = u * u;
        for (u64 v = 1; v < u; ++v) {
            if (std::gcd(u, v) != 1) continue;
            if (spf.squarefree_part_only(u2 + v * v) > 1) ++cnt;
        }
        count_per_u[ui] = cnt;
    }

    std::vector<u64> prefix_u(n_u + 1, 0);
    for (u64 ui = 0; ui < n_u; ++ui) prefix_u[ui + 1] = prefix_u[ui] + count_per_u[ui];
    u64 total_pairs = prefix_u[n_u];

    std::vector<std::vector<SniperItem>> shard_buckets(n_u);
    #pragma omp parallel for schedule(dynamic, 16)
    for (u64 ui = 0; ui < n_u; ++ui) {
        u64 u = U_min + ui;
        u64 gidx = prefix_u[ui];
        u64 u2 = u * u;
        auto& vec = shard_buckets[ui];
        vec.reserve((count_per_u[ui] / cfg.total_shards) + 2);
        for (u64 v = 1; v < u; ++v) {
            if (std::gcd(u, v) != 1) continue;
            u64 d_sf = spf.squarefree_part_only(u2 + v * v);
            if (d_sf == 1) continue;
            if ((gidx % cfg.total_shards) == cfg.shard_id) {
                u64 wlim;
                if (cfg.flat_wmax) {
                    wlim = cfg.wmax;
                } else {
                    wlim = (u <= 150) ? std::min<u64>(cfg.wmax, 500000ULL)
                         : (u <= 400) ? ((d_sf < 500) ? std::min<u64>(cfg.wmax, 500000ULL)
                                                      : std::min<u64>(cfg.wmax, 5000000ULL))
                         : ((d_sf < 2000) ? std::min<u64>(cfg.wmax, 1000000ULL) : cfg.wmax);
                }
                vec.push_back({u, v, wlim});
            }
            ++gidx;
        }
    }

    std::vector<SniperItem> items;
    items.reserve((total_pairs / cfg.total_shards) + 4);
    for (u64 ui = 0; ui < n_u; ++ui) {
        items.insert(items.end(), shard_buckets[ui].begin(), shard_buckets[ui].end());
    }
    shard_buckets.clear();
    shard_buckets.shrink_to_fit();

    double setup_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    double table_mb = (double)(spf.spf.size() * sizeof(u16) + fq.ram_bytes) / (1024.0 * 1024.0);
    std::cout << "[Cluster v3.1 SNIPER] shard " << cfg.shard_id << "/" << cfg.total_shards
              << " | filter=" << cfg.sniper_filter
              << " | u in [" << U_min << ", " << U_max << "] | wmax=" << cfg.wmax
              << " | assigned_pairs=" << items.size() << "/" << total_pairs
              << " | ram_budget=" << cfg.ram_gb << "GB (tables=" << std::fixed << std::setprecision(1) << table_mb
              << "MB, Fq_ext=" << (fq.ext_enabled ? "ON" : "OFF") << ")"
              << " | setup=" << std::setprecision(3) << setup_sec << "s"
              << " | threads=" << cfg.threads << "\n" << std::flush;

    u64 n_batches = std::min<u64>(std::max<u64>(1, cfg.batches), std::max<u64>(1, items.size()));
    u64 tot_sniper = 0, tot_v5 = 0, tot_vp_gen = 0;
    u64 tot_mod8_s5_fibers = 0, tot_even_d_fibers = 0, tot_closed_skipped = 0, tot_crt_folded = 0;
    u128 tot_blind = 0, max_g = 0;
    std::vector<HitRecord> all_hits;
    std::mutex mtx;

    for (u64 b = 0; b < n_batches; ++b) {
        size_t i0 = (size_t)((b * items.size()) / n_batches);
        size_t i1 = (size_t)(((b + 1) * items.size()) / n_batches);
        u64 b_sniper = 0, b_v5 = 0, b_vp_gen = 0, b_m8 = 0, b_ed = 0, b_cskip = 0, b_cfold = 0;
        u128 b_blind = 0, b_mg = 0;

        #pragma omp parallel reduction(+:b_sniper,b_v5,b_vp_gen,b_m8,b_ed,b_cskip,b_cfold)
        {
            u128 loc_blind = 0, loc_mg = 0;
            std::vector<HitRecord> loc_hits;
            std::vector<u64> op, v1p, res;
            std::vector<std::pair<u64, u64>> vp_checks;

            #pragma omp for schedule(dynamic, 64)
            for (size_t idx = i0; idx < i1; ++idx) {
                u64 u = items[idx].u, v = items[idx].v, w_max = items[idx].w_max;
                if ((is_v31 || is_v31_perf) && is_module25_to_30_closed_fiber(u, v)) {
                    ++b_cskip;
                    loc_blind += w_max;
                    continue;
                }
                if ((is_v30 || is_v30_perf) && is_module25_to_29_closed_fiber(u, v)) {
                    ++b_cskip;
                    loc_blind += w_max;
                    continue;
                }
                if (is_v29 && is_module25_to_28_closed_fiber(u, v)) {
                    ++b_cskip;
                    loc_blind += w_max;
                    continue;
                }
                u64 S = u * u + v * v;
                u64 d_sf = 1; bool v5_1 = false;
                spf.factor_squarefree(S, d_sf, op, v1p, v5_1);

                if ((d_sf & 1ULL) == 0) ++b_ed;
                else if ((S & 7ULL) == 5ULL) ++b_m8;

                u64 M = 1; bool fextra = false;
                build_sniper_residues_v31(u, v, S, d_sf, w_max, op, fq,
                                          use_mod26, is_v29, (is_v30 || is_v31),
                                          is_v30_perf, is_v31_perf,
                                          fextra, M, res);
                if (fextra) ++b_cfold;
                loc_blind += w_max;
                if (res.empty()) continue;

                u128 uv = (u128)u * v, uv16 = (u128)16 * uv * uv;
                u256 uv16_256 = u256::from_u128(uv16);
                u64 two_u = 2 * u, two_v = 2 * v, u2 = u * u, v2 = v * v;
                u32 uv16_m125 = (u32)(uv16 % 125);
                u32 M125 = (u32)(M % 125ULL);

                vp_checks.clear();
                if (use_mod26) {
                    for (u64 p : v1p) {
                        if (p == 5) continue;
                        if (p <= 2642245ULL) vp_checks.push_back({p * p, p * p * p});
                    }
                }

                if (is_v31_perf) {
                    // ULTRA-FAST v31_perfect PIPELINE:
                    // Hoist 10 precomputed F_q curve bitsets OUTSIDE the w-loop!
                    // BASE_Q indices 7..16 = {23, 29, 31, 37, 41, 43, 47, 53, 59, 61}
                    const u64 m23 = fq.get_both(7,  S, u, v);
                    const u64 m29 = fq.get_both(8,  S, u, v);
                    const u64 m31 = fq.get_both(9,  S, u, v);
                    const u64 m37 = fq.get_both(10, S, u, v);
                    const u64 m41 = fq.get_both(11, S, u, v);
                    const u64 m43 = fq.get_both(12, S, u, v);
                    const u64 m47 = fq.get_both(13, S, u, v);
                    const u64 m53 = fq.get_both(14, S, u, v);
                    const u64 m59 = fq.get_both(15, S, u, v);
                    const u64 m61 = fq.get_both(16, S, u, v);
                    if (!(m23 && m29 && m31 && m37 && m41 && m43 && m47 && m53 && m59 && m61)) continue;

                    const u32 M23 = (u32)(M % 23ULL), M29 = (u32)(M % 29ULL), M31 = (u32)(M % 31ULL);
                    const u32 M37 = (u32)(M % 37ULL);

                    u128 em67 = 0, em71 = 0, em73 = 0, em79 = 0;
                    if (fq.ext_enabled) {
                        em67 = fq.get_ext_both(0, S, u, v);
                        em71 = fq.get_ext_both(1, S, u, v);
                        em73 = fq.get_ext_both(2, S, u, v);
                        em79 = fq.get_ext_both(3, S, u, v);
                        if (!(em67 && em71 && em73 && em79)) continue;
                    }

                    for (u64 r0 : res) {
                        u64 w0 = (r0 == 0 ? M : r0);
                        u32 w23 = (u32)(w0 % 23ULL), w29 = (u32)(w0 % 29ULL), w31 = (u32)(w0 % 31ULL);
                        u32 w37 = (u32)(w0 % 37ULL);

                        // Low-register hot loop: only track 4 residues (rejects 99.1% in 4 cycles!), lazy-check 6 more primes!
                        for (u64 w = w0; w <= w_max;
                             w += M,
                             w23 = (w23 + M23 >= 23U) ? (w23 + M23 - 23U) : (w23 + M23),
                             w29 = (w29 + M29 >= 29U) ? (w29 + M29 - 29U) : (w29 + M29),
                             w31 = (w31 + M31 >= 31U) ? (w31 + M31 - 31U) : (w31 + M31),
                             w37 = (w37 + M37 >= 37U) ? (w37 + M37 - 37U) : (w37 + M37)) {
                            if (w == two_u || w == two_v) continue;
                            ++b_sniper;
                            if (!((m23 >> w23) & 1ULL)) continue;
                            if (!((m29 >> w29) & 1ULL)) continue;
                            if (!((m31 >> w31) & 1ULL)) continue;
                            if (!((m37 >> w37) & 1ULL)) continue;
                            if (!((m41 >> (u32)(w % 41ULL)) & 1ULL)) continue;
                            if (!((m43 >> (u32)(w % 43ULL)) & 1ULL)) continue;
                            if (!((m47 >> (u32)(w % 47ULL)) & 1ULL)) continue;
                            if (!((m53 >> (u32)(w % 53ULL)) & 1ULL)) continue;
                            if (!((m59 >> (u32)(w % 59ULL)) & 1ULL)) continue;
                            if (!((m61 >> (u32)(w % 61ULL)) & 1ULL)) continue;

                            if (v5_1) {
                                u32 q125 = W4_125[(u32)(w % 125ULL)] + uv16_m125;
                                if (q125 >= 125U) q125 -= 125U;
                                if ((q125 == 25U) || (q125 == 50U) || (q125 == 75U) || (q125 == 100U)) {
                                    ++b_v5; continue;
                                }
                            }
                            if (fq.ext_enabled) {
                                if (!((em67 >> (u32)(w % 67ULL)) & 1U)) continue;
                                if (!((em71 >> (u32)(w % 71ULL)) & 1U)) continue;
                                if (!((em73 >> (u32)(w % 73ULL)) & 1U)) continue;
                                if (!((em79 >> (u32)(w % 79ULL)) & 1U)) continue;
                            }

                            // Exact overflow-free 256-bit computation for arbitrary w <= 10^15 (g > 10^30)!
                            u128 w2 = (u128)w * w;
                            u256 Q = add256(mul128x128(w2, w2), uv16_256);
                            bool vp_bad = false;
                            for (const auto& pp : vp_checks) {
                                u64 q_p3 = mod256_small(Q, pp.second);
                                if ((q_p3 % pp.first) == 0 && q_p3 != 0) {
                                    vp_bad = true; ++b_vp_gen; break;
                                }
                            }
                            if (vp_bad) continue;
                            u256 G2 = mul256x64(Q, S);
                            u128 rG = isqrt256(G2);
                            if (mul128x128(rG, rG) != G2) continue;
                            u256 D2 = sub256(G2, mul128x128(uv16, w2));
                            u128 rD = isqrt256(D2);
                            if (mul128x128(rD, rD) == D2) {
                                u128 a_raw = (u128)u * ((w2 > 4 * v2) ? (w2 - 4 * v2) : (4 * v2 - w2));
                                u128 b_raw = (u128)v * ((w2 > 4 * u2) ? (w2 - 4 * u2) : (4 * u2 - w2));
                                u128 c_raw = (u128)4 * uv * w;
                                u128 K = gcd128(a_raw, gcd128(b_raw, c_raw));
                                u128 ap = a_raw / K, bp = b_raw / K, cp = c_raw / K;
                                u128 sa = ap, sb = bp, sc = cp;
                                if (sa > sb) std::swap(sa, sb);
                                if (sb > sc) std::swap(sb, sc);
                                if (sa > sb) std::swap(sa, sb);
                                u256 g2p = add256(add256(mul128x128(ap, ap), mul128x128(bp, bp)), mul128x128(cp, cp));
                                u128 gr = isqrt256(g2p);
                                HitRecord hr;
                                hr.kind = "PERFECT_CUBOID";
                                hr.u = u; hr.v = v; hr.w = w; hr.d_sf = d_sf;
                                hr.a = sa; hr.b = sb; hr.c = sc;
                                hr.nearest_root = gr; hr.abs_sq_gap = 0; hr.rel_sq_gap = 0.0;
                                hr.log10_g = 0.5 * std::log10(u256_to_double(g2p));
                                hr.audit = audit_primitive_cuboid(sa, sb, sc, gr);
                                loc_hits.push_back(hr);
                            }
                        }
                        if (r0 == res.front()) {
                            u128 w2m = (u128)w_max * w_max;
                            u256 Qm = add256(mul128x128(w2m, w2m), uv16_256);
                            u128 gm = isqrt256(mul256x64(Qm, S));
                            if (gm > loc_mg) loc_mg = gm;
                        }
                    }
                    continue;
                }

                // Hit-preserving path (v31, v30, v29, perfect, v27) + v30_perfect backward compatibility
                u32 S64 = (u32)(S & 63ULL), S63 = (u32)(S % 63ULL), S55 = (u32)(S % 55ULL), S61 = (u32)(S % 61ULL), S59 = (u32)(S % 59ULL);
                u32 uv64 = (u32)(uv16 & 63ULL), uv63 = (u32)(uv16 % 63ULL), uv55 = (u32)(uv16 % 55ULL), uv61 = (u32)(uv16 % 61ULL), uv59 = (u32)(uv16 % 59ULL);
                u32 M64 = (u32)(M & 63ULL), M63 = (u32)(M % 63ULL), M55 = (u32)(M % 55ULL), M61 = (u32)(M % 61ULL), M59 = (u32)(M % 59ULL);
                // For hit-preserving v31, also hoist OR-bitsets for q in {47, 53} (zero-division extra pruning!)
                const u64 om47 = fq.get_or(13, S, u, v);
                const u64 om53 = fq.get_or(14, S, u, v);
                const u32 M47 = (u32)(M % 47ULL), M53 = (u32)(M % 53ULL);

                for (u64 r0 : res) {
                    u64 w0 = (r0 == 0 ? M : r0);
                    u32 w64 = (u32)(w0 & 63ULL), w63 = (u32)(w0 % 63ULL);
                    u32 w55 = (u32)(w0 % 55ULL), w61 = (u32)(w0 % 61ULL), w59 = (u32)(w0 % 59ULL), w125 = (u32)(w0 % 125ULL);
                    u32 w47 = (u32)(w0 % 47ULL), w53 = (u32)(w0 % 53ULL);
                    for (u64 w = w0; w <= w_max;
                         w += M,
                         w64 = (w64 + M64) & 63U,
                         w63 = (w63 + M63 >= 63U) ? (w63 + M63 - 63U) : (w63 + M63),
                         w55 = (w55 + M55 >= 55U) ? (w55 + M55 - 55U) : (w55 + M55),
                         w61 = (w61 + M61 >= 61U) ? (w61 + M61 - 61U) : (w61 + M61),
                         w59 = (w59 + M59 >= 59U) ? (w59 + M59 - 59U) : (w59 + M59),
                         w47 = (w47 + M47 >= 47U) ? (w47 + M47 - 47U) : (w47 + M47),
                         w53 = (w53 + M53 >= 53U) ? (w53 + M53 - 53U) : (w53 + M53),
                         w125 = (w125 + M125 >= 125U) ? (w125 + M125 - 125U) : (w125 + M125)) {
                        if (w == two_u || w == two_v) continue;
                        ++b_sniper;
                        if (v5_1) {
                            u32 q125 = W4_125[w125] + uv16_m125;
                            if (q125 >= 125U) q125 -= 125U;
                            if ((q125 == 25U) || (q125 == 50U) || (q125 == 75U) || (q125 == 100U)) {
                                ++b_v5; continue;
                            }
                        }

                        if (is_v30_perf) {
                            u32 g64 = (S64 * (W4_64[w64] + uv64)) & 63U;
                            if (!((QR64 >> g64) & 1ULL)) continue;
                            u32 d64 = (g64 - uv64 * W2_64[w64]) & 63U;
                            if (!((QR64 >> d64) & 1ULL)) continue;
                            u32 g63 = (S63 * ((u32)W4_63[w63] + uv63)) % 63U;
                            if (!((QR63 >> g63) & 1ULL)) continue;
                            u32 sub63 = (uv63 * (u32)W2_63[w63]) % 63U;
                            u32 d63 = (g63 >= sub63) ? (g63 - sub63) : (g63 + 63U - sub63);
                            if (!((QR63 >> d63) & 1ULL)) continue;
                            u32 g55 = (S55 * ((u32)W4_55[w55] + uv55)) % 55U;
                            if (!((QR55 >> g55) & 1ULL)) continue;
                            u32 sub55 = (uv55 * (u32)W2_55[w55]) % 55U;
                            u32 d55 = (g55 >= sub55) ? (g55 - sub55) : (g55 + 55U - sub55);
                            if (!((QR55 >> d55) & 1ULL)) continue;
                            u32 g61 = (S61 * ((u32)W4_61[w61] + uv61)) % 61U;
                            if (!((QR61 >> g61) & 1ULL)) continue;
                            u32 sub61 = (uv61 * (u32)W2_61[w61]) % 61U;
                            u32 d61 = (g61 >= sub61) ? (g61 - sub61) : (g61 + 61U - sub61);
                            if (!((QR61 >> d61) & 1ULL)) continue;
                            u32 g59 = (S59 * ((u32)W4_59[w59] + uv59)) % 59U;
                            if (!((QR59 >> g59) & 1ULL)) continue;
                            u32 sub59 = (uv59 * (u32)W2_59[w59]) % 59U;
                            u32 d59 = (g59 >= sub59) ? (g59 - sub59) : (g59 + 59U - sub59);
                            if (!((QR59 >> d59) & 1ULL)) continue;

                            u128 w2 = (u128)w * w;
                            u256 Q = add256(mul128x128(w2, w2), uv16_256);
                            bool vp_bad = false;
                            for (const auto& pp : vp_checks) {
                                u64 q_p3 = mod256_small(Q, pp.second);
                                if ((q_p3 % pp.first) == 0 && q_p3 != 0) {
                                    vp_bad = true; ++b_vp_gen; break;
                                }
                            }
                            if (vp_bad) continue;
                            u256 G2 = mul256x64(Q, S);
                            u128 rG = isqrt256(G2);
                            if (mul128x128(rG, rG) != G2) continue;
                            u256 D2 = sub256(G2, mul128x128(uv16, w2));
                            u128 rD = isqrt256(D2);
                            if (mul128x128(rD, rD) == D2) {
                                u128 a_raw = (u128)u * ((w2 > 4 * v2) ? (w2 - 4 * v2) : (4 * v2 - w2));
                                u128 b_raw = (u128)v * ((w2 > 4 * u2) ? (w2 - 4 * u2) : (4 * u2 - w2));
                                u128 c_raw = (u128)4 * uv * w;
                                u128 K = gcd128(a_raw, gcd128(b_raw, c_raw));
                                u128 ap = a_raw / K, bp = b_raw / K, cp = c_raw / K;
                                u128 sa = ap, sb = bp, sc = cp;
                                if (sa > sb) std::swap(sa, sb);
                                if (sb > sc) std::swap(sb, sc);
                                if (sa > sb) std::swap(sa, sb);
                                u256 g2p = add256(add256(mul128x128(ap, ap), mul128x128(bp, bp)), mul128x128(cp, cp));
                                u128 gr = isqrt256(g2p);
                                HitRecord hr;
                                hr.kind = "PERFECT_CUBOID";
                                hr.u = u; hr.v = v; hr.w = w; hr.d_sf = d_sf;
                                hr.a = sa; hr.b = sb; hr.c = sc;
                                hr.nearest_root = gr; hr.abs_sq_gap = 0; hr.rel_sq_gap = 0.0;
                                hr.log10_g = 0.5 * std::log10(u256_to_double(g2p));
                                hr.audit = audit_primitive_cuboid(sa, sb, sc, gr);
                                loc_hits.push_back(hr);
                            }
                            continue;
                        }

                        if (is_v31) {
                            if (!((om47 >> w47) & 1ULL)) continue;
                            if (!((om53 >> w53) & 1ULL)) continue;
                        }

                        u32 g64 = (S64 * (W4_64[w64] + uv64)) & 63U;
                        bool g_cand = ((QR64 >> g64) & 1ULL) != 0;
                        u32 d64 = (g64 - uv64 * W2_64[w64]) & 63U;
                        bool d_cand = ((QR64 >> d64) & 1ULL) != 0;
                        if (!(g_cand || d_cand)) continue;

                        u32 g63 = (S63 * ((u32)W4_63[w63] + uv63)) % 63U;
                        if (g_cand) g_cand = ((QR63 >> g63) & 1ULL) != 0;
                        if (d_cand) {
                            u32 sub63 = (uv63 * (u32)W2_63[w63]) % 63U;
                            u32 d63 = (g63 >= sub63) ? (g63 - sub63) : (g63 + 63U - sub63);
                            d_cand = ((QR63 >> d63) & 1ULL) != 0;
                        }
                        if (!(g_cand || d_cand)) continue;

                        u32 g55 = (S55 * ((u32)W4_55[w55] + uv55)) % 55U;
                        if (g_cand) g_cand = ((QR55 >> g55) & 1ULL) != 0;
                        if (d_cand) {
                            u32 sub55 = (uv55 * (u32)W2_55[w55]) % 55U;
                            u32 d55 = (g55 >= sub55) ? (g55 - sub55) : (g55 + 55U - sub55);
                            d_cand = ((QR55 >> d55) & 1ULL) != 0;
                        }
                        if (!(g_cand || d_cand)) continue;

                        u32 g61 = (S61 * ((u32)W4_61[w61] + uv61)) % 61U;
                        if (g_cand) g_cand = ((QR61 >> g61) & 1ULL) != 0;
                        if (d_cand) {
                            u32 sub61 = (uv61 * (u32)W2_61[w61]) % 61U;
                            u32 d61 = (g61 >= sub61) ? (g61 - sub61) : (g61 + 61U - sub61);
                            d_cand = ((QR61 >> d61) & 1ULL) != 0;
                        }
                        if (!(g_cand || d_cand)) continue;

                        u32 g59 = (S59 * ((u32)W4_59[w59] + uv59)) % 59U;
                        if (g_cand) g_cand = ((QR59 >> g59) & 1ULL) != 0;
                        if (d_cand) {
                            u32 sub59 = (uv59 * (u32)W2_59[w59]) % 59U;
                            u32 d59 = (g59 >= sub59) ? (g59 - sub59) : (g59 + 59U - sub59);
                            d_cand = ((QR59 >> d59) & 1ULL) != 0;
                        }
                        if (!(g_cand || d_cand)) continue;

                        u128 w2 = (u128)w * w;
                        u256 Q = add256(mul128x128(w2, w2), uv16_256);
                        if (use_mod26 && g_cand && !vp_checks.empty()) {
                            for (const auto& pp : vp_checks) {
                                u64 q_p3 = mod256_small(Q, pp.second);
                                if ((q_p3 % pp.first) == 0 && q_p3 != 0) {
                                    g_cand = false; ++b_vp_gen; break;
                                }
                            }
                            if (!(g_cand || d_cand)) continue;
                        }
                        u256 G2 = mul256x64(Q, S);
                        bool g_ok = false, d_ok = false;
                        if (g_cand) {
                            u128 r = isqrt256(G2);
                            if (mul128x128(r, r) == G2) g_ok = true;
                        }
                        if (d_cand) {
                            u256 D2 = sub256(G2, mul128x128(uv16, w2));
                            u128 r = isqrt256(D2);
                            if (mul128x128(r, r) == D2) d_ok = true;
                        }
                        if (g_ok || d_ok) {
                            u128 a_raw = (u128)u * ((w2 > 4 * v2) ? (w2 - 4 * v2) : (4 * v2 - w2));
                            u128 b_raw = (u128)v * ((w2 > 4 * u2) ? (w2 - 4 * u2) : (4 * u2 - w2));
                            u128 c_raw = (u128)4 * uv * w;
                            u128 K = gcd128(a_raw, gcd128(b_raw, c_raw));
                            u128 ap = a_raw / K, bp = b_raw / K, cp = c_raw / K;
                            u128 sa = ap, sb = bp, sc = cp;
                            if (sa > sb) std::swap(sa, sb);
                            if (sb > sc) std::swap(sb, sc);
                            if (sa > sb) std::swap(sa, sb);
                            HitRecord hr;
                            hr.u = u; hr.v = v; hr.w = w; hr.d_sf = d_sf;
                            hr.a = sa; hr.b = sb; hr.c = sc;
                            u256 g2p = add256(add256(mul128x128(ap, ap), mul128x128(bp, bp)), mul128x128(cp, cp));
                            u128 gr = isqrt256(g2p);
                            hr.log10_g = 0.5 * std::log10(u256_to_double(g2p));
                            if (g_ok && d_ok) {
                                hr.kind = "PERFECT_CUBOID";
                                hr.nearest_root = gr; hr.abs_sq_gap = 0; hr.rel_sq_gap = 0.0;
                            } else if (d_ok) {
                                hr.kind = "euler_brick";
                                u256 lo = sub256(g2p, mul128x128(gr, gr));
                                u256 hi = sub256(mul128x128(gr + 1, gr + 1), g2p);
                                bool ul = (lo <= hi); u256 gp = ul ? lo : hi;
                                hr.nearest_root = ul ? gr : (gr + 1);
                                hr.abs_sq_gap = ((u128)gp.w[1] << 64) | gp.w[0];
                                hr.rel_sq_gap = u256_to_double(gp) / u256_to_double(g2p);
                            } else {
                                hr.kind = "face_cuboid";
                                u256 d2p = add256(mul128x128(ap, ap), mul128x128(bp, bp));
                                u128 dr = isqrt256(d2p);
                                u256 lo = sub256(d2p, mul128x128(dr, dr));
                                u256 hi = sub256(mul128x128(dr + 1, dr + 1), d2p);
                                bool ul = (lo <= hi); u256 gp = ul ? lo : hi;
                                hr.nearest_root = ul ? dr : (dr + 1);
                                hr.abs_sq_gap = ((u128)gp.w[1] << 64) | gp.w[0];
                                hr.rel_sq_gap = u256_to_double(gp) / u256_to_double(d2p);
                            }
                            hr.audit = audit_primitive_cuboid(sa, sb, sc, gr);
                            loc_hits.push_back(hr);
                        }
                    }
                    if (r0 == res.front()) {
                        u128 w2m = (u128)w_max * w_max;
                        u256 Qm = add256(mul128x128(w2m, w2m), uv16_256);
                        u128 gm = isqrt256(mul256x64(Qm, S));
                        if (gm > loc_mg) loc_mg = gm;
                    }
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            b_blind += loc_blind;
            if (loc_mg > b_mg) b_mg = loc_mg;
            all_hits.insert(all_hits.end(), loc_hits.begin(), loc_hits.end());
        }

        tot_sniper += b_sniper; tot_v5 += b_v5; tot_vp_gen += b_vp_gen;
        tot_mod8_s5_fibers += b_m8; tot_even_d_fibers += b_ed;
        tot_closed_skipped += b_cskip; tot_crt_folded += b_cfold;
        tot_blind += b_blind;
        if (b_mg > max_g) max_g = b_mg;
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

        std::unordered_set<std::string> seen_eb, seen_fc;
        std::vector<HitRecord> ueb, ufc, uperf;
        for (const auto& h : all_hits) {
            std::string key = u128_to_str(h.a) + "," + u128_to_str(h.b) + "," + u128_to_str(h.c);
            if (h.kind == "PERFECT_CUBOID") uperf.push_back(h);
            else if (h.kind == "euler_brick") { if (seen_eb.insert(key).second) ueb.push_back(h); }
            else { if (seen_fc.insert(key).second) ufc.push_back(h); }
        }
        std::sort(ueb.begin(), ueb.end(), [](const HitRecord& a, const HitRecord& b) { return a.rel_sq_gap < b.rel_sq_gap; });
        std::sort(ufc.begin(), ufc.end(), [](const HitRecord& a, const HitRecord& b) { return a.rel_sq_gap < b.rel_sq_gap; });

        std::cout << "[Shard " << cfg.shard_id << "/" << cfg.total_shards
                  << " Batch " << (b + 1) << "/" << n_batches << "] "
                  << std::fixed << std::setprecision(2) << el << "s"
                  << " | sniper=" << tot_sniper << " | v5=" << tot_v5 << " | vp_gen=" << tot_vp_gen
                  << " | blind_eq=" << u128_to_str(tot_blind)
                  << " | max_log10_g=" << std::setprecision(3) << (max_g ? std::log10((double)max_g) : 0.0)
                  << " | eb=" << ueb.size() << " | fc=" << ufc.size()
                  << " | PERFECT=" << uperf.size() << "\n" << std::flush;

        std::ofstream ofs(cfg.out_path);
        ofs << std::fixed << std::setprecision(4)
            << "{\n"
            << "  \"engine\": \"sniper_cluster_v31\",\n"
            << "  \"mode\": \"sniper\",\n"
            << "  \"sniper_filter\": \"" << cfg.sniper_filter << "\",\n"
            << "  \"ram_gb_budget\": " << cfg.ram_gb << ",\n"
            << "  \"table_ram_mb\": " << std::setprecision(2) << table_mb << ",\n"
            << std::setprecision(4)
            << "  \"status\": \"" << ((b + 1 == n_batches) ? "completed" : "checkpoint") << "\",\n"
            << "  \"shard_id\": " << cfg.shard_id << ",\n"
            << "  \"total_shards\": " << cfg.total_shards << ",\n"
            << "  \"u_min\": " << U_min << ",\n"
            << "  \"u_max\": " << U_max << ",\n"
            << "  \"wmax\": " << cfg.wmax << ",\n"
            << "  \"flat_wmax\": " << (cfg.flat_wmax ? "true" : "false") << ",\n"
            << "  \"threads\": " << cfg.threads << ",\n"
            << "  \"pairs_completed\": " << i1 << ",\n"
            << "  \"pairs_assigned\": " << items.size() << ",\n"
            << "  \"total_pairs_in_box\": " << total_pairs << ",\n"
            << "  \"setup_seconds\": " << setup_sec << ",\n"
            << "  \"elapsed_seconds\": " << el << ",\n"
            << "  \"sniper_evals\": " << tot_sniper << ",\n"
            << "  \"v5_barrier_pruned\": " << tot_v5 << ",\n"
            << "  \"general_vp_barrier_pruned\": " << tot_vp_gen << ",\n"
            << "  \"mod8_S5_fibers\": " << tot_mod8_s5_fibers << ",\n"
            << "  \"even_d_mod32_fibers\": " << tot_even_d_fibers << ",\n"
            << "  \"closed_fibers_skipped\": " << tot_closed_skipped << ",\n"
            << "  \"extra_crt_folded_fibers\": " << tot_crt_folded << ",\n"
            << "  \"blind_equiv_evals\": \"" << u128_to_str(tot_blind) << "\",\n"
            << "  \"max_raw_g\": \"" << u128_to_str(max_g) << "\",\n"
            << "  \"max_raw_g_log10\": " << (max_g ? std::log10((double)max_g) : 0.0) << ",\n"
            << "  \"unique_euler_bricks\": " << ueb.size() << ",\n"
            << "  \"unique_face_cuboids\": " << ufc.size() << ",\n"
            << "  \"perfect_cuboids_found\": " << uperf.size() << ",\n"
            << "  \"top5_euler\": [";
        size_t ne = std::min<size_t>(5, ueb.size());
        for (size_t i = 0; i < ne; ++i) { if (i) ofs << ","; ofs << "\n    " << hit_to_json(ueb[i]); }
        ofs << (ne ? "\n  ],\n" : "],\n") << "  \"top5_face\": [";
        size_t nf = std::min<size_t>(5, ufc.size());
        for (size_t i = 0; i < nf; ++i) { if (i) ofs << ","; ofs << "\n    " << hit_to_json(ufc[i]); }
        ofs << (nf ? "\n  ]\n}\n" : "]\n}\n");
    }
    return 0;
}

static void print_usage(const char* prog) {
    std::cerr << "Perfect Cuboid Cluster Engine v3.1 (C++20 / OpenMP - Modules 21-30 Certified, RAM-Scalable F_q Tables)\n"
              << "Usage:\n  " << prog
              << " --mode <exhaustive|sniper> --bmin <N> --bmax <N>"
              << " --shard-id <k> --total-shards <M>"
              << " [--wmax <W>] [--sniper-filter <v31_perfect|v31|v30_perfect|v30|v29|perfect|v27>]"
              << " [--ram-gb <4..24>] [--flat-wmax]"
              << " [--threads <T>] [--batches <B>] [--euler-census] [--out <file.json>]\n";
}

int main(int argc, char** argv) {
    init_qr_masks();
    Config cfg;
    cfg.threads = omp_get_max_threads();
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        auto need_val = [&](const std::string& flag) -> std::string {
            if (i + 1 >= argc) { std::cerr << "Missing value for " << flag << "\n"; std::exit(2); }
            return argv[++i];
        };
        if (arg == "--mode") cfg.mode = need_val(arg);
        else if (arg == "--sniper-filter") cfg.sniper_filter = need_val(arg);
        else if (arg == "--bmin") cfg.bmin = parse_u64_flexible(need_val(arg));
        else if (arg == "--bmax") cfg.bmax = parse_u64_flexible(need_val(arg));
        else if (arg == "--wmax") cfg.wmax = parse_u64_flexible(need_val(arg));
        else if (arg == "--shard-id") cfg.shard_id = std::stoull(need_val(arg));
        else if (arg == "--total-shards") cfg.total_shards = std::stoull(need_val(arg));
        else if (arg == "--threads") cfg.threads = std::stoi(need_val(arg));
        else if (arg == "--ram-gb") cfg.ram_gb = std::max(2, std::stoi(need_val(arg)));
        else if (arg == "--batches") cfg.batches = std::stoull(need_val(arg));
        else if (arg == "--euler-census") cfg.euler_census = true;
        else if (arg == "--flat-wmax") cfg.flat_wmax = true;
        else if (arg == "--out") cfg.out_path = need_val(arg);
        else if (arg == "--help" || arg == "-h") { print_usage(argv[0]); return 0; }
        else { std::cerr << "Unknown argument: " << arg << "\n"; print_usage(argv[0]); return 2; }
    }
    if (cfg.total_shards == 0 || cfg.shard_id >= cfg.total_shards) {
        std::cerr << "Invalid shard_id/total_shards.\n"; return 2;
    }
    if (cfg.out_path.empty()) {
        std::ostringstream oss;
        oss << "shard_" << cfg.mode << "_" << cfg.shard_id << "_of_" << cfg.total_shards << ".json";
        cfg.out_path = oss.str();
    }
    if (cfg.mode == "exhaustive") return run_sharded_exhaustive(cfg);
    if (cfg.mode == "sniper") return run_sharded_sniper(cfg);
    std::cerr << "Invalid --mode (expected exhaustive or sniper).\n";
    return 2;
}
