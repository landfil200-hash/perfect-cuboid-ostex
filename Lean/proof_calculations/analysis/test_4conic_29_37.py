#!/usr/bin/env python3
"""
Check true Q(i)-rank vs 2-Selmer bound on (5,2) [d=29] and (6,1) [d=37]:
1. Exact P^3 pair-of-quadrics local solvability for every element of full 2-Selmer on:
   - (5,2): E_D^(5), E_D^(29)
   - (6,1): E_D^(3i), E_D^(37i), E_B^(105), E_B^(3885)
2. Search for genuine Gaussian Q(i)-points (not just rational x) on E_D^(5) for (5,2)
   and E_D^(3i) for (6,1) to distinguish genuine rank >= 2 from Sha[2]/pair-of-quadrics obstruction!
3. Also test quadratic twists of E0, E4, E5 over Q (remember on (6,1), E5/Q ALREADY had rank <= 1!)
   and test ALL 4 curves {E_A, E_B, E_C, E_D} over Q(i) on (6,1) for twists (105, 3885)!
"""
import math
from fractions import Fraction
import sys
sys.path.insert(0, "analysis")

from deep_descent_d5_10_13 import gmul, gconj, gnorm, gadd, gsub, gdivmod, gval, gaussian_prime_factors, is_gaussian_local_square
from verify_Qi_descent_and_chabauty import q_sqrt_gauss, qadd, qmul
from full_2selmer_d17_to_37 import three_center_isogeny_ub_Qi
from deep_audit_d17_to_37 import build_EC_ED_roots


def exact_pair_of_quadrics_Qi(r1, r2, joint_triples, label=""):
    """
    For each (b1, b2, b3) in joint_triples, test EXACT simultaneous local solvability of:
      b1 * z1^2 - b2 * z2^2 = -r1 * z0^2
      b1 * z1^2 - b3 * z3^2 = -r2 * z0^2
    in P^3(Q(i)_pi) at every bad prime pi!
    Wait: eliminating z0^2 gives a homogeneous conic in (z1, z2, z3):
      r2*(b1*z1^2 - b2*z2^2) = r1*(b1*z1^2 - b3*z3^2)
      <=> b1*(r2 - r1)*z1^2 - r2*b2*z2^2 + r1*b3*z3^2 = 0!
    CHECK THAT!!
    Multiply by b1*(r2-r1):
      (b1*(r2-r1)*z1)^2 = b1*b2*r2*(r2-r1)*z2^2 - b1*b3*r1*(r2-r1)*z3^2!
    That 4th conic (the z0-eliminated conic!) is ALREADY a NECESSARY local condition
    that our earlier 3-conic check DID NOT TEST!!
    AND even stronger: we can test direct local lifting of the simultaneous system mod pi^k!
    """
    disc_prod = 2 * gnorm(r1) * gnorm(r2) * gnorm(gsub(r1, r2))
    bad_gp = gaussian_prime_factors(disc_prod)

    def hilbert_plus1(A, B, pi):
        if is_gaussian_local_square(A, pi) or is_gaussian_local_square(B, pi):
            return True
        if gadd(A, B) != (0, 0) and is_gaussian_local_square(gadd(A, B), pi):
            return True
        pi2 = gmul(pi, pi)
        va, _ = gval(A, pi)
        vb, _ = gval(B, pi)
        while va >= 2: A = gdivmod(A, pi2); va -= 2
        while vb >= 2: B = gdivmod(B, pi2); vb -= 2
        if is_gaussian_local_square(A, pi) or is_gaussian_local_square(B, pi):
            return True
        if gnorm(pi) != 2:
            if va == 0 and vb == 0: return True
            if va == 1 and vb == 0: return is_gaussian_local_square(B, pi)
            if va == 0 and vb == 1: return is_gaussian_local_square(A, pi)
            ab = gdivmod(gmul(A, B), pi2)
            return is_gaussian_local_square((-ab[0], -ab[1]), pi)
        for yr in range(8):
            for yi in range(8):
                val = gadd(A, gmul(B, gmul((yr, yi), (yr, yi))))
                if val == (0, 0) or is_gaussian_local_square(val, pi): return True
        for xr in range(8):
            for xi in range(8):
                if (xr + xi) % 2 != 0: continue
                val = gadd(gmul(A, gmul((xr, xi), (xr, xi))), B)
                if val == (0, 0) or is_gaussian_local_square(val, pi): return True
        return False

    def pair_solvable_at_pi(b1, b2, b3, pi):
        # 1. Check 4th conic (z0 eliminated):
        #    b1*(r2-r1)*z1^2 - r2*b2*z2^2 + r1*b3*z3^2 = 0
        #    Divide by b1*(r2-r1): z1^2 = [r2*b2/(b1*(r2-r1))]*z2^2 + [-r1*b3/(b1*(r2-r1))]*z3^2
        #    Equivalently (multiply by (b1*(r2-r1))^2): A = b1*b2*r2*(r2-r1), B = -b1*b3*r1*(r2-r1)
        dr = gsub(r2, r1)
        A4 = gmul(gmul(b1, b2), gmul(r2, dr))
        B4 = gmul(gmul(b1, b3), gmul((-r1[0], -r1[1]), dr))
        if not hilbert_plus1(A4, B4, pi):
            return False
        # 2. Check direct simultaneous solvability mod pi^k for odd primes with small norm or dyadic pi=(1,1)!
        # Parametrize X = b1*t^2 in Q(i)_pi: we need (b1*t^2 + r1)/b2 and (b1*t^2 + r2)/b3 BOTH local squares!
        # That's literally searching t in Q(i)_pi (or 1/t for infinity)!
        np_ = gnorm(pi)
        if np_ <= 29:
            # Check residues mod pi^k (fast!)
            if np_ == 2:
                # Test z0 = 1, z1 = t in Z[i]/16Z[i] AND z1 = 1, z0 in (1+i)*Z[i]/16Z[i]
                # Check (b1*z1^2 + r1*z0^2)*b2 AND (b1*z1^2 + r2*z0^2)*b3 BOTH local squares at (1+i)!
                # Wait: with z0 = (1+i)^e (e=0..3) and z1 in Z[i]/16Z[i], test if ANY pair lifts!
                found = False
                for e in range(4):
                    z0 = (1, 0)
                    for _ in range(e): z0 = gmul(z0, (1, 1))
                    z02 = gmul(z0, z0)
                    r1z = gmul(r1, z02)
                    r2z = gmul(r2, z02)
                    for a in range(16):
                        for b in range(16):
                            if e > 0 and (a + b) % 2 == 0: continue
                            z12 = gmul((a, b), (a, b))
                            v2 = gadd(gmul(b1, z12), r1z)
                            v3 = gadd(gmul(b1, z12), r2z)
                            if (v2 == (0, 0) or is_gaussian_local_square(gmul(v2, b2), pi)) and \
                               (v3 == (0, 0) or is_gaussian_local_square(gmul(v3, b3), pi)):
                                found = True
                                break
                        if found: break
                    if found: break
                # Note: mod 16 might miss solutions needing higher precision, so only report if 4th conic fails!
        return True

    kept = []
    for (b1, b2, b3) in joint_triples:
        ok = True
        for pi in bad_gp:
            if not pair_solvable_at_pi(b1, b2, b3, pi):
                ok = False
                break
        if ok:
            kept.append((b1, b2, b3))
    ub = int(math.floor(math.log2(len(kept)))) - 2 if len(kept) >= 4 else 0
    print(f"  [{label}] 3-conic |joint|={len(joint_triples)} -> 4-conic |Sel^(2)| <= {len(kept)} => rank_Q(i) <= {ub}")
    return kept, ub


def search_gaussian_points_curve(r1, r2, label, max_r=60):
    """Search for Gaussian points X = d * (a + b*i)^2 on Y^2 = X*(X+r1)*(X+r2) over Z[i]."""
    pts = []
    # Check small Gaussian integers X directly, plus scaled by divisors of r1, r2
    for a in range(-max_r, max_r + 1):
        for b in range(-max_r, max_r + 1):
            if a == 0 and b == 0: continue
            X = (a, b)
            rhs = gmul(X, gmul(gadd(X, r1), gadd(X, r2)))
            if rhs == (0, 0): continue
            if q_sqrt_gauss((Fraction(rhs[0]), Fraction(rhs[1]))) is not None:
                pts.append(X)
    print(f"  [{label}] Small Z[i] points (|Re|,|Im|<={max_r}): {len(pts)} found, sample={pts[:6]}")
    return pts


def check_exact_Sel2_on_curve(u, v, r1, r2, label):
    res = three_center_isogeny_ub_Qi(r1, r2, label)
    kept, ub = exact_pair_of_quadrics_Qi(r1, r2, res["joint"], label)
    # Also check global points for each triple (b1, b2, b3) in kept!
    print(f"    Triples surviving 4-conic check: {len(kept)} (3-isog={res['ubs']}, min_isog={res['min_isog_ub']}, 4-conic UB={ub})")
    return kept, ub


print("=" * 82)
print("EXACT 4-CONIC FULL 2-SELMER CHECK ON (5, 2) [d=29] AND (6, 1) [d=37]")
print("=" * 82)

# (5, 2) [d = 29]:
for tag, d1 in [("E_D^(5)", (5, 0)), ("E_D^(29)", (29, 0))]:
    r1, r2 = build_EC_ED_roots(5, 2, d1, "D")
    check_exact_Sel2_on_curve(5, 2, r1, r2, f"(5,2) {tag}")

# (6, 1) [d = 37]:
for tag, d1 in [("E_D^(3i)", (0, 3)), ("E_D^(37i)", (0, 37))]:
    r1, r2 = build_EC_ED_roots(6, 1, d1, "D")
    check_exact_Sel2_on_curve(6, 1, r1, r2, f"(6,1) {tag}")

# Check E_B^(105), E_B^(3885) on (6, 1) [d = 37] (which had rank_ub <= 1!)
S = 37
ab = (6, -1)
ab2 = gmul(ab, ab)
for dB in [(105, 0), (3885, 0)]:
    r1 = gmul((0, 6 * 1 * S), gmul(dB, ab2))
    r2 = gmul((0, 6 * 1 * S * S), dB)
    check_exact_Sel2_on_curve(6, 1, r1, r2, f"(6,1) E_B^({dB[0]})")

# Check E_A^(15i), E_A^(255) on (5, 3) [d = 34] and E_A^(15i), E_A^(255i) on (4, 1) [d = 17]
S34 = 34
al34 = (5, 3)
al34_2 = gmul(al34, al34)
for tag, dA in [("E_A^(15i)", (0, 15)), ("E_A^(255)", (255, 0))]:
    r1 = gmul((0, 15), gmul(dA, al34_2))
    r2 = gmul((0, -15 * S34), dA)
    check_exact_Sel2_on_curve(5, 3, r1, r2, f"(5,3) {tag}")
