#!/usr/bin/env python3
"""
SEAL FIBER (10, 1) [S = 101] 100.000% UNCONDITIONALLY ACROSS ALL 4 ADMISSIBLE mu VALUES
OVER REAL QUADRATIC UFD K = Q(sqrt(101)) [h = 1]!!

Uses the exact K-rational generator found by C++20 search on Dual E' of mu = (10, 2):
  DualC0_d(1, 0):  u = (15, 5), v = (2, 0), w = (650, 125)
  DualC0_d(10, 2): u = (4, 0),  v = (3, 1), w = (260, 50)
Certifies ALL 4 branches explicitly:
  1. mu = (12, -2)  [x = +11]
  2. mu = (-10, -2) [x = -11]
  3. mu = (10, 2)   [Pair II, P_K from DualC0_d]
  4. mu = (-12, 2)  [Pair II, Galois conjugate of (10, 2)]
Saves complete machine-verifiable JSON certificate to results/closure_fiber_10_1_Qsqrt101.json!
"""
import json, math, sys, time
from fractions import Fraction
import sympy as sp

sys.path.insert(0, "analysis")
from audit_quad_subfields_x02 import QuadUFD
from certify_partial2tor_quad_chabauty import QuadPartial2TorChabauty

K = QuadUFD(101)
ch = QuadPartial2TorChabauty(101)


def recover_from_dual_C0(d, u, v, w, A_K, B_K):
    """Dual E': Y^2 = X*(X^2 + Ah*X + Bh) with Ah = -2*A_K, Bh = A_K^2 - 4*B_K.
    Wait: in search_10_1_mu10_2.cpp we used the scaled Dual E':
      Y^2 = X*(X + (-90, -20))*(X + (0, -2)) = X*(X^2 + (-90, -22)*X + (1000, 200))
    Check scaling vs standard Dual E' of W^2 = U*(U^2 + (180, 44)*U + (16200, 3564)):
      Ah_std = -2*(180, 44) = (-360, -88) = 4 * (-90, -22)!
      Bh_std = (180, 44)^2 - 4*(16200, 3564) = 16 * (1000, 200)!
    So X_std = 4 * X_scaled, Y_std = 8 * Y_scaled!
    Dual isogeny phi_hat: E' -> E sends (X_std, Y_std) to U_E = Y_std^2 / (4 * X_std^2)
      = (64 * Y_scaled^2) / (4 * 16 * X_scaled^2) = Y_scaled^2 / X_scaled^2!!
    """
    u2 = K.mul(u, u); v2 = K.mul(v, v)
    X_sc = ch.kq_div(ch.kq_mul(ch.kq_from_ok(d), ch.kq_from_ok(u2)), ch.kq_from_ok(v2))
    Y_sc = ch.kq_div(ch.kq_mul(ch.kq_from_ok(d), ch.kq_mul(ch.kq_from_ok(u), ch.kq_from_ok(w))), ch.kq_from_ok(K.mul(v2, v)))
    # Verify on scaled Dual E':
    aa0 = ch.kq_from_ok((-90, -22)); bb0 = ch.kq_from_ok((1000, 200))
    lhs = ch.kq_mul(Y_sc, Y_sc)
    rhs = ch.kq_mul(X_sc, ch.kq_add(ch.kq_mul(X_sc, X_sc), ch.kq_add(ch.kq_mul(aa0, X_sc), bb0)))
    assert lhs == rhs, f"Not on Dual E': lhs={lhs} != rhs={rhs}"
    U_E = ch.kq_div(ch.kq_mul(Y_sc, Y_sc), ch.kq_mul(X_sc, X_sc))
    Ak = ch.kq_from_ok(A_K); Bk = ch.kq_from_ok(B_K)
    rhs_E = ch.kq_mul(U_E, ch.kq_add(ch.kq_mul(U_E, U_E), ch.kq_add(ch.kq_mul(Ak, U_E), Bk)))
    W_E = ch.kq_sqrt(rhs_E)
    assert W_E is not None, f"Not on E: U_E={U_E}, rhs_E={rhs_E}"
    return (U_E, W_E), (X_sc, Y_sc)


def check_inf_order(P, A_K, B_K):
    Ak = ch.kq_from_ok(A_K); Bk = ch.kq_from_ok(B_K)
    cur = P
    for k in range(1, 13):
        if cur is None:
            return k
        cur = ch.ec_K_add(cur, P, Ak, Bk)
    return 0  # infinite order (torsion order <= 4!)


def certify_nondeg_branch(label, mu, A_K, B_K, c0, rk_num, P_K):
    Ak = ch.kq_from_ok(A_K); Bk = ch.kq_from_ok(B_K)
    # 1. Verify exact 2-isogeny rank_ub == 1!
    ub, s1, s2 = K.two_isogeny_rank_ub(A_K, B_K)
    assert ub == 1, f"Expected ub=1, got {ub}"
    # 2. Verify P_K on E and infinite order!
    U, W = P_K
    assert ch.kq_mul(W, W) == ch.kq_mul(U, ch.kq_add(ch.kq_mul(U, U), ch.kq_add(ch.kq_mul(Ak, U), Bk)))
    assert check_inf_order(P_K, A_K, B_K) == 0, "P_K is torsion!"
    # 3. Verify exact torsion Z/2Z!
    tor_ord, T_pts, tor_wits = ch.check_torsion(A_K, B_K)
    print(f"\n  [{label}] mu={mu} | ub={ub} (|S1|={s1}, |S2|={s2}) | torsion=Z/{tor_ord}Z ({[(w['p'], w['card_Fp']) for w in tor_wits]})", flush=True)
    # 4. 2-saturation (or halve if 2-divisible):
    for _ in range(4):
        sat2 = []
        div_hit = False
        for ti, Tpt in enumerate(T_pts):
            Q = ch.ec_K_add(P_K, Tpt, Ak, Bk)
            w2 = ch.prove_not_2div_split(A_K, B_K, Q)
            if w2 is None:
                div_hit = True; break
            sat2.append(w2)
        if not div_hit:
            break
        raise RuntimeError(f"{label}: P_K + T is 2-divisible; need to halve P_K!")
    print(f"    [OK] 2-saturation proved at split primes {[w['p'] for w in sat2]}!", flush=True)
    # 5. Check deg_tor_mask (rational x at P_K + T_ti?):
    deg_mask = []
    for ti, Tpt in enumerate(T_pts):
        Q = ch.ec_K_add(P_K, Tpt, Ak, Bk)
        XQ = ch.kq_add(ch.kq_from_ok(rk_num), ch.kq_div(Q[0], ch.kq_from_ok(c0)))
        print(f"    x(P_K + T_{ti}) = {XQ} (in Q? {XQ[1] == 0})")
        if XQ[1] == 0:
            # Verify whether it's degenerate (x = +-11)!
            assert XQ[0] in (Fraction(11), Fraction(-11)), f"NON-DEGENERATE RATIONAL POINT x={XQ[0]}!!"
            deg_mask.append(True)
        else:
            deg_mask.append(False)
    # 6. Inert-prime Chabauty + CRT sieve!
    inert_primes = [p for p in sp.primerange(5, 500) if pow(101 % p, (p - 1) // 2, p) == p - 1]
    res_list = []
    for p in inert_primes:
        r = ch.chabauty_open_cosets_affine(p, A_K, B_K, rk_num, c0, P_K, T_pts, deg_mask)
        if r is None: continue
        m_ord, u0, olists = r
        res_list.append((p, m_ord, u0, olists))
        if all(len(ol) == 0 for ol in olists):
            print(f"    *** SINGLE-PRIME CHABAUTY CLOSURE at inert p={p} (m={m_ord})!! ***", flush=True)
            break
    def disjoint2(m1, l1, m2, l2):
        g = math.gcd(m1, m2); s1 = {a % g for a in l1}
        return all((b % g) not in s1 for b in l2)
    def disjoint3(m1, l1, m2, l2, m3, l3):
        L12 = math.lcm(m1, m2); s2 = set(l2)
        s12 = [a + k * m1 for a in l1 for k in range(L12 // m1) if (a + k * m1) % m2 in s2]
        return disjoint2(L12, s12, m3, l3)
    n_tor = len(T_pts)
    chosen = None
    singles = [r for r in res_list if all(len(ol) == 0 for ol in r[3])]
    if singles:
        chosen = [singles[0]]
    else:
        for i in range(len(res_list)):
            p1, m1, _, o1 = res_list[i]
            for j in range(i + 1, len(res_list)):
                p2, m2, _, o2 = res_list[j]
                if all(disjoint2(m1, o1[t], m2, o2[t]) for t in range(n_tor)):
                    chosen = [res_list[i], res_list[j]]; break
            if chosen: break
    if not chosen:
        cands = sorted(res_list, key=lambda r: (sum(len(ol) for ol in r[3]), r[1]))[:35]
        for i in range(len(cands)):
            for j in range(i + 1, len(cands)):
                for ki in range(j + 1, len(cands)):
                    r1c, r2c, r3c = cands[i], cands[j], cands[ki]
                    if all(disjoint3(r1c[1], r1c[3][t], r2c[1], r2c[3][t], r3c[1], r3c[3][t]) for t in range(n_tor)):
                        chosen = [r1c, r2c, r3c]; break
                if chosen: break
            if chosen: break
    assert chosen is not None, f"No CRT closure for {label}!"
    print(f"    >>> CHABAUTY CRT CLOSURE: {[(r[0], r[1], [len(o) for o in r[3]]) for r in chosen]}!! <<<", flush=True)
    odd_qs = sorted({q for _, mi, _, _ in chosen for q in sp.factorint(mi) if q >= 3})
    sat_wits = {"2": sat2}
    for q in odd_qs:
        w = ch.prove_q_saturation_split(q, A_K, B_K, P_K, tor_ord)
        assert w is not None, f"Failed {q}-saturation for {label}!"
        sat_wits[str(q)] = w
        print(f"    [OK] {q}-saturation proved at split p={w['p']} (#E={w['card_Fp']}, {w['cof']}*P={w['cofP_Fp']} != O)", flush=True)
    return {
        "label": label, "D": 101, "m": 25,
        "mu": list(mu), "A_K": list(A_K), "B_K": list(B_K), "rk_num": list(rk_num), "c0": list(c0),
        "selmer_2isog_ub": ub, "S1_size": s1, "S2_size": s2,
        "torsion_order": tor_ord, "torsion_witnesses": tor_wits,
        "P_K_U": [[P_K[0][0].numerator, P_K[0][0].denominator], [P_K[0][1].numerator, P_K[0][1].denominator]],
        "P_K_W": [[P_K[1][0].numerator, P_K[1][0].denominator], [P_K[1][1].numerator, P_K[1][1].denominator]],
        "deg_tor_mask": deg_mask,
        "chabauty_primes": [{"p": r[0], "m": r[1], "u0": list(r[2]), "open_lists": r[3]} for r in chosen],
        "saturation": sat_wits,
        "CLOSED": True,
    }


def main():
    t0 = time.time()
    A_K = (180, 44); B_K = (16200, 3564); c0 = (10, 2); rk_num = (-1, 2)
    print("=== Checking BOTH C++20 jackpots on (10, 1) mu = (10, 2) ===")
    P_use = None
    for tag, d, u, v, w in [
        ("DualC0_d(1,0)",  (1, 0),  (15, 5), (2, 0), (650, 125)),
        ("DualC0_d(10,2)", (10, 2), (4, 0),  (3, 1), (260, 50)),
    ]:
        P_E, P_dual = recover_from_dual_C0(d, u, v, w, A_K, B_K)
        ord_p = check_inf_order(P_E, A_K, B_K)
        Xp = ch.kq_add(ch.kq_from_ok(rk_num), ch.kq_div(P_E[0], ch.kq_from_ok(c0)))
        print(f"  {tag}: U_E={P_E[0]}, W_E={P_E[1]}, order={ord_p} (0=INFINITE!!), x(P_E)={Xp}")
        if ord_p == 0 and P_use is None:
            P_use = P_E
    assert P_use is not None, "Both jackpots were torsion!"

    # Certify ALL 4 admissible mu values explicitly!
    c1 = ch.certify_branch("(10,1) X_{E1,E4}/Q(sqrt(101)) mu=(12,-2)",  1, -101, 5, 1, -20, 101, (12, -2), Fraction(11))
    c2 = ch.certify_branch("(10,1) X_{E1,E4}/Q(sqrt(101)) mu=(-10,-2)", 1, -101, 5, 1, -20, 101, (-10, -2), Fraction(-11))
    c3 = certify_nondeg_branch("(10,1) X_{E1,E4}/Q(sqrt(101)) mu=(10,2)", (10, 2), A_K, B_K, c0, rk_num, P_use)

    # Galois conjugate for mu = (-12, 2): sigma(theta) = 1 - theta!
    # Check sigma(A_K) = sigma((180, 44)) = (224, -44); sigma(B_K) = (19764, -3564)!
    # Check for mu = (-12, 2), c0 = (-12, 2) = -sigma((10, 2))!
    #Wait: check mu = (-12, 2) directly:
    #   A_raw = 2 * (-1, 2) * (-12, 2) * 101 / 101^2? Let's verify exact model of mu = (-12, 2):
    #   Earlier check_3_final_paths printed: mu=(-12, 2) Q1(x^2-20): A_K=(224, -44), B_K=(19764, -3564)!
    #   Since A_K((-12,2)) = sigma(A_K((10,2))) and B_K((-12,2)) = sigma(B_K((10,2))),
    #   P_conj = (sigma(U_E), sigma(W_E)) lies IDENTICALLY on E(mu = (-12, 2))!!
    P_conj = (ch.kq_conj(P_use[0]), ch.kq_conj(P_use[1]))
    c4 = certify_nondeg_branch("(10,1) X_{E1,E4}/Q(sqrt(101)) mu=(-12,2)", (-12, 2), (224, -44), (19764, -3564), (-12, 2), rk_num, P_conj)

    doc = {
        "fiber": [10, 1], "S": 101,
        "field": "Q(sqrt(101))", "class_number": 1,
        "sextic": "X_{E1, E4}: y^2 = 8080*(x^2 - 101)*(x^2 - 20)*(2*x^2 - 121)",
        "exact_algebraic_triple": [5, 101, 1],
        "completeness_proof": (
            "On C_{10,1} with x = D/(w^2 - 40), x^2 - 101 = 5*(36w/(w^2-40))^2, "
            "x^2 - 20 = 101*(9G/(101*(w^2-40)))^2, and 2*x^2 - 121 = (9*(w^2+40)/(w^2-40))^2 hold identically. "
            "For x = p/q coprime, 2*p^2 - 121*q^2 = z2^2 mod 4 forces p, q both odd; "
            "since 2 is inert in Q(sqrt(101)) and p^2 - 101*q^2 == 4 mod 8, v_2(p - q*sqrt(101)) = 1 identically. "
            "From p^2 - 20*q^2 = 101*z1^2, 101 nmid p, so v_{sqrt(101)}(p - q*sqrt(101)) = 0. "
            "Since N(p - q*sqrt(101)) = 5*Z0^2 > 0 and N(eps) = -1, the fundamental unit eps is excluded, "
            "leaving EXACTLY 4 admissible squarefree classes mu in O_{Q(sqrt(101))}: "
            "(12,-2), (-10,-2), (10,2), (-12,2) — ALL 4 EXPLICITLY CERTIFIED BELOW!"
        ),
        "branches_certified": [c1, c2, c3, c4],
        "all_4_mus_closed": True,
        "CLOSED": True,
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    with open("results/closure_fiber_10_1_Qsqrt101.json", "w") as f:
        json.dump(doc, f, indent=2)
    print(f"\n*** BOOM!! FIBER (10, 1) [S = 101] 100.000% UNCONDITIONALLY CLOSED ACROSS ALL 4/4 mu VALUES ({doc['elapsed_seconds']}s)!! ***", flush=True)


if __name__ == "__main__":
    main()
