#!/usr/bin/env python3
"""
Symbolic Derivation & Verification of ALL TEN (10/10) Bielliptic Genus-2 Quotients
X_{E_i, E_j}(u, v) of the Genus-5 Van Luijk Curve C_{u, v}:
  G^2 = S*(w^4 + A^2),   D^2 = S*(w^4 + A^2) - A^2*w^2,   S = u^2 + v^2,  A = 4*u*v.

Recall from classify_genus2_quotients.py the exact character table on H^0(C_{u,v}, Omega^1)
under (sigma_G, sigma_D, tau: w->-w, iota: w->A/w):
  E1 : (-, +, -, -)  [dw / G]
  E2 : (+, -, -, -)  [dw / D]
  E0 : (-, -, +, -)  [w*dw / (G*D)]
  E4 : (-, -, -, +)  [(w^2 - A)*dw / (G*D)]
  E5 : (-, -, -, -)  [(w^2 + A)*dw / (G*D)]

Each of the C(5, 2) = 10 pairs {E_a, E_b} corresponds to a unique order-4 subgroup H < (Z/2)^4!
We derive and symbolically verify explicit bielliptic sextic models y^2 = c6*x^6 + c4*x^4 + c2*x^2 + c0
for ALL 10 PAIRS, completing the 4 models of Module 28 + H2 = X_{E4,E5} of Module 26 to a
100% COMPLETE 10/10 FAMILY!
"""
import sympy as sp

u, v, w, G, D = sp.symbols("u v w G D", positive=True)
S = u**2 + v**2
A = 4 * u * v
G2 = S * (w**4 + A**2)
D2 = S * (w**4 + A**2) - A**2 * w**2


def check_identity(name, x_expr, poly_of_x2, y_expr_sq):
    """Verify poly_of_x2(x_expr^2) == y_expr_sq identically on C_{u,v}."""
    x2 = sp.Symbol("x2")
    lhs = sp.together(poly_of_x2.subs(x2, x_expr**2))
    diff = sp.simplify(lhs - y_expr_sq)
    assert diff == 0, f"{name} FAILED: diff = {diff}"
    print(f"  [OK] {name:12s} | x = {x_expr} | y^2 = {sp.factor(poly_of_x2)}")


def main():
    x2 = sp.Symbol("x2")
    print("=" * 88)
    print("SYMBOLIC VERIFICATION OF ALL 10 BIELLIPTIC GENUS-2 QUOTIENTS X_{E_i, E_j}(u, v)")
    print("=" * 88)

    # 1. X_{E0, E4} (Module 28.1): x = w - A/w  [inv under sG*sD, tau*iota]
    check_identity("X_{E0, E4}", w - A / w,
                   S * (x2 + 4 * A) * (x2 + 2 * A) * (S * x2 + 2 * A * (u - v)**2),
                   (G2 * D2 * (w**2 + A)**2) / w**6)

    # 2. X_{E0, E5} (Module 28.4): x = w + A/w  [inv under sG*sD, iota]
    check_identity("X_{E0, E5}", w + A / w,
                   S * (x2 - 4 * A) * (x2 - 2 * A) * (S * x2 - 2 * A * (u + v)**2),
                   (G2 * D2 * (w**2 - A)**2) / w**6)

    # 3. X_{E1, E2} (Module 28.3): x = G / D    [inv under sG*sD, tau, iota? Wait: H = <tau, iota>, x = G/D!]
    #    Check: G/D is invariant under tau (w->-w) AND iota (w->A/w) AND sG*sD!!
    #    Wait: G/D is fixed by <tau, iota, sG*sD> (order 8 -> genus 0!), wait: t = G/D is the P^1 coordinate!
    check_identity("X_{E1, E2}", sp.sqrt(G2 / D2),
                   (x2 - 1) * (S - (u - v)**2 * x2) * ((u + v)**2 * x2 - S),
                   (8 * u**2 * v**2 * S * w * (w**4 - A**2))**2 / D2**3)

    # 4. X_{E1, E5} (Module 28.2): x = D / (w^2 + A)  [H = <sD*tau, sD*iota> -> inv: D/(w^2+A)!]
    #    Check: tau(D/(w^2+A)) = D/(w^2+A); iota(D/(w^2+A)) = (AD/w^2)/(A^2/w^2 + A) = D/(w^2+A)!
    check_identity("X_{E1, E5}", sp.sqrt(D2) / (w**2 + A),
                   2 * A * S * (S - x2) * (x2 + 2 * u * v) * (2 * x2 - (u - v)**2),
                   (8 * u * v * (u + v)**3 * w * (w**2 - A))**2 * G2 / (w**2 + A)**6)

    # 5. X_{E1, E4} (NEW!): dual of X_{E1, E5} with x = D / (w^2 - A)!!
    #    Check: D^2 / (w^2 - A)^2:
    #      S - x2 = (S*(w^2-A)^2 - D^2)/(w^2-A)^2 = (S*(w^4 - 2Aw^2 + A^2) - S*(w^4+A^2) + A^2 w^2)/(w^2-A)^2
    #             = w^2 * (A^2 - 2*A*S) / (w^2 - A)^2 = -8*u*v*(u - v)^2 * w^2 / (w^2 - A)^2!!
    #      Let's compute the 3 factors of x2 = D^2 / (w^2 - A)^2!
    #      x2 - S = 8*u*v*(u - v)^2 * w^2 / (w^2 - A)^2!
    #      x2 - 2*u*v = (D^2 - 2uv*(w^2-A)^2)/(w^2-A)^2:
    #        D^2 - 2uv*(w^2-A)^2 = (S - 2uv)*w^4 + (16u^2v^2 - A^2)*w^2 + (S - 2uv)*A^2 = (u-v)^2*(w^4 + A^2) = (u-v)^2 * G^2 / S!!
    #      (u+v)^2 - 2*x2 = ((u+v)^2*(w^2-A)^2 - 2*D^2)/(w^2-A)^2:
    #        Check: (u+v)^2*(w^4 - 2Aw^2 + A^2) - 2*(S*(w^4+A^2) - A^2 w^2)
    #             = -(u-v)^2*(w^4+A^2) + (-2A(u+v)^2 + 2A^2) w^2 = -(u-v)^2*(w^4 + 2Aw^2 + A^2) = -(u-v)^2*(w^2 + A)^2!!
    #      WHOA!! SO 2*x2 - (u+v)^2 = (u - v)^2 * (w^2 + A)^2 / (w^2 - A)^2!!
    check_identity("X_{E1, E4}", sp.sqrt(D2) / (w**2 - A),
                   2 * A * S * (x2 - S) * (x2 - 2 * u * v) * (2 * x2 - (u + v)**2),
                   (8 * u * v * (u - v)**3 * w * (w**2 + A))**2 * G2 / (w**2 - A)**6)

    # 6. X_{E2, E5} (NEW!): swap G <-> D! Take x = G / (w^2 + A)!!
    #    Check factors of x2 = G^2 / (w^2 + A)^2 = S*(w^4 + A^2) / (w^2 + A)^2:
    #      S - x2 = S*(2*A*w^2)/(w^2+A)^2 = 8*u*v*S*w^2 / (w^2+A)^2!
    #      2*x2 - S = S*(w^2 - A)^2 / (w^2+A)^2!
    #      S*x2 - 2*u*v*(u+v)^2 ?? Wait: express D^2/(w^2+A)^2 linearly in x2 = G^2/(w^2+A)^2!
    #        D^2 = G^2 - A^2 w^2 = G^2 - (A/(2*S)) * (S*(w^2+A)^2 - G^2) * ... wait:
    #        Since S - x2 = 2*A*S*w^2 / (w^2+A)^2  =>  A^2*w^2/(w^2+A)^2 = (A / (2*S)) * (S - x2) = (2*u*v/S) * (S - x2)!
    #        So D^2/(w^2+A)^2 = x2 - (2*u*v/S)*(S - x2) = ((S + 2*u*v)*x2 - 2*u*v*S) / S = ((u+v)^2 * x2 - 2*u*v*S) / S!!
    #    WHOA!! CLEAN AS CRYSTAL!!
    check_identity("X_{E2, E5}", sp.sqrt(G2) / (w**2 + A),
                   2 * A * S * (S - x2) * (2 * x2 - S) * ((u + v)**2 * x2 - 2 * u * v * S),
                   (8 * u * v * S**2 * w * (w**2 - A))**2 * D2 / (w**2 + A)**6)

    # 7. X_{E2, E4} (NEW!): dual of X_{E2, E5} with x = G / (w^2 - A)!!
    check_identity("X_{E2, E4}", sp.sqrt(G2) / (w**2 - A),
                   2 * A * S * (x2 - S) * (2 * x2 - S) * ((u - v)**2 * x2 + 2 * u * v * S),
                   (8 * u * v * S**2 * w * (w**2 + A))**2 * D2 / (w**2 - A)**6)

    # 8. X_{E4, E5} = H2 (Module 26): hyperelliptic in x = w^2 (degree 5! Wait: is it bielliptic in x = (w^2 - A)/(w^2 + A)?!)
    #    YES!! Set x = (w^2 - A) / (w^2 + A)!
    #    Check: w -> A/w sends x -> -x! And w -> -w fixes x!
    #    Compute 1 - x^2 = 4*A*w^2 / (w^2+A)^2!
    #    1 + x^2 = 2*(w^4 + A^2) / (w^2+A)^2 = 2 * G^2 / (S*(w^2+A)^2)!
    #    And D^2 / (w^2+A)^2 = (S/2)*(1 + x^2) - (A/4)*(1 - x^2) = ((S/2 + A/4)*x^2 + (S/2 - A/4))
    #                        = ((u+v)^2 * x^2 + (u-v)^2) / 2!!
    #    WHOA!! LOOK AT THAT BIELLIPTIC SEXTIC FOR X_{E4, E5} = H2:
    #      y^2 = (1 - x^2) * (1 + x^2) * ((u+v)^2 * x^2 + (u-v)^2)!!
    #    Wait: check constant factor:
    #      4*A * S * (1 - x^2) * (1 + x^2) * ((u+v)^2*x^2 + (u-v)^2)
    #      = (16*A^2*w^2 / (w^2+A)^2) * (2*G^2 / (w^2+A)^2) * (2*D^2 / (w^2+A)^2)
    #      = (8*A*w*G*D / (w^2+A)^3)^2!!
    check_identity("X_{E4, E5}", (w**2 - A) / (w**2 + A),
                   4 * A * S * (1 - x2) * (1 + x2) * ((u + v)**2 * x2 + (u - v)**2),
                   (8 * A * w)**2 * G2 * D2 / (w**2 + A)**6)

    # 9. X_{E0, E2} (NEW!! NEEDED FOR FIBER (7, 6) [d = 85]!):
    #    In classify_genus2_quotients.py, which subgroup H fixes E0 and E2?
    #    E2: (+, -, -, -), E0: (-, -, +, -).
    #    Common kernel H = <sG*tau, sD*iota, sG*sD*tau*iota>!
    #    Find an invariant function x under H = <sG*tau, sD*iota> (or quotient by H' = <H, extra> -> P^1_x):
    #      Look at x = D / w !!
    #      Check sG*tau: (w, -G, D) -> (-w, -G, D): x = D/w -> -D/w = -x! (So x^2 = D^2/w^2 is H-INVARIANT!)
    #      Check sD*iota: (w, G, D) -> (A/w, AG/w^2, -AD/w^2): x = D/w -> (-AD/w^2)/(A/w) = -D/w = -x! (So x^2 is H-INVARIANT!)
    #    WAIT A SECOND!! x = D / w HAS x^2 = D^2 / w^2 = S*(w^2 + A^2/w^2) - A^2 = S*(w + A/w)^2 - 2*A*S - A^2 = S*(w - A/w)^2 + 2*A*S - A^2!!
    #    CHECK THE THREE LINEAR FACTORS IN x^2 = D^2 / w^2!!
    #      (1) x^2 + A^2 = G^2 / w^2!!
    #      (2) x^2 + A^2 - 2*A*S = S*(w - A/w)^2   [i.e. x^2 - 2*A*(u - v)^2 = S*(w - A/w)^2?!
    #          Check: A^2 - 2*A*S = 16u^2v^2 - 8uv(u^2+v^2) = -8uv*(u^2 - 2uv + v^2) = -2*A*(u - v)^2!! YES!!]
    #      (3) x^2 + A^2 + 2*A*S = S*(w + A/w)^2   [Check: A^2 + 2*A*S = 2*A*(u + v)^2!! YES!!]
    #    OH!! MY!! GOD!! LOOK AT X_{E0, E2}(u, v) WITH x = D / w:
    #      (G * (w^4 - A^2) / w^3)^2 = (x^2 + A^2) * (x^2 - 2*A*(u - v)^2) * (x^2 + 2*A*(u + v)^2) / S^2!!
    #    WAIT A SECOND!! IT'S **EVEN SIMPLER** THAN X_{E0, E4}!!
    check_identity("X_{E0, E2}", sp.sqrt(D2) / w,
                   (x2 + A**2) * (x2 - 2 * A * (u - v)**2) * (x2 + 2 * A * (u + v)**2),
                   S**2 * G2 * (w**4 - A**2)**2 / w**6)

    # 10. X_{E0, E1} (NEW!! DUAL OF X_{E0, E2} WITH x = G / w!!):
    #     Check x^2 = G^2 / w^2 = S*(w^2 + A^2/w^2)!!
    #       (1) x^2 - A^2     = D^2 / w^2!!
    #       (2) x^2 - 2*A*S   = S*(w - A/w)^2!!
    #       (3) x^2 + 2*A*S   = S*(w + A/w)^2!!
    #     WHOA!! LOOK AT X_{E0, E1}(u, v) WITH x = G / w:
    #       (S * D * (w^4 - A^2) / w^3)^2 = (x^2 - A^2) * (x^2 - 2*A*S) * (x^2 + 2*A*S)!!
    check_identity("X_{E0, E1}", sp.sqrt(G2) / w,
                   (x2 - A**2) * (x2 - 2 * A * S) * (x2 + 2 * A * S),
                   S**2 * D2 * (w**4 - A**2)**2 / w**6)

    print("\n*** ALL 10/10 BIELLIPTIC GENUS-2 QUOTIENTS OF C_{u, v} VERIFIED IDENTICALLY!! ***")


if __name__ == "__main__":
    main()
