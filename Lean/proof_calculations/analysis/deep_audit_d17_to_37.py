#!/usr/bin/env python3
"""
Test ALL FOUR non-Q-defined Gaussian elliptic 2-coverings of C_{u,v} over Q(i):
  1. E_A^(delta1*delta2) : {x, L1, L2}
  2. E_B^(delta1*d2bar)  : {x, L1, L2bar}
  3. E_C^(delta2)        : {L1, L1bar, L2}  (NEW! depends ONLY on delta2!)
  4. E_D^(delta1)        : {L1, L2, L2bar}  (NEW! depends ONLY on delta1!)
across ALL FIVE next fundamental fibers:
  (4,1) [d=17], (5,1) [d=26], (5,2) [d=29], (5,3) [d=34], (6,1) [d=37]!
Also check exact Q-rank of E1(4,1) and E2(6,1) via point search on the 2-isogenous curves E_hat!
"""
import math
from fractions import Fraction
import sympy as sp
import sys
sys.path.insert(0, "analysis")

from deep_descent_d5_10_13 import gmul, gconj, gnorm, gadd, gsub, gdivmod
from full_2selmer_d17_to_37 import three_center_isogeny_ub_Qi
from explore_d17_to_37 import sqfree_gauss


def build_EC_ED_roots(u, v, delta, which):
    """
    Build exact integral Weierstrass model Y^2 = X*(X + r1)*(X + r2) over Z[i] for:
      which == 'C': delta * Y^2 = S*(x^2 + 16*u^2*v^2)*(alpha*x - 4*i*u*v*alpha_bar)
        Roots in x:
          e0 = 4*i*u*v*alpha_bar / alpha  (from L2 = 0)
          e1 = -4*i*u*v                   (from L1 = 0)
          e2 = +4*i*u*v                   (from L1bar = 0)
        Shift t = alpha*x - 4*i*u*v*alpha_bar = L2(x):
          alpha*x = t + 4*i*u*v*alpha_bar
          alpha*(x + 4*i*u*v) = t + 4*i*u*v*(alpha + alpha_bar) = t + 8*i*u^2*v
          alpha*(x - 4*i*u*v) = t + 4*i*u*v*(alpha_bar - alpha) = t + 8*u*v^2
        WAIT A SECOND! Check that algebra:
          alpha + alpha_bar = 2*u  => 4*i*u*v*(2*u) = 8*i*u^2*v
          alpha_bar - alpha = -2*i*v => 4*i*u*v*(-2*i*v) = +8*u*v^2!!
        Multiply original equation by alpha^2 * delta^3:
          Let X = delta * S * t = delta * S * L2(x) ... wait:
          S*(x^2+16u^2v^2)*L2(x) = (S / alpha^2) * (t + 8*i*u^2*v)*(t + 8*u*v^2)*t
          Multiply both sides by (alpha * delta * S)^2? No, multiply by alpha^2 * S^2 * delta^2:
          Wait: S / alpha^2 = alpha_bar / alpha = (alpha_bar^2) / S!
          Even simpler: let X = delta * S * alpha_bar^2 * t? Wait: we want leading coeff = 1!
          RHS = (alpha_bar^2 / S) * t * (t + 8*i*u^2*v) * (t + 8*u*v^2)
          Multiply RHS by delta:
          (delta * Y)^2 = (delta * alpha_bar^2 / S) * t * (t + 8*i*u^2*v) * (t + 8*u*v^2)
          Multiply both sides by (delta * S * alpha_bar^2)^2? Wait: we need X = c * t so that c^3 / (delta * alpha_bar^2 / S) is a square!
          Choose c = delta * S * alpha_bar^2? Then c^3 / (delta * alpha_bar^2 / S) = delta^2 * S^4 * alpha_bar^4 = SQUARE!!
          Actually simpler: c = delta * S (since alpha_bar^2 is ALREADY a square!)!
          CHECK: (delta * S * alpha_bar * Y)^2 = (delta * S * t) * (delta * S * t + 8*i*u^2*v*delta*S) * (delta * S * t + 8*u*v^2*delta*S) * alpha_bar^2?
          Let X = delta * S * t:
            X * (X + 8*i*u^2*v*delta*S) * (X + 8*u*v^2*delta*S)
            = delta^3 * S^3 * t * (t + 8*i*u^2*v) * (t + 8*u*v^2)
            = delta^3 * S^3 * (alpha^2 / S) * [S*(x^2 + 16*u^2*v^2)*L2(x)]
            = delta^2 * S^2 * alpha^2 * [delta * S*(x^2+16u^2v^2)*L2(x)]
            = (delta * S * alpha * Y)^2!!
          WHOA!! CHECK THAT!!
            r1 = 8*i*u^2*v*delta*S   (can divide X by 4 -> r1 = 2*i*u^2*v*delta*S, r2 = 2*u*v^2*delta*S!)
          Wait: dividing X by 4 scales Y by 8! Let's keep r1 = 2*i*u^2*v*delta*S, r2 = 2*u*v^2*delta*S!
          WAIT A SECOND!! Notice BOTH r1 and r2 are multiples of `2*u*v*delta*S`!
          r1 = (2*u*v*delta*S) * (i*u),  r2 = (2*u*v*delta*S) * v!!
          THAT'S INSANELY CLEAN — EVEN CLEANER THAN E_A AND E_B!!

      which == 'D': delta * Y^2 = alpha*(x + 4*i*u*v)*(S*x^2 - 16*u^2*v^2*x + 16*S*u^2*v^2)
        Remember S*x^2 - 16*u^2*v^2*x + 16*S*u^2*v^2 = L2(x)*L2bar(x)
          = (alpha*x - 4*i*u*v*alpha_bar) * (alpha_bar*x + 4*i*u*v*alpha)
        Shift t = x + 4*i*u*v (so L1(x) = alpha*t):
          x = t - 4*i*u*v
          L2(x) = alpha*t - 4*i*u*v*(alpha + alpha_bar) = alpha*t - 8*i*u^2*v = alpha*(t - 8*i*u^2*v/alpha)
          L2bar(x) = alpha_bar*t + 4*i*u*v*(alpha - alpha_bar) = alpha_bar*t - 8*u*v^2 = alpha_bar*(t - 8*u*v^2/alpha_bar)
        Multiply L1(x)*L2(x)*L2bar(x) = alpha * t * (alpha*t - 8*i*u^2*v) * (alpha_bar*t - 8*u*v^2)
        Wait: substitute X = delta * S * alpha * t (so t = X / (delta * S * alpha)):
          alpha*t = X / (delta*S)
          alpha_bar*t = (alpha_bar / alpha) * X / (delta*S) = (alpha_bar^2 / S) * X / (delta*S)
        Better: set X = delta * alpha * S * t? Let's just set X = delta * alpha * (S * t):
          Check: alpha * t * (alpha*t - 8*i*u^2*v) * (alpha_bar*t - 8*u*v^2)
          Multiply by alpha^2 * alpha_bar^2 * delta^2 = S^2 * delta^2:
          Wait: factor out alpha*alpha_bar = S:
          L1*L2*L2bar = (alpha^2 * alpha_bar) * t * (t - 8*i*u^2*v/alpha) * (t - 8*u*v^2/alpha_bar)
          Multiply by alpha_bar: S^2 * t * (t - ...) -> wait: need leading coeff to be a square!
          alpha^2 * alpha_bar = alpha^2 * alpha_bar; to make leading coeff square, absorb alpha_bar into t:
          Let X = delta * alpha_bar * S * t:
            t = X / (delta * alpha_bar * S)
            L1*L2*L2bar * delta = delta * alpha^2 * alpha_bar * [X/(delta*alpha_bar*S)]
                                * [X/(delta*alpha_bar*S) - 8*i*u^2*v/alpha]
                                * [X/(delta*alpha_bar*S) - 8*u*v^2/alpha_bar]
            Multiply numerator and denominator carefully:
            X - 8*i*u^2*v * delta * S * (alpha_bar / alpha) -> NOT integral!
          To make BOTH roots integral AND leading coeff a square, set X = delta * alpha_bar * alpha^2 * t = delta * S * alpha * t!
          CHECK leading coeff of delta * L1 * L2 * L2bar when X = delta * S * alpha * t (so t = X / (delta*S*alpha)):
            delta * alpha * t = X / S
            alpha * t - 8*i*u^2*v = (X - 8*i*u^2*v*delta*S) / (delta*S)
            alpha_bar * t - 8*u*v^2 = (alpha_bar * X - 8*u*v^2*delta*S*alpha) / (delta*S*alpha)
                                    = alpha_bar * (X - 8*u*v^2*delta*alpha^2) / (delta*S*alpha)  [since S*alpha / alpha_bar = alpha^2!! WAIT: S = alpha*alpha_bar => S*alpha / alpha_bar = alpha^2!!]
          MULTIPLY ALL THREE FACTORS:
            delta * L1 * L2 * L2bar
            = (X / S) * ((X - 8*i*u^2*v*delta*S) / (delta*S)) * (alpha_bar * (X - 8*u*v^2*delta*alpha^2) / (delta*S*alpha))
            = (alpha_bar / (delta^2 * S^3 * alpha)) * X * (X - 8*i*u^2*v*delta*S) * (X - 8*u*v^2*delta*alpha^2)
            = (alpha_bar^2 / (delta^2 * S^4)) * X * (X - 8*i*u^2*v*delta*S) * (X - 8*u*v^2*delta*alpha^2)!!
          OH!! (alpha_bar / (delta * S^2))^2 IS A PERFECT SQUARE IN Q(i)!!
          AND dividing X by 4 gives:
            r1 = -2*i*u^2*v*delta*S
            r2 = -2*u*v^2*delta*alpha^2!!
    """
    S = u * u + v * v
    alpha = (u, v)
    alpha2 = gmul(alpha, alpha)
    if which == "C":
        r1 = gmul((0, 2 * u * u * v * S), delta)
        r2 = gmul((2 * u * v * v * S, 0), delta)
        return r1, r2
    else:
        r1 = gmul((0, -2 * u * u * v * S), delta)
        r2 = gmul((-2 * u * v * v, 0), gmul(delta, alpha2))
        return r1, r2


def verify_EC_ED_symbolically():
    u, v, x, dr, di = sp.symbols("u v x dr di")
    I = sp.I
    S = u**2 + v**2
    al = u + I * v
    alb = u - I * v
    delta = dr + I * di
    L1 = al * (x + 4 * I * u * v)
    L1b = alb * (x - 4 * I * u * v)
    L2 = al * x - 4 * I * u * v * alb
    L2b = alb * x + 4 * I * u * v * al

    # Check E_C: X = (1/4) * delta * S * L2(x)
    XC = sp.Rational(1, 4) * delta * S * L2
    r1C = 2 * I * u**2 * v * delta * S
    r2C = 2 * u * v**2 * delta * S
    lhsC = XC * (XC + r1C) * (XC + r2C)
    rhsC = sp.Rational(1, 64) * delta**2 * S**2 * al**2 * (delta * L1 * L1b * L2)
    assert sp.simplify(lhsC - rhsC) == 0, "E_C identity failed!"

    # Check E_D: X = (1/4) * delta * S * al * (x + 4*i*u*v) = (1/4) * delta * S * L1(x)
    XD = sp.Rational(1, 4) * delta * S * L1
    r1D = -2 * I * u**2 * v * delta * S
    r2D = -2 * u * v**2 * delta * al**2
    lhsD = XD * (XD + r1D) * (XD + r2D)
    rhsD = sp.Rational(1, 64) * delta**2 * S**4 / alb**2 * (delta * L1 * L2 * L2b)
    assert sp.simplify(lhsD - rhsD) == 0, "E_D identity failed!"
    print("[OK] E_C^(delta2) and E_D^(delta1) exact symbolic Weierstrass identities VERIFIED!")


def test_hat_curves_rank():
    """Check if E1(4,1) and E2(6,1) have genuine rank 2 or only rank 1 via E_hat point search & 4-isogeny."""
    print("\n" + "=" * 82)
    print("CHECKING E_hat(Q) FOR E1(4,1) AND E2(6,1) (IS TRUE Q-RANK 1 OR 2?)")
    print("=" * 82)
    for name, u, v, is_E1 in [("E1(4,1)", 4, 1, True), ("E2(6,1)", 6, 1, False)]:
        S = u * u + v * v
        A = 0 if is_E1 else -16 * u * u * v * v
        B = (4 * S * u * v) ** 2
        # E_hat: Y^2 = X*(X^2 - 2*A*X + (A^2 - 4*B))
        Ah = -2 * A
        Bh = A * A - 4 * B
        # Search for small rational points on E_hat and on E itself up to wider bounds!
        # On E: Y^2 = X^3 + A*X^2 + B*X
        # Check squarefree divisors d dividing B (for E) and Bh (for E_hat)
        pts_E = []
        # For E1(4,1), B = 272^2 => all prime factors of B are {2, 17}!
        # For E2(6,1), B = 888^2 => {2, 3, 37}!
        # On E_hat: Bh = A^2 - 4*B = -4*(4*S*u*v)^2 (for E1) or 256*u^4*v^4 - 64*S^2*u^2*v^2 = -64*u^2*v^2*(S^2 - 4*u^2*v^2) = -64*u^2*v^2*(u^2-v^2)^2!!
        # OH!! WAIT A SECOND!!
        # For E2: A^2 - 4*B = (16*u^2*v^2)^2 - 4*(4*S*u*v)^2 = -64*u^2*v^2*(u^4 + v^4 + 2u^2v^2 - 4u^2v^2) = -64*u^2*v^2*(u^2 - v^2)^2!!
        # Check E_hat for E2(6,1): Ah = 2*16*36 = 1152, Bh = -64*36*35^2 = -(2^6 * 3^2 * 5^2 * 7^2)!
        # Note Bh is NEGATIVE so E_hat has THREE real roots?! Wait: Ah^2 - 4*Bh = 4*A^2 - 4*A^2 + 16*B = 16*B = (4*4*S*u*v)^2 = SQUARE!!
        # SO E_hat ALWAYS HAS FULL 2-TORSION OVER Q!!
        # E_hat(E1): Y^2 = X*(X - 8*S*u*v)*(X + 8*S*u*v) !!
        # E_hat(E2): Y^2 = X*(X^2 + 32*u^2*v^2*X - 64*u^2*v^2*(u^2-v^2)^2) -> disc = 64^2*S^2*u^2*v^2 -> roots = -16*u^2*v^2 ± 16*u*v*S? Wait:
        r_disc = math.isqrt(Ah * Ah - 4 * Bh)
        assert r_disc * r_disc == Ah * Ah - 4 * Bh
        rt1 = (-Ah + r_disc) // 2
        rt2 = (-Ah - r_disc) // 2
        print(f"  {name}_hat/Q: Y^2 = X*(X - {rt1})*(X - {rt2})  [FULL 2-TORSION OVER Q!]")
        # Run 3-center 2-isogeny descent OVER Q on E_hat!!
        from genus5_decomposition import two_isogeny_descent
        centers = [
            ("0",   -rt1, -rt2),
            ("rt1",  rt1, rt1 - rt2),
            ("rt2",  rt2, rt2 - rt1),
        ]
        ubs = []
        for cn, s1, s2 in centers:
            d = two_isogeny_descent(s1 + s2, s1 * s2, f"{name}_hat@{cn}")
            ubs.append(d["rank_ub"])
        print(f"    3-center Q 2-isogeny UBs on {name}_hat: {ubs} => rank_Q({name}) <= {min(ubs)}!!")


verify_EC_ED_symbolically()
test_hat_curves_rank()

FIBERS = [
    (4, 1, 17),
    (5, 1, 26),
    (5, 2, 29),
    (5, 3, 34),
    (6, 1, 37),
]

print("\n" + "=" * 82)
print("NEW INDEPENDENT GAUSSIAN COVERS E_C^(delta2) AND E_D^(delta1) OVER Q(i)!")
print("=" * 82)
for u, v, d in FIBERS:
    S = u * u + v * v
    alpha = (u, v)
    alpha_bar = (u, -v)
    def L1(x): return gmul(alpha, (x, 4 * u * v))
    def L2(x): return gsub(gmul(alpha, (x, 0)), gmul((0, 4 * u * v), alpha_bar))

    d1_u, d1_v = sqfree_gauss(L1(4 * u * u)), sqfree_gauss(L1(4 * v * v))
    d2_u, d2_v = sqfree_gauss(L2(4 * u * u)), sqfree_gauss(L2(4 * v * v))
    print(f"\nFIBER ({u}, {v}) [d = {d}]: delta1 in {{{d1_u}, {d1_v}}}, delta2 in {{{d2_u}, {d2_v}}}")
    for tag, d2 in [("2u", d2_u), ("2v", d2_v)]:
        r1C, r2C = build_EC_ED_roots(u, v, d2, "C")
        resC = three_center_isogeny_ub_Qi(r1C, r2C, f"EC({d2})")
        print(f"  E_C^(d2={tag}={str(d2):9s}): 3-isog={resC['ubs']} |joint|={resC['joint_size']:2d} => min_ub={resC['min_isog_ub']}, full2={resC['full2_ub']}")
    for tag, d1 in [("2u", d1_u), ("2v", d1_v)]:
        r1D, r2D = build_EC_ED_roots(u, v, d1, "D")
        resD = three_center_isogeny_ub_Qi(r1D, r2D, f"ED({d1})")
        print(f"  E_D^(d1={tag}={str(d1):9s}): 3-isog={resD['ubs']} |joint|={resD['joint_size']:2d} => min_ub={resD['min_isog_ub']}, full2={resD['full2_ub']}")
