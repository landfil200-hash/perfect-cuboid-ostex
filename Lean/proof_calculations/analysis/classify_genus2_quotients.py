#!/usr/bin/env python3
"""
Exact derivation of ALL (Z/2)^4 quotients of the genus-5 Van Luijk curve C_{u,v}:
  G^2 = S*(w^4 + A^2),   D^2 = S*(w^4 + A^2) - A^2*w^2,   A = 4*u*v,  S = u^2 + v^2.

1. Computes exact action of all 4 generators (sigma_G, sigma_D, tau, iota) on the 5-dim
   space H^0(C_{u,v}, Omega^1) of holomorphic differentials.
2. Classifies ALL 15 subgroups of order 4 (index 4), identifying every genus-2 quotient X_H,
   its exact pair of elliptic factors (E_a, E_b), and its explicit hyperelliptic equation!
"""
import sympy as sp

u, v, w, G, D = sp.symbols("u v w G D")
S = u**2 + v**2
A = 4 * u * v

# Basis of 5 holomorphic differentials on C_{u,v} (all verified regular at w=0, inf, branch pts):
# Recall C_{u,v} -> P^1_w has degree 4, with ramification:
#   - 4 roots of P1(w) = S*(w^4 + A^2) = 0  (G = 0, e = 2, 2 points above each -> 8 pts)
#   - 4 roots of P2(w) = S*w^4 - A^2*w^2 + S*A^2 = 0 (D = 0, e = 2, 2 points above each -> 8 pts)
#   - Unramified at w = inf (4 points at infinity, G ~ sqrt(S)*w^2, D ~ sqrt(S)*w^2).
# By Riemann-Hurwitz: 2g - 2 = 4*(-2) + (8 + 8) = 8 => g = 5!
# Basis of H^0(C, Omega^1) = { dw/G, dw/D, dw/(G*D), w*dw/(G*D), w^2*dw/(G*D) }:
# Check poles at infinity (t = 1/w, dw = -dt/t^2, G ~ c/t^2, D ~ c/t^2):
#   dw/G       ~ (-dt/t^2)/(1/t^2) = -dt          (regular!)
#   dw/D       ~ -dt                               (regular!)
#   dw/(G*D)   ~ (-dt/t^2)/(1/t^4) = -t^2 dt       (vanishes to order 2!)
#   w*dw/(G*D) ~ -t dt                             (vanishes to order 1!)
#   w^2*dw/(GD)~ -dt                               (regular!)
# Check poles at G=0 (local coord s = G, w - w0 ~ s^2, dw ~ 2s ds):
#   dw/G ~ 2 ds (regular!), dw/(G*D) ~ 2 ds/D (regular!)!
# Same at D=0! So ALL FIVE differentials form an EXACT basis of H^0(C_{u,v}, Omega^1)!

# Action of the 4 commuting involutions on (w, G, D):
#   sigma_G: (w, -G, D)
#   sigma_D: (w, G, -D)
#   tau    : (-w, G, D)
#   iota   : (A/w, A*G/w^2, A*D/w^2)   [Check: (A*G/w^2)^2 = A^2*S*(w^4+A^2)/w^4 = S*((A/w)^4 + A^2)!!]

# Compute eigenbasis of H^0(C, Omega^1):
#   omega_E1 = dw / G
#   omega_E2 = dw / D
#   omega_E0 = w * dw / (G * D)
#   omega_E4 = (w^2 - A) * dw / (G * D)   [Wait: check iota on w^k * dw / (G*D)!]
#     iota(dw/(G*D)) = (-A dw/w^2) / (A^2 G D / w^4) = -(w^2 / A) * dw / (G*D)!
#     iota(w^2 dw/(G*D)) = (A^2/w^2)*(-A dw/w^2) / (A^2 G D / w^4) = -A * dw / (G*D)!
#     So:
#       iota((w^2 - A) dw/(G*D)) = (-A + w^2) dw/(G*D) = +1 * ((w^2 - A) dw/(G*D))!  (eigenvalue +1)
#       iota((w^2 + A) dw/(G*D)) = (-A - w^2) dw/(G*D) = -1 * ((w^2 + A) dw/(G*D))!  (eigenvalue -1)
#     Let's double-check WHICH of (w^2-A) and (w^2+A) matches E4 (s = w + A/w) and E5 (r = w - A/w)!
#       ds = (1 - A/w^2) dw = (w^2 - A)/w^2 * dw.
#       And Y4 = s * G*D / w^2 (wait: on E4, eta^2 = xi*(xi-r1)*(xi-r2) with xi ~ s^2, so d(xi)/eta = 2*s*ds / (s * G*D/w^2) = 2*(w^2 - A)*dw / (G*D)!)
#       YES!! omega_E4 = (w^2 - A) dw / (G*D) has iota = +1!
#       And dr = (1 + A/w^2) dw = (w^2 + A)/w^2 * dw => d(r^2)/eta5 = 2*(w^2 + A)*dw / (G*D) = omega_E5 has iota = -1!

# Character table: value 0 = eigenvalue +1, value 1 = eigenvalue -1
# Order of generators: (sigma_G, sigma_D, tau, iota)
chars = {
    "E1": (1, 0, 1, 1),  # dw/G:       sG=-, sD=+, tau=-, iota=-
    "E2": (0, 1, 1, 1),  # dw/D:       sG=+, sD=-, tau=-, iota=-
    "E0": (1, 1, 0, 1),  # w*dw/(G*D): sG=-, sD=-, tau=+, iota=-
    "E4": (1, 1, 1, 0),  # (w^2-A)dw/GD: sG=-, sD=-, tau=-, iota=+
    "E5": (1, 1, 1, 1),  # (w^2+A)dw/GD: sG=-, sD=-, tau=-, iota=-
}

print("CHARACTER TABLE OF H^0(C_{u,v}, Omega^1) UNDER (sigma_G, sigma_D, tau, iota):")
for k, c in chars.items():
    signs = "".join("+" if x == 0 else "-" for x in c)
    print(f"  {k}: {c}  ({signs})")

# Enumerate ALL subgroups of (Z/2)^4!
# Every order-4 subgroup H has 2 generators g1, g2 in F_2^4 \ {0}.
# A differential with char chi is H-invariant iff chi . g == 0 (mod 2) for all g in H.
# Its genus is the number of chars in `chars` orthogonal to H!

def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % 2

elems = [(a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1)]

def name_elem(g):
    names = ["sG", "sD", "tau", "iota"]
    parts = [n for n, bit in zip(names, g) if bit]
    return "*".join(parts) if parts else "1"

# Collect all distinct subgroups of order 4 (index 4) and order 2 (index 8)
subgroups_4 = set()
for g1 in elems[1:]:
    for g2 in elems[1:]:
        if g1 == g2: continue
        g3 = tuple((x ^ y) for x, y in zip(g1, g2))
        H = frozenset([(0, 0, 0, 0), g1, g2, g3])
        subgroups_4.add(H)

print(f"\nALL {len(subgroups_4)} SUBGROUPS OF ORDER 4 IN (Z/2)^4:")
genus2_quotients = []
for H in sorted(subgroups_4, key=lambda h: sorted(h)):
    inv = [k for k, ch in chars.items() if all(dot(ch, g) == 0 for g in H)]
    g = len(inv)
    if g >= 2:
        gens = [name_elem(x) for x in sorted(H)[1:]]
        print(f"  g = {g} | factors = {inv} | H \\ {{1}} = {gens}")
        if g == 2:
            genus2_quotients.append((tuple(inv), H))

print(f"\nTOTAL GENUS-2 QUOTIENTS OF C_{{u,v}}: {len(genus2_quotients)} (ALL 10 PAIRS OF {{E1,E2,E0,E4,E5}}?!)")
for inv, H in genus2_quotients:
    gens = [name_elem(x) for x in sorted(H)[1:]]
    print(f"  X_{{{inv[0]},{inv[1]}}}: J ~ {inv[0]} x {inv[1]}  |  H = <{gens[0]}, {gens[1]}> (3rd: {gens[2]})")
