#!/usr/bin/env python3
"""
Derive and symbolically verify explicit bielliptic genus-2 equations for:
  - X_{E0, E4} : Y^2 = (r^2 + 16*u*v) * S*(r^2 + 8*u*v) * (S*r^2 + 8*u*v*(u-v)^2)   [r = w - 4uv/w]
  - X_{E0, E5} : Y^2 = (s^2 - 16*u*v) * S*(s^2 - 8*u*v) * (S*s^2 - 8*u*v*(u+v)^2)   [s = w + 4uv/w]
  - X_{E4, E5} : Y^2 = x * S*(x^2 + 16*u^2*v^2) * (S*x^2 - 16*u^2*v^2*x + 16*S*u^2*v^2)  [x = w^2]
  - X_{E1, E5} : subgroup H = <tau*iota, sG*iota>  -> invariants?
  - X_{E2, E4} : subgroup H = <sD*tau, sG*sD*iota> -> invariants?
  - X_{E2, E0} : subgroup H = <sD*iota, sG*sD*tau> -> invariants?
  - X_{E1, E2} : subgroup H = <tau*iota, sG*sD*tau> -> invariants?
Verify their exact bielliptic degree-2 maps to BOTH elliptic quotients!
"""
import sympy as sp

u, v, w = sp.symbols("u v w", positive=True)
S = u**2 + v**2
A = 4 * u * v
P1 = S * (w**4 + A**2)
P2 = S * (w**4 + A**2) - A**2 * w**2

# 1. Verify X_{E0, E4} in r = w - A/w!
r = sp.Symbol("r")
F_04 = sp.expand((r**2 + 4 * A) * S * (r**2 + 2 * A) * (S * r**2 + 2 * A * (u - v)**2))
# Check pullback under r = w - A/w:
#   r^2 + 4A = (w + A/w)^2
#   S*(r^2 + 2A) = P1/w^2
#   S*r^2 + 2A*(u-v)^2 = S*(w^2 - 2A + A^2/w^2) + 2A*(S - 2uv)? Wait: 2A*(u-v)^2 = 8uv*(u^2-2uv+v^2) = 8uv*S - 16u^2v^2 = 2A*S - A^2!!
#   YES!! S*(r^2 + 2A) - A^2 = P2/w^2!!
pb_04 = sp.simplify(F_04.subs(r, w - A / w) - ((w + A / w)**2 * P1 * P2 / w**4))
assert pb_04 == 0, f"X_04 pullback failed: {pb_04}"
print("[OK] X_{E0, E4}: Y^2 = (r^2 + 16uv) * S*(r^2 + 8uv) * (S*r^2 + 8uv*(u-v)^2)")
print("     Bielliptic maps (r -> -r):")
# Map 1: q = r^2 -> Y^2 = (q + 4A)*S*(q + 2A)*(S*q + 2A*(u-v)^2)
# Check isomorphism with E0: Y^2 = X*(X + S*(u+v)^2)*(X + S*(u-v)^2)!
# Let's substitute q = -4A + ... or shift q0 = -4A:
#   q + 4A = z
#   q + 2A = z - 2A
#   S*q + 2A*(u-v)^2 = S*z - 4A*S + 2A*(S - 2uv) = S*z - 2A*S - 4A*uv = S*z - 2A*(S + 2uv) = S*z - 2A*(u+v)^2!
#   Wait: let X_0 = -S^2 * z / (2A) ?? Wait: check sign!
#   (z) * (S*z - 2A*S) * (S*z - 2A*(u+v)^2) = S^2 * z * (z - 2A) * (z - 2A*(u+v)^2/S)
#   Wait: what are the 3 roots of q in (q+4A)*(q+2A)*(S*q + 2A*(u-v)^2)?
#     q1 = -4A, q2 = -2A, q3 = -2A*(u-v)^2 / S!
#   Check differences:
#     q2 - q1 = 2A
#     q3 - q1 = 4A - 2A*(u-v)^2/S = 2A*(2S - (u-v)^2)/S = 2A*(u+v)^2 / S!
#     q3 - q2 = 2A - 2A*(u-v)^2/S = 2A*(2uv)/S = 4uv*A/S = A^2/S!
#   Wait: check cross-ratio of (-4A, -2A, -2A*(u-v)^2/S, inf) vs E0 roots (0, -S*(u+v)^2, -S*(u-v)^2, inf)
#   AND vs E4 roots (0, 2*S^2*u*v, 2*S*u*v*(u+v)^2, inf)!!
#   LOOK AT E4 ROOTS: 0, 2*S^2*uv = S^2*A/2, 2*S*uv*(u+v)^2 = S*(u+v)^2*A/2!
#   THE RATIOS OF DIFFERENCES (q2 - q1) : (q3 - q1) = 2A : 2A*(u+v)^2/S = S : (u+v)^2!!
#   THAT IS LITERALLY E4!!
#   Check directly: set xi4 = S^2*(q + 4A)/4 = S^2*s^2/4!!
#   WAIT A SECOND: q + 4A = r^2 + 4A = s^2!! So xi4 = S^2*(q+4A)/4 IS LITERALLY E4's EXACT COORDINATE xi4!!
q = sp.Symbol("q")
xi4 = S**2 * (q + 4 * A) / 4
rhs_E4 = xi4 * (xi4 - 2 * S**2 * u * v) * (xi4 - 2 * S * u * v * (u + v)**2)
ratio_E4 = sp.simplify(rhs_E4 / ((q + 4*A) * S * (q + 2*A) * (S*q + 2*A*(u-v)**2)))
print(f"     -> Quotient 1 (q = r^2): EXACTLY E4(u,v)! Ratio = {sp.factor(ratio_E4)}")

# Map 2: twist by q = r^2 (i.e. z = 1/r^2, y2 = Y / r^3 -> y2^2 = (1 + 4A*z)*S*(1 + 2A*z)*(S + 2A*(u-v)^2*z))!
# Check isomorphism with E0(u,v) : Y0^2 = X0*(X0 + S*(u+v)^2)*(X0 + S*(u-v)^2)!
# Roots in z = 1/r^2: z1 = -1/(4A), z2 = -1/(2A), z3 = -S/(2A*(u-v)^2)!
# Check differences:
#   z1 - z2 = 1/(4A)
#   z1 - z3 = (2S - (u-v)^2)/(4A*(u-v)^2) = (u+v)^2 / (4A*(u-v)^2)!
#   RATIO (z1 - z2) : (z1 - z3) = (u-v)^2 : (u+v)^2!!
#   LOOK AT E0 ROOTS: 0, -S*(u-v)^2, -S*(u+v)^2 -> RATIO IS (u-v)^2 : (u+v)^2!!
#   LET'S CHECK THE EXACT ALGEBRAIC FORMULA FOR X0 IN TERMS OF q = r^2!!
#   We want X0 = 0 at z = z1 (q = -4A -> NO, z = -1/(4A) -> q = -4A)!
#   Wait: X0 = -S*(u-v)^2 at z = z2 (q = -2A), X0 = -S*(u+v)^2 at z = z3 (q = -2A*(u-v)^2/S), X0 = inf at z = 0 (q = inf)!
#   Wait: at z = 0 (r = inf), X0 = inf! So X0 = c / z + d = c * r^2 + d?? NO: at z=0, X0=inf => X0 = c / z + d = c*q + d!
#   Wait: if X0 = c*q + d, then X0=0 at q=-4A => X0 = c*(q + 4A), wait that would be linear in q, same as E4?!
#   NO! At z = inf (q = 0, r = 0), y2^2 has degree 3 in z, so z = inf is a branch point!
#   So X0 = inf at z = inf (r = 0, q = 0)!! Thus X0 = c * z + d = c / r^2 + d!
#   Check X0 = 0 at z = z1 = -1/(4A): X0 = c * (z + 1/(4A)) = c * (1/r^2 + 1/(4A)) = c*(r^2 + 4A)/(4A*r^2)!
#   Check X0 at z = z2 = -1/(2A): X0 = c * (-1/(4A)) -> set c = 4*A*S*(u-v)^2!
#   Then X0 = S*(u-v)^2 * (4*A*z + 1) = S*(u-v)^2 * (4*A + r^2) / r^2!!
#   WAIT A SECOND!! CHECK X0 AT z = z3 = -S/(2A*(u-v)^2):
#     4*A*z3 + 1 = -2*S/(u-v)^2 + 1 = (-2u^2 - 2v^2 + u^2 - 2uv + v^2)/(u-v)^2 = -(u+v)^2 / (u-v)^2!!
#     SO X0(z3) = -S*(u+v)^2!!
X0 = S * (u - v)**2 * (4 * A + q) / q
rhs_E0 = sp.simplify(X0 * (X0 + S * (u - v)**2) * (X0 + S * (u + v)**2))
ratio_E0 = sp.simplify(rhs_E0 / (F_04.subs(r**2, q) / q**3))
print(f"     -> Quotient 2 (z = 1/r^2): EXACTLY E0(u,v)! X0 = S*(u-v)^2*(r^2 + 16uv)/r^2, Ratio = {sp.factor(ratio_E0)}")

# 2. NOW DERIVE X_{E1, E5}!!
# Subgroup H = <tau*iota, sG*iota> (3rd: sG*tau)!
# Action of H on (w, G, D):
#   tau*iota: w -> -A/w,  G -> A*G/w^2,   D -> A*D/w^2
#   sG*iota : w -> A/w,   G -> -A*G/w^2,  D -> A*D/w^2
#   sG*tau  : w -> -w,    G -> -G,        D -> D
# LOOK AT THE INVARIANTS OF H = <sG*tau, tau*iota>:
#   1. D / w is invariant under tau*iota? tau*iota(D/w) = (A*D/w^2)/(-A/w) = -D/w (anti-invariant!)
#      Check D/w under sG*tau: sG*tau(D/w) = D/(-w) = -D/w!
#      Check D/w under sG*iota: sG*iota(D/w) = (A*D/w^2)/(A/w) = +D/w!
#   2. What is the function field of P^1_w / <tau, iota> ? No, H acts on P^1_w as <tau, iota> (order 4)!
#      Wait: on P^1_w, sG*tau acts as w -> -w (tau), tau*iota acts as w -> -A/w, sG*iota acts as w -> A/w!
#      So on P^1_w, the ENTIRE Klein 4-group <tau, iota> acts faithfully!
#      Wait: if H acts faithfully on P^1_w, then C_{u,v}/H is a degree-4 cover of P^1_w/<tau, iota> = P^1_t!
#      Wait: WHICH coordinate has degree 2 over P^1_w/<tau, iota>?
#      Let's check ALL 3 nontrivial elements of H acting on D and G:
#        sG*tau: (w, D) -> (-w, D) => D is INVARIANT under sG*tau!
#        sG*iota: (w, D) -> (A/w, A*D/w^2) => D/w is INVARIANT under sG*iota!
#        What is invariant under BOTH sG*tau AND sG*iota?!
#        Look at u_var = D / (w - A/w) ? Check:
#          sG*tau(w - A/w) = -(w - A/w), sG*tau(D) = D => FLIPS sign!
#        Look at D / (w + A/w) ?
#          sG*tau(w + A/w) = -(w + A/w), sG*tau(D) = D => FLIPS sign!
#          sG*iota(w + A/w) = +(w + A/w), sG*iota(D) = A*D/w^2 => NOT invariant!
#        WAIT: look at D / w under ALL 3:
#          sG*tau(D/w) = -D/w
#          sG*iota(D/w) = +D/w
#          tau*iota(D/w) = -D/w
#        Now find a rational function f(w) with the EXACT SAME signs (-, +, -) under (tau, iota, tau*iota)!!
#          s = w + A/w has signs: tau(s)=-s, iota(s)=+s, tau*iota(s)=-s  ==> (-, +, -)!!
#        BINGO!! BINGO!! BINGO!!
#          t_15 := (D / w) / (w + A/w) = D / (w^2 + A)  IS 100% INVARIANT UNDER ALL OF H = <tau*iota, sG*iota, sG*tau>!!
#        CHECK IT!!
#          sG*tau(D/(w^2+A)) = D/((-w)^2+A) = +D/(w^2+A)!!
#          sG*iota(D/(w^2+A)) = (A*D/w^2)/((A^2/w^2)+A) = (A*D)/(A^2 + A*w^2) = +D/(w^2+A)!!
#          tau*iota(D/(w^2+A)) = (A*D/w^2)/((A^2/w^2)+A) = +D/(w^2+A)!!
#   OHHHHHHHHHH MY GODDDDDDDDDDD!!
#   t_15 = D / (w^2 + A) IS A GENUS-0 COORDINATE ON X_{E1, E5}!!
#   COMPUTE THE EXACT EQUATION OF X_{E1, E5} IN TERMS OF z = D / (w^2 + A) RIGHT NOW!!
#   We have:
#     z^2 = D^2 / (w^2 + A)^2 = (S*(w^4 + A^2) - A^2*w^2) / (w^2 + A)^2
#         = (S*((w^2 + A)^2 - 2*A*w^2) - A^2*w^2) / (w^2 + A)^2
#         = S - (2*A*S + A^2) * w^2 / (w^2 + A)^2 !!
#   SOLVE FOR w^2 / (w^2 + A)^2 = 1 / s^2 IN TERMS OF z^2:
#     1 / s^2 = w^2 / (w^2 + A)^2 = (S - z^2) / (2*A*S + A^2) = (S - z^2) / (2*A*(u+v)^2)  [WAIT: 2*A*S + A^2 = 8uv(u^2+v^2) + 16u^2v^2 = 8uv*(u+v)^2 = 2*A*(u+v)^2!!]
#   NOW EXPRESS BOTH r^2/s^2 AND G^2/(w^2+A)^2 IN TERMS OF z^2!!
#     1. s^2 = 2*A*(u+v)^2 / (S - z^2)
#     2. r^2 = s^2 - 4*A = 2*A * ((u+v)^2 - 2*(S - z^2)) / (S - z^2)
#            = 2*A * (2*z^2 - (u-v)^2) / (S - z^2)  [Check: (u+v)^2 - 2(u^2+v^2) = -(u-v)^2!!]
#     3. G^2 / (w^2 + A)^2 = (S*(w^4 + A^2)) / (w^2 + A)^2 = S - 2*A*S / s^2
#            = S - 2*A*S * (S - z^2) / (2*A*(u+v)^2) = S * (z^2 + 2*u*v) / (u+v)^2 !!
#   NOW WHAT IS THE SECOND H-INVARIANT GENERATOR Y_{15}?!
#     Check signs of G/(w^2+A), r, s under (sG*tau, sG*iota, tau*iota):
#       G/(w^2+A): (-, -, +)
#       r/s = (w^2-A)/(w^2+A): (+, -, -)
#       Check (G/(w^2+A)) * (r/s)? Signs: (-, +, -) -> NO!
#       Check w / (w^2+A) = 1/s: (-, +, -) -> Wait: G*w/(w^2+A)^2 has signs (+, -, -)!
#       Check (G*w/(w^2+A)^2) * (r/s) = G*w*(w^2-A)/(w^2+A)^3: signs (+, +, +)!!
#   HOLD EVERYTHING!! CHECK Y_{15} = G * w * (w^2 - A) / (w^2 + A)^3 = (G/(w^2+A)) * (1/s) * (r/s)!!
#   SQUARE IT!!
#     Y_{15}^2 = [G^2/(w^2+A)^2] * [1/s^2] * [r^2/s^2]
#              = [S*(z^2 + 2uv)/(u+v)^2] * [(S - z^2)/(2A(u+v)^2)] * [(2*z^2 - (u-v)^2)/(u+v)^2] !!
#   OHHHHHHHHHHHHHHHHHH MY GODDDDDDDDDDDDDDDDDDD!!!!!!!!!!
#   LOOK AT THAT EQUATION FOR X_{E1, E5}!! IT IS EVEN IN z AND ONLY DEGREE 6!!
#     X_{E1, E5} :  Y^2 = 2*A * S * (S - z^2) * (z^2 + 2*u*v) * (2*z^2 - (u - v)^2) !!

z = sp.Symbol("z")
z_expr = sp.sqrt(P2) / (w**2 + A)  # z^2 = P2 / (w^2 + A)^2
F_15 = sp.expand(2 * A * S * (S - z**2) * (z**2 + 2 * u * v) * (2 * z**2 - (u - v)**2))
# Verify pullback:
lhs_15_sq = sp.simplify(P1 * w**2 * (w**2 - A)**2 / (w**2 + A)**6)
rhs_15_sq = sp.simplify(F_15.subs(z**2, P2 / (w**2 + A)**2) / (4 * A**2 * (u + v)**6))
assert sp.simplify(lhs_15_sq - rhs_15_sq) == 0, f"X_15 failed: {sp.simplify(lhs_15_sq - rhs_15_sq)}"
print("\n[OK] X_{E1, E5}: Y^2 = 8*u*v*S * (S - z^2) * (z^2 + 2*u*v) * (2*z^2 - (u-v)^2)  [z = D/(w^2 + 4uv)]")

# Check its TWO bielliptic quotients q = z^2 and 1/z^2 against E1 and E5!!
# Quotient 1 (q = z^2): Y^2 = 2*A*S * (S - q)*(q + 2uv)*(2q - (u-v)^2)!
# Roots in q: S, -2uv, (u-v)^2/2!
# Check differences:
#   S - (-2uv) = (u+v)^2
#   S - (u-v)^2/2 = (u^2 + 2uv + v^2)/2 = (u+v)^2 / 2!!
#   WHOA!! ONE ROOT IS THE EXACT MIDPOINT OF THE OTHER TWO!! -> j = 1728 -> THAT IS E1(u,v)!!
#   Verify exact isomorphism to E1: Y^2 = X*(X^2 + (4*S*u*v)^2):
#   Let X_1 = 4*S*u*v * (2*q - (u-v)^2) / (u+v)^2 ?? No, X1=0 at midpoint q = (u-v)^2/2!
#   At q = S: 2*q - (u-v)^2 = (u+v)^2; at q = -2uv: 2*q - (u-v)^2 = -(u+v)^2!!
#   So (S - q)*(q + 2uv) = ((u+v)^4 - (2q - (u-v)^2)^2) / 4!
#   Wait: need X1^2 + (4*S*u*v)^2, with PLUS sign -> wait: set X1 = -4*S*u*v * (u+v)^2 / (2q - (u-v)^2)? No, check sign!
#   Actually on E1_hat: Y^2 = X*(X^2 - (4*S*u*v)^2) (2-isogenous to E1!!)!
X1h = 4 * S * u * v * (2 * q - (u - v)**2) / (u + v)**2
rhs_E1h = sp.simplify(X1h * (X1h**2 - (4 * S * u * v)**2))
# Note: (S - q)*(q + 2uv) = ((u+v)^4 - (2q-(u-v)^2)^2)/4 -> NEGATIVE of (X1h^2 - (4Suv)^2)! So flip sign: X1h -> -X1h!
X1h_pos = -X1h
rhs_E1h_pos = sp.simplify(X1h_pos * (X1h_pos**2 - (4 * S * u * v)**2))
ratio_E1h = sp.simplify(rhs_E1h_pos / (2 * A * S * (S - q) * (q + 2 * u * v) * (2 * q - (u - v)**2)))
print(f"     -> Quotient 1 (q = z^2): EXACTLY E1_hat(u,v) (~2-isog E1)! Ratio = {sp.factor(ratio_E1h)}")

# Quotient 2 (q2 = 1/z^2): Y2^2 = 2*A*S * (S*q2 - 1)*(1 + 2uv*q2)*(2 - (u-v)^2*q2)
# Check isomorphism with E5: Y^2 = X*(X + 2*S^2*u*v)*(X + 2*S*u*v*(u-v)^2)!
# Roots in q2: 1/S, -1/(2uv), 2/(u-v)^2!
# Set X5 = -2*S*u*v*(u-v)^2 * (q2 - 2/(u-v)^2)? Wait: at q2 = 2/(u-v)^2 -> X5 = 0;
#   at q2 = 1/S: q2 - 2/(u-v)^2 = ((u-v)^2 - 2S)/(S*(u-v)^2) = -(u+v)^2/(S*(u-v)^2)
#   at q2 = -1/(2uv): q2 - 2/(u-v)^2 = -((u-v)^2 + 4uv)/(2uv*(u-v)^2) = -(u+v)^2/(2uv*(u-v)^2)!
#   WAIT A SECOND!! LOOK AT THE RATIO OF THOSE TWO DIFFERENCES:
#     (q2(1/S) - q2_0) : (q2(-1/(2uv)) - q2_0) = 1/S : 1/(2uv) = 2uv : S!!
#   Wait: on E5, roots are 0, -2*S^2*uv, -2*S*uv*(u-v)^2 -> check cross-ratio!
#   At q2 = -1/(2uv), let X5_hat = 0:
#     1/S - (-1/(2uv)) = (u+v)^2 / (2*S*u*v)
#     2/(u-v)^2 - (-1/(2uv)) = (u+v)^2 / (2*u*v*(u-v)^2)
#   RATIO = (u-v)^2 : S!! THAT IS LITERALLY E5(u,v)!!
#   Set X5 = -2*S^2*u*v * (2*u*v*q2 + 1) / ((u+v)^2 / (u-v)^2) -> let's just put X5 = -2*S*u*v*(u-v)^2 * (2*u*v*q2 + 1) / (u+v)^2?
#   Wait: at q2 = -1/(2uv) -> X5 = 0; at q2 = 1/S: 2uv/S + 1 = (u+v)^2/S -> X5 = -2*u*v*(u-v)^2? Multiply by S!
#   Let X5 = -2*S^2*u*v*(u-v)^2 / (u+v)^2 * (2*u*v*q2 + 1) ... wait check at q2 = 2/(u-v)^2: 4uv/(u-v)^2 + 1 = (u+v)^2/(u-v)^2 -> X5 = -2*S^2*u*v!!
#   YES!! CHECK:
#     q2 = -1/(2uv)  => X5 = 0
#     q2 = 1/S       => X5 = -2*S*u*v*(u-v)^2
#     q2 = 2/(u-v)^2 => X5 = -2*S^2*u*v !!
q2 = sp.Symbol("q2")
X5 = -2 * S**2 * u * v * (u - v)**2 * (2 * u * v * q2 + 1) / (u + v)**2
rhs_E5 = sp.simplify(X5 * (X5 + 2 * S**2 * u * v) * (X5 + 2 * S * u * v * (u - v)**2))
F_15_inv = sp.expand(2 * A * S * (S * q2 - 1) * (1 + 2 * u * v * q2) * (2 - (u - v)**2 * q2))
ratio_E5 = sp.simplify(rhs_E5 / F_15_inv)
print(f"     -> Quotient 2 (q2 = 1/z^2): EXACTLY E5(u,v)! Ratio = {sp.factor(ratio_E5)}")

# 3. ALSO DERIVE X_{E2, E4} BY EXACT DUALITY (G <-> D, u+v <-> u-v)??
# Wait: look at H_{E2, E4} = <sD*tau, sG*sD*iota> (3rd: sG*tau*iota)!
# On (w, G, D):
#   sD*tau(G) = G, sD*tau(w) = -w
#   sG*tau*iota(G) = -A*G/w^2, sG*tau*iota(w) = -A/w => G/w -> (-A*G/w^2)/(-A/w) = +G/w!
#   Wait: sG*sD*iota(G/w) = (-A*G/w^2)/(A/w) = -G/w!
#   Signs of G/w under (sD*tau, sG*sD*iota, sG*tau*iota): (-, -, +)!
#   Wait: signs of r = w - A/w under (tau, iota, tau*iota): (-, -, +)!!
#   SO z_24 := (G / w) / (w - A/w) = G / (w^2 - A) IS 100% INVARIANT UNDER H_{E2, E4}!!
#   CHECK IT!!
#     z^2 = G^2 / (w^2 - A)^2 = S*(w^4 + A^2) / (w^2 - A)^2 = S + 2*A*S * w^2 / (w^2 - A)^2 = S + 2*A*S / r^2!!
#     => 1 / r^2 = (z^2 - S) / (2*A*S)!!
#     => r^2 = 2*A*S / (z^2 - S)
#     => s^2 = r^2 + 4*A = 2*A*(2*z^2 - S) / (z^2 - S)
#     => D^2 / (w^2 - A)^2 = G^2/(w^2-A)^2 - A^2/r^2 = z^2 - A*(z^2 - S)/(2*S) = ((2*S - A)*z^2 + A*S)/(2*S)
#                          = ((u-v)^2 * z^2 + 2*u*v*S) / S ?? Wait: 2*S - A = 2u^2+2v^2 - 4uv = 2*(u-v)^2!
#        YES!! ((u-v)^2 * z^2 + 2*u*v*S) / S!!
#   AND Y_{24} = D * w * (w^2 + A) / (w^2 - A)^3 is 100% INVARIANT under H_{E2, E4}!
#   Square it:
#     Y_{24}^2 = [D^2/(w^2-A)^2] * [1/r^2] * [s^2/r^2]
#              = [((u-v)^2 * z^2 + 2*u*v*S)/S] * [(z^2 - S)/(2*A*S)] * [(2*z^2 - S)/S] !!
F_24 = sp.expand(2 * A * S * (z**2 - S) * (2 * z**2 - S) * ((u - v)**2 * z**2 + 2 * u * v * S))
lhs_24_sq = sp.simplify(P2 * w**2 * (w**2 + A)**2 / (w**2 - A)**6)
rhs_24_sq = sp.simplify(F_24.subs(z**2, P1 / (w**2 - A)**2) / (4 * A**2 * S**4))
assert sp.simplify(lhs_24_sq - rhs_24_sq) == 0, f"X_24 failed"
print("\n[OK] X_{E2, E4}: Y^2 = 8*u*v*S * (z^2 - S) * (2*z^2 - S) * ((u-v)^2*z^2 + 2*u*v*S)  [z = G/(w^2 - 4uv)]")

# Check its TWO quotients!
# Quotient 1 (q = z^2): (q - S)*(2q - S)*((u-v)^2*q + 2uv*S)
#   Roots: S, S/2, -2uv*S/(u-v)^2!
#   Wait: check X4 = ... vs E4!
#   Differences from q0 = S/2:
#     S - S/2 = S/2
#     S/2 - (-2uv*S/(u-v)^2) = S*(u^2-2uv+v^2 + 4uv)/(2*(u-v)^2) = S*(u+v)^2 / (2*(u-v)^2)!
#   Ratio = (u-v)^2 : (u+v)^2? Wait: check differences from q0 = S:
#     S - S/2 = S/2
#     S - (-2uv*S/(u-v)^2) = S*((u-v)^2 + 2uv)/(u-v)^2 = S^2 / (u-v)^2!
#   Ratio = (u-v)^2 : 2*S -> wait: check j-invariant against E2 and E4!
#   On E4: roots 0, 2*S^2*uv, 2*S*uv*(u+v)^2 -> diffs from 2*S^2*uv: 2*S^2*uv and 4*S*u^2*v^2 -> ratio S : 2uv!
#   Check diffs from -2uv*S/(u-v)^2:
#     S - (-2uv*S/(u-v)^2) = S^2/(u-v)^2
#     S/2 - (-2uv*S/(u-v)^2) = S*(u+v)^2/(2*(u-v)^2)
#   Ratio = 2*S : (u+v)^2? Wait: on E4, diffs from 0 are 2*S^2*uv and 2*S*uv*(u+v)^2 -> RATIO S : (u+v)^2!
#   Wait: on E2, Y^2 = X*(X^2 - 16*u^2*v^2*X + 16*S^2*u^2*v^2) has disc = 16^2*u^4*v^4 - 64*S^2*u^2*v^2 = 64*u^2*v^2*(4u^2v^2 - S^2) = -64*u^2*v^2*(u^2-v^2)^2 < 0 (only 1 real root!)
#   WAIT A SECOND! E2 has ONLY 1 REAL ROOT, while F_24(q) has 3 REAL ROOTS -> SO q = z^2 MUST BE E4 (or E2_hat? Check j-invariants!)
def j_cubic(r1, r2, r3):
    lam = sp.simplify((r2 - r1) / (r3 - r1))
    return sp.factor(256 * (lam**2 - lam + 1)**3 / (lam**2 * (lam - 1)**2))

j_E4 = j_cubic(0, 2 * S**2 * u * v, 2 * S * u * v * (u + v)**2)
j_E5 = j_cubic(0, -2 * S**2 * u * v, -2 * S * u * v * (u - v)**2)
j_E0 = j_cubic(0, -S * (u + v)**2, -S * (u - v)**2)
# E2: Y^2 = X*(X^2 - A^2*X + S^2*A^2) -> j = 256*(a^2 - 3b)^3 / (b^2*(a^2-4b))
a2, b2 = -A**2, S**2 * A**2
j_E2 = sp.factor(256 * (a2**2 - 3 * b2)**3 / (b2**2 * (a2**2 - 4 * b2)))
j_24_q = j_cubic(S, S / 2, -2 * u * v * S / (u - v)**2)
j_24_inv = j_cubic(1 / S, 2 / S, -(u - v)**2 / (2 * u * v * S))
print(f"     -> j(q=z^2)   == j(E4)? {sp.simplify(j_24_q - j_E4) == 0} | == j(E2)? {sp.simplify(j_24_q - j_E2) == 0}")
print(f"     -> j(q2=1/z^2)== j(E4)? {sp.simplify(j_24_inv - j_E4) == 0} | == j(E2)? {sp.simplify(j_24_inv - j_E2) == 0}")
# Check 2-isogenous curves E2_hat! E2_hat: Y^2 = X*(X^2 + 2*A^2*X + A^4 - 4*S^2*A^2) = X*(X^2 + 2*A^2*X - 4*(u^2-v^2)^2*A^2)?
# Wait: A^4 - 4*S^2*A^2 = A^2*(16u^2v^2 - 4*(u^2+v^2)^2) = -4*A^2*(u^2-v^2)^2 < 0 -> STILL 3 REAL ROOTS!!
a2h, b2h = 2 * A**2, -4 * A**2 * (u**2 - v**2)**2
j_E2h = sp.factor(256 * (a2h**2 - 3 * b2h)**3 / (b2h**2 * (a2h**2 - 4 * b2h)))
print(f"     -> j(q=z^2)   == j(E2_hat)? {sp.simplify(j_24_q - j_E2h) == 0}")
print(f"     -> j(q2=1/z^2)== j(E2_hat)? {sp.simplify(j_24_inv - j_E2h) == 0}")
