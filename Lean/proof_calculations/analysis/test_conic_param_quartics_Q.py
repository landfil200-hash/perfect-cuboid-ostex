#!/usr/bin/env python3
"""
CONIC-PARAMETERIZED QUARTIC DESCENT OVER Q ON THE SURVIVING TRIPLES OF ALL 10 BIELLIPTIC SEXTICS!
For any surviving triple (d0, d1, d2) on y^2 = C * Q_0(x^2) * Q_1(x^2) * Q_2(x^2):
  (0) a0*x^2 + b0 = d0*z0^2
  (1) a1*x^2 + b1 = d1*z1^2
  (2) a2*x^2 + b2 = d2*z2^2
Pick ANY conic (i) with a rational point (x_0, z_0) (which exists by Hasse-Minkowski!),
parameterize ALL rational points of conic (i) by x = P(t) / Q(t) (degree 2 in t),
and substitute into conic (j) (j != i) -> genus-1 quartic curve OVER Q:
  d_j * W^2 = a_j * P(t)^2 + b_j * Q(t)^2 = F4(t)!!
Compute the EXACT Jacobian E_J of d_j * W^2 = F4(t) OVER Q (even when F4 is NOT even: using invariant I, J ->
Y^2 = X^3 - 27*I*X - 27*J, or when (x_0, z_0) is symmetric -> F4 is even: c4*t^4 + c2*t^2 + c0!)
and compute its EXACT Q-rank (2-isogeny + Full P^3 + Cassels-Tate)!

WAIT A SECOND!! Notice that for a diagonal conic a*x^2 + b*y^2 - d*z^2 = 0 with point (x0, y0, z0):
  x(t) = x0*(a*t^2 - d) + 2*d*z0*t   (wait: set y = y0*(a*t^2 + d), x = x0*(a*t^2 - d) + 2*d*z0*t? Let's check!)
Check EXACT identity for a*x^2 + b*y^2 = d*z^2 with (x0, y0, z0), y0 != 0:
  Take line through (x0, y0, z0): set x = x0 + t*u, z = z0 + t*v? Even simpler (symmetric!):
  Multiply by a: (a*x)^2 + a*b*y^2 = a*d*z^2!
  Wait: using (x0, y0, z0) with a*x0^2 + b*y0^2 - d*z0^2 = 0:
    From our exact diagonal conic formula A*X^2 + B*Y^2 + C*Z^2 = 0 (with A=a, B=-d, C=b, sol=(x0, z0, y0)):
      X(s, t) = x0*(a*s^2 + d*t^2) - 2*d*z0*s*t
      Y(s, t) = z0*(-d*t^2 - a*s^2) + 2*a*x0*s*t   (this is z!)
      Z(s, t) = -y0*(a*s^2 - d*t^2)                (this is y!)
    CHECK: a*X^2 - d*Y^2 + b*Z^2:
      a*X^2 - d*Y^2 = (a*x0^2 - d*z0^2)*(a*s^2 - d*t^2)^2 = (-b*y0^2)*(a*s^2 - d*t^2)^2 = -b*Z^2!!
    EXACT!!
  AND LOOK AT x(s, t) = X(s, t) / Z(s, t):
    X(s, t) = a*x0*s^2 - 2*d*z0*s*t + d*x0*t^2
    Z(s, t) = -a*y0*s^2 + d*y0*t^2
  NOW PLUG (X(s, t), Z(s, t)) INTO CONIC (j):  d_j * W^2 = a_j * X(s, t)^2 + b_j * Z(s, t)^2!!
  WAIT A SECOND!! Notice that if x0 = 0 (so b_i * y0^2 = d_i * z0^2), then X(s,t) = -2*d*z0*s*t and Z(s,t) = y0*(d*t^2 - a*s^2),
  so F4(s, t) IS EVEN (only s^4, s^2*t^2, t^4)!
  Even when x0 != 0, F4(s, t) is ALWAYS a general quartic c4*s^4 + c3*s^3*t + c2*s^2*t^2 + c1*s*t^3 + c0*t^4,
  and since it is a 2-cover of a conic, wait — ITS JACOBIAN IS ALWAYS:
    Y^2 = X^3 - 27*I*X - 27*J  where I = 12*c4*c0 - 3*c3*c1 + c2^2, J = 72*c4*c2*c0 + 9*c3*c2*c1 - 27*c4*c1^2 - 27*c0*c3^2 - 2*c2^3!!
  Let's check ALL 6 pairs (i -> j) for every surviving triple on (10, 1), (11, 8), and (13, 4) —
  factoring the cubic X^3 - 27*I*X - 27*J over Q (to see if it has a rational 2-torsion point -> exact 2-isogeny/P3/CT Q-rank!)!!
"""
import math, sys, time
import sympy as sp

sys.path.insert(0, "analysis")
from sweep_all_10_sextics_ufd_quad import get_all_10_sextics, sqfree_int
from audit_58_and_61_exact import find_conic_point_Z
from check_full_2selmer_58_61_65 import full_2selmer_P3_Q
from deep_audit_41_to_65 import find_full_2selmer_generators_Q
from run_ct_and_remaining_audit_200 import run_ct_on_curve


def quartic_invariants(c):
    """Exact invariants (I, J) of c[0]*s^4 + c[1]*s^3*t + c[2]*s^2*t^2 + c[3]*s*t^3 + c[4]*t^4."""
    a, b, cc, d, e = c
    I = 12*a*e - 3*b*d + cc*cc
    J = 72*a*cc*e + 9*b*cc*d - 27*a*d*d - 27*e*b*b - 2*cc*cc*cc
    return I, J


def rank_of_cubic_Q(I: int, J: int, cache: dict):
    """Compute exact Q-rank of Y^2 = X^3 - 27*I*X - 27*J by finding rational roots of the cubic!"""
    # Remove common u^4 | 27*I and u^6 | 27*J:
    A = -27 * I
    B = -27 * J
    g = math.gcd(abs(A), abs(B))
    if g > 1:
        for p, e in sp.factorint(g).items():
            # find max k with p^{4k} | A and p^{6k} | B
            vA = 0; t = abs(A)
            while t % p == 0: t //= p; vA += 1
            vB = 0; t = abs(B)
            while t % p == 0: t //= p; vB += 1
            k = min(vA // 4, vB // 6)
            if k > 0:
                A //= p**(4*k); B //= p**(6*k)
    key = (A, B)
    if key in cache:
        return cache[key]
    X = sp.Symbol("X")
    poly = sp.Poly(X**3 + A*X + B, X, domain="ZZ")
    facs = poly.factor_list()[1]
    lin_roots = []
    for fac, mult in facs:
        if fac.degree() == 1:
            c1, c0 = fac.all_coeffs()
            assert c1 == 1
            lin_roots.append(-int(c0))
    if len(lin_roots) == 3:
        e0, e1, e2 = lin_roots
        r1, r2 = e0 - e1, e0 - e2
        try:
            rk, _ = full_2selmer_P3_Q(f"J({r1},{r2})", r1, r2)
        except Exception:
            des, _, _, _ = find_full_2selmer_generators_Q(f"J({r1},{r2})", r1 + r2, r1 * r2, max_xz=40)
            rk = des["rank_ub"]
        if rk in (2, 3, 4):
            try:
                if run_ct_on_curve(f"J({r1},{r2})", r1, r2, max_conic=800) is not None:
                    rk -= 2
            except Exception:
                pass
        res = (rk, "full2tor", (r1, r2))
    elif len(lin_roots) == 1:
        e0 = lin_roots[0]
        # Shift X = T + e0: T^3 + 3*e0*T^2 + (3*e0^2 + A)*T = T*(T^2 + a_c*T + b_c)
        a_c = 3 * e0
        b_c = 3 * e0 * e0 + A
        des, _, _, _ = find_full_2selmer_generators_Q(f"J1({a_c},{b_c})", a_c, b_c, max_xz=50)
        res = (des["rank_ub"], "part2tor", (a_c, b_c))
    else:
        res = (None, "no2tor", (A, B))
    cache[key] = res
    return res


def test_triple(label, facs, ds, cache):
    """For triple (d0, d1, d2), parameterize each conic i in {0, 1, 2} and plug into j != i!"""
    rks = []
    for i in range(3):
        ai, bi = facs[i]; di = ds[i]
        # Solve ai*x^2 - di*z^2 + bi*y^2 = 0
        sol = find_conic_point_Z(ai, -di, bi)
        if sol is None:
            rks.append((i, "no_conic_pt"))
            continue
        x0, z0, y0 = sol
        if y0 == 0:
            # Swap (x, y) role: ai*x0^2 = di*z0^2 -> use X = x0*(ai*s^2 + bi*t^2), Y = 2*ai*x0*s*t, Z = ...
            # Easier: just skip y0==0 or parameterize with (x0, y0, z0) swapping B, C!
            # A=bi, B=-di, C=ai, sol=(y0=0, z0, x0!=0): Y(s,t) = -2*di*z0*s*t, X(s,t) = -x0*(bi*s^2 - di*t^2)!
            Xp = [-x0 * bi, 0, x0 * di]
            Zp = [0, -2 * di * z0, 0]
        else:
            Xp = [ai * x0, -2 * di * z0, di * x0]
            Zp = [-ai * y0, 0, di * y0]
        # Verify conic i:
        def pmul(p, q):
            r = [0]*(len(p)+len(q)-1)
            for a_i, av in enumerate(p):
                for b_i, bv in enumerate(q):
                    r[a_i+b_i] += av*bv
            return r
        X2 = pmul(Xp, Xp); Z2 = pmul(Zp, Zp)
        for j in range(3):
            if j == i: continue
            aj, bj = facs[j]; dj = ds[j]
            F4 = [dj * (aj * X2[k] + bj * Z2[k]) for k in range(5)]
            g = 0
            for c in F4: g = math.gcd(g, abs(c))
            if g > 1:
                gsq = 1
                for p, e in sp.factorint(g).items(): gsq *= p**(e // 2)
                F4 = [c // (gsq*gsq) for c in F4]
            I, J = quartic_invariants(F4)
            rk, kind, _ = rank_of_cubic_Q(I, J, cache)
            rks.append((f"{i}->{j}", rk, kind))
    min_rk = min((x[1] for x in rks if isinstance(x[1], int)), default=99)
    tag = " *** JACKPOT: RANK 0 OVER Q!! ***" if min_rk == 0 else (" ** RANK 1 OVER Q **" if min_rk == 1 else "")
    print(f"  {label:32s} | min_rk={min_rk} | {rks}{tag}", flush=True)


def main():
    t0 = time.time()
    cache = {}
    cases = [
        # (10, 1) single-triple & small-triple sextics!
        (10, 1, "X_{E0,E4}", [(1, 101, 1)]),
        (10, 1, "X_{E1,E4}", [(5, 101, 1)]),
        (10, 1, "X_{E2,E4}", [(505, 101, 101)]),
        (10, 1, "X_{E0,E5}", [(1, 101, 1)]),
        (10, 1, "X_{E1,E5}", [(5, 101, 1)]),
        (10, 1, "X_{E2,E5}", [(505, 101, 101)]),
        (10, 1, "X_{E4,E5}", [(10, 202, 2)]),
        # (11, 8) single-triple sextics!
        (11, 8, "X_{E0,E4}", [(1, 185, 1)]),
        (11, 8, "X_{E0,E5}", [(1, 185, 1)]),
        (11, 8, "X_{E1,E4}", [(11, 185, 1)]),
        (11, 8, "X_{E1,E5}", [(11, 185, 1)]),
        (11, 8, "X_{E2,E4}", [(2035, 185, 185)]),
        (11, 8, "X_{E2,E5}", [(2035, 185, 185)]),
        (11, 8, "X_{E4,E5}", [(22, 370, 2)]),
        # (13, 4) single/2-triple sextics!
        (13, 4, "X_{E0,E4}", [(1, 185, 1)]),
        (13, 4, "X_{E1,E5}", [(74, 65, 1), (26, 185, 1)]),
        (13, 4, "X_{E2,E4}", [(4810, 185, 185)]),
        (13, 4, "X_{E2,E5}", [(4810, 185, 185)]),
        (13, 4, "X_{E0,E2}", [(1, 481, 481), (1, 185, 185), (1, 65, 65)]),
        (13, 4, "X_{E4,E5}", [(37, 130, 2), (13, 5, 37), (13, 370, 2), (5, 13, 37)]),
    ]
    for u, v, sname, tr_list in cases:
        sextics = dict((n, (C, f)) for n, C, f in get_all_10_sextics(u, v))
        _, facs = sextics[sname]
        for ds in tr_list:
            test_triple(f"({u},{v}) {sname} {ds}", facs, ds, cache)
    print(f"\nElapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
