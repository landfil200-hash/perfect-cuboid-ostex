---
qualia: writeup
---

# Complete Unconditional Closure of the Van Luijk Perfect Cuboid Fibration for $$S \le 300$$, Universal Rank-5 Floor, Global Root-Number Census, and Pure-Core Lean 4 Formalization (v12.0)

**Author:** Max Ostex (Perfect Cuboid Research Program, v12.0, 2026)

## Abstract

A perfect Euler cuboid is a rectangular box with positive integer edges $$(a, b, c)$$, integer face diagonals $$(d_{ab}, d_{ac}, d_{bc})$$, and an integer space diagonal $$g$$. Under the Saunderson–Van Luijk fibration, every primitive perfect cuboid yields a non-degenerate rational point on a genus-5 algebraic curve $$C_{u, v}$$ indexed by a coprime integer pair $$(u, v)$$ with $$u > v \ge 1$$ and sum of squares $$S = u^2 + v^2$$. Earlier stages of this program closed all 48 coprime pairs (46 fundamental non-square fibers and 2 Saunderson-square fibers) in $$S \le 200$$ and 18 of the 23 pairs in $$200 < S \le 300$$, leaving five frontier fibers: $$(12, 11)$$ [$$S = 265$$], $$(13, 9)$$ [$$S = 250$$], $$(14, 9)$$ [$$S = 277$$], $$(13, 10)$$ [$$S = 269$$], and $$(15, 7)$$ [$$S = 274$$].

This paper establishes three main results:

1. **Complete Unconditional Closure for $$S \le 300$$ (71/71 pairs, 68/68 fundamental fibers):** We unconditionally close all five remaining fibers in $$200 < S \le 300$$ [[claim:C-8dc2d9ee9a11]] [[claim:C-67a2ec426a87]]. The closures extend class-number-free real-quadratic 4-root descent to ramified-2 fields $$D \equiv 2 \pmod 4$$ with class numbers up to $$h = 4$$ (closing $$(13, 9)$$ over $$\mathbb{Q}(\sqrt{10})$$, $$h = 2$$, the fourth unconditional breakthrough of the Rank $$10 = 2g$$ barrier, and $$(15, 7)$$ over $$\mathbb{Q}(\sqrt{274})$$, $$h = 4$$, via single-prime inert Chabauty at $$p = 19$$) and combine six-way symplectic Gaussian Cassels–Tate blocks (up to $$5 \to 1$$) with a mod-69 LLL-reduced lattice generator search and an exact complex-conjugation isomorphism to close $$(14, 9)$$ (8/8 cells) and $$(13, 10)$$ (4/4 cells) over $$\mathbb{Q}(i)$$.
2. **Universal Rank Floor and Global Root-Number Census ($$S \to \infty$$):** For every coprime pair $$(u, v)$$ with $$u > v \ge 1$$, we construct five explicit polynomial rational points $$P_k(u, v)$$ on the five elliptic isogeny factors $$E_1, E_2, E_0, E_4, E_5$$ of $$J(C_{u, v})$$ and prove via the Rational Root Theorem and Mazur's Torsion Theorem that none is torsion, yielding $$\operatorname{rank}_{\mathbb{Q}}(J(C_{u, v})) \ge 5 = g$$ universally [[claim:C-150b5dae37c3]]. Classical Chabauty–Coleman is therefore obstructed on every fiber. Across all 233 fundamental fibers with $$S \le 1000$$ (238 coprime pairs including 5 Saunderson squares), exact root-number computation shows that all 32 sign patterns in $$\{\pm 1\}^5$$ occur and that 39/233 (16.74%) unconditionally fail Tier I Quadratic Chabauty by 2-Selmer parity alone: 12/233 (5.15%) have five $$+1$$ root numbers ($$\sum \operatorname{sel}_2 \ge 10 = 2g$$) and 27/233 (11.59%) have four $$+1$$ root numbers ($$\sum \operatorname{sel}_2 \ge 9$$) [[claim:C-13fbe5bc1653]].
3. **Pure-Core Lean 4 v4.37.0 Verification and Computational Horizon:** Module 33 (`Lean/Module33.lean`, 627 lines, 9 axiom-checked theorems) formalizes the five final closures (including direct kernel incidence of the 22-digit LLL-69 generator on $$(13, 10)$$ and its exact conjugation isomorphism), universally quantified ($$\forall u, v \in \mathbb{Z}$$) curve identities for all five polynomial points, the pure-core homogeneous Rational Root obstruction, the bijective 71/71 $$S \le 300$$ ledger, and the 233-fiber $$S \le 1000$$ census. The unified Mathlib-free library now comprises 12 modules, 12,174 lines, and 152 axiom-checked theorems with zero `sorry`, zero `native_decide`, zero warnings, and a passing `lake build` [[claim:C-ad6fb5ee4645]] [[claim:C-87dea40c76c8]]. Together with the Sniper v3.1 C++20/OpenMP campaigns reaching $$\log_{10}(g) = 25.5506$$ ($$g > 3.55 \times 10^{25}$$, zero cuboids) [[claim:C-1d3544d1c1e6]] [[claim:C-c992a381ae36]], this establishes the v12.0 Strict Max Ostex Formula (0 Tier-IV residuals for $$S \le 300$$).

---

## 1. Introduction and the Saunderson–Van Luijk Fibration

Whether the Diophantine system defining a perfect Euler cuboid,

$$
a^2 + b^2 = d_{ab}^2, \qquad a^2 + c^2 = d_{ac}^2, \qquad b^2 + c^2 = d_{bc}^2, \qquad a^2 + b^2 + c^2 = g^2,
$$

admits a solution in positive integers remains open in global generality. Following Saunderson's parametrization of Euler bricks and Van Luijk's fibration, every primitive perfect cuboid determines a non-degenerate rational point on a smooth projective genus-5 curve $$C_{u, v}$$ indexed by coprime integers $$u > v \ge 1$$ with sum of squares $$S = u^2 + v^2$$:

$$
C_{u, v} :\qquad G^2 = S\bigl(w^4 + A^2\bigr), \qquad D^2 = S\bigl(w^4 + A^2\bigr) - A^2 w^2, \qquad A = 4uv.
$$

A rational point on $$C_{u, v}$$ is *degenerate* when it corresponds to a vanishing edge or collapsed diagonal (specifically $$w \in \{0, \infty, \pm 2u, \pm 2v\}$$, or equivalently $$T \in \{\pm S, \pm(u^2 - v^2), \infty\}$$ in the normalized quotient coordinate of $$X_{E_1, E_2}$$). Coprime pairs with square $$S = c^2$$ are called *Saunderson-square fibers*; in $$S \le 300$$ there are exactly three: $$(4, 3)$$ [$$S = 25$$], $$(12, 5)$$ [$$S = 169$$], and $$(15, 8)$$ [$$S = 289$$], all empty of non-degenerate points by the infinite descent formalized in `Module21_SaundersonDescent.lean` and `Module31.lean`. All remaining coprime pairs with square-free core $$D = \operatorname{sqfree}(S) > 1$$ are *fundamental fibers*.

For every pair $$(u, v)$$, the Jacobian $$J(C_{u, v})$$ splits up to $$\mathbb{Q}$$-isogeny into five elliptic curves with full rational 2-torsion:

$$
J(C_{u, v}) \;\sim_{\mathbb{Q}}\; E_1 \times E_2 \times E_0 \times E_4 \times E_5,
$$

inducing a lattice of $$\binom{5}{2} = 10$$ bielliptic genus-2 quotients $$X_{E_i, E_j}(u, v)$$. Because every fiber carries smooth degenerate $$\mathbb{Q}$$-points that lift Hensel-locally to non-degenerate points in every $$\mathbb{Q}_p$$, no unramified Brauer–Manin obstruction can eliminate $$C_{u, v}(\mathbb{Q})$$. Closing individual fibers unconditionally requires arithmetic descent and $$p$$-adic Chabauty arguments on elliptic and genus-2 quotients.

In parallel with fiberwise proofs, our C++20/OpenMP modular sieving engine `sniper_cluster_v31.cpp` folds local elliptic-curve bitmasks into CRT strides and executes 256-bit overflow-free checks across four verified sharded campaigns totaling $$2.175 \times 10^{16}$$ blind-equivalent evaluations [[claim:C-c992a381ae36]]. Peak Campaign S3 (`u in [10000, 10050]`, `w <= 5e10`, 61.5 s) certifies zero perfect cuboids up to space diagonal $$\log_{10}(g) = 25.5506$$ ($$g > 3.55 \times 10^{25}$$), advancing the verified space-diagonal horizon by $$12.55$$ orders of magnitude beyond the $$10^{13}$$ literature benchmark (noting that prior benchmarks represent exhaustive edge bounds, whereas Sniper v3.1 certifies CRT-folded fiber boxes) [[claim:C-1d3544d1c1e6]].

[[figure:C-26ece1fb553e]]

Figure: Verified space-diagonal horizons $$\log_{10}(g)$$ across four Sniper v3.1 campaigns (peak $$25.55$$, $$g > 3.55 \times 10^{25}$$, 0 perfect cuboids) compared against prior exhaustive literature benchmarks ($$10^{11}$$ and $$10^{13}$$).

---

## 2. Arithmetic Advances for Band $$200 < S \le 300$$

Closing the final five fibers in $$200 < S \le 300$$ required two concrete extensions of the v11.0 descent toolkit.

### 2.1. Ramified-2 Class-Number-Free Real-Quadratic Descent ($$D \equiv 2 \pmod 4$$, $$h \le 4$$)

On even-$$S$$ fibers such as $$(13, 9)$$ [$$S = 250 = 2 \cdot 5^3$$, $$D = 10$$, $$h = 2$$] and $$(15, 7)$$ [$$S = 274 = 2 \cdot 137$$, $$D = 274$$, $$h = 4$$], the splitting field $$K = \mathbb{Q}(\sqrt{D})$$ of $$X_{E_1, E_2}$$ has ring of integers $$\mathcal{O}_K = \mathbb{Z}[\sqrt{D}]$$ and ramified prime $$p = 2 = (\sqrt{D})^2 / (D/2)$$ with uniformizer $$\pi_2 = \sqrt{D}$$ and ramification index $$e = 2$$. Three ingredients make simultaneous $$\mathbb{P}^3$$ 2-Selmer and inert Chabauty exact regardless of class number $$h(D)$$:

1. **Exact mod-$$\pi_2^5$$ ramified-2 square criterion:** By Hensel's lemma in $$\mathbb{Z}_2[\sqrt{D}]$$, $$v_{\pi_2}(2) = 2$$ implies that an odd-$$a$$ unit $$u = a + b\sqrt{D}$$ (after clearing even $$\pi_2$$-valuation and multiplying by the square of its odd denominator) is a square in $$\mathbb{Q}_2(\sqrt{D})$$ if and only if
   $$(a \bmod 8,\; b \bmod 4) \in \bigl\{(1, 0),\; ((1 + D) \bmod 8,\; 2)\bigr\}.$$
   Replacing truncated $$2$$-adic norm precision with this exact congruence eliminates precision-loss artifacts at high $$v_2(b)$$ and restores exact power-of-2, group-closed `Sel^2` computation across every ramified-2 curve tested (`GROUP_CLOSED = 1`, `Cl_S = 1`) [[claim:C-67a2ec426a87]].
2. **Rank-2 branch pinning in $$K^\times/(K^\times)^2$$:** Even when $$\operatorname{rank}_{\mathbb{Q}}(E_{C2}) = 2$$ (so $$|E_{C2}(\mathbb{Q})/2E_{C2}(\mathbb{Q})| = 8$$), knowing both generators $$P_1, P_2$$ with $$\operatorname{sqfree}_{\mathbb{Q}}(X(P_1)) = D$$ and $$\operatorname{sqfree}_{\mathbb{Q}}(X(P_2)) \notin \{1, D\}$$ proves that only the two cosets $$\{P_1, P_1 + T_0\}$$ have rational square-free class $$D$$. Their images in $$K^\times/(K^\times)^2$$ form a unique Galois-conjugate pair $$\{g_{L6}, \bar g_{L6}\}$$ for arbitrary $$h(D) \ge 1$$.
3. **Principal inert formal-group Chabauty:** Any odd prime $$p$$ with $$\left(\frac{D}{p}\right) = -1$$ generates a principal prime ideal $$(p) \subset \mathcal{O}_K$$ even when $$h(D) = 4$$, so Strassmann's formal-group criterion on $$T(X) = (\text{ratio}\cdot X c_4 - C_k c_1)/(\text{ratio}\cdot X - C_k)$$ applies verbatim, with split-prime saturation verifying primitivity of $$P_0$$ at every odd prime $$q \mid p \cdot \operatorname{lcm}(m_p)$$.

### 2.2. Mod-$$N$$ LLL-Lattice Generator Search and Exact `conj_swap` Isomorphism over $$\mathbb{Q}(i)$$

On Gaussian fibers where six-way symplectic Cassels–Tate proves $$\operatorname{rank}_{\mathbb{Q}(i)}(E_A^d) = 1$$ but no degenerate point $$w \in \{2u, 2v\}$$ lifts to the curve (as on Cell 3 of $$(13, 10)$$, $$E_A^{(4485, 0)}$$), direct 4-dimensional coordinate search fails whenever the generator has large height. On `MIN` $$E_A^{(4485, 0)}: Y^2 = X(X + 4761 + 17940i)(X - 18561)$$ with unique CT kernel $$k_A = (1, d, d)$$, $$d = 69(-3 + 2i)$$, subtracting the two $$\mathbb{P}^3$$ quadrics yields the tiny exact conic

$$
(z_1 + z_2)(z_1 - z_2) = \frac{R_1 - R_2}{d}\, w^2 = (-38 - 112i) w^2 = i(1 + i)^2(3 + 2i)(13 + 10i) w^2.
$$

Factoring $$z_1 + z_2 = A s^2$$, $$z_1 - z_2 = B t^2$$, $$w = st$$ over all 12 distinct balanced divisors $$A B = -38 - 112i$$ reduces the third quadric to $$69 \cdot Q_{A, B}(s, t) = \square$$ in $$\mathbb{Z}[i]$$. Because $$69 = 3 \cdot 23$$ is inert at both $$3$$ and $$23$$, every solution lies in one of 192 exact mod-69 $$\mathbb{Z}[i]$$-lattices $$s \equiv r t \pmod{69}$$ (a $$69^2 = 4761\times$$ sieve). Applying LLL reduction in PARI/GP (`qflll`) yields short lattice bases of length $$\approx \sqrt{69} \approx 8.3$$, allowing an OpenMP C++ sweep (`AMAX = 40`) to recover the 22-digit generator $$P_0$$ in 12 seconds [[claim:C-67a2ec426a87]].

Furthermore, comparing Cell 3 $$E_A^{(4485, 0)}$$ and Cell 4 $$E_A^{(1206465, 0)}$$ reveals an exact $$\mathbb{Q}(i)$$-isomorphism combining complex conjugation with root transposition (`conj_swap`),

$$
X_4 = (13 + 10i)^2 \overline{X_3}, \qquad Y_4 = (13 + 10i)^3 \overline{Y_3}, \qquad (13 + 10i)^2 = 69 + 260i,
$$

which immediately transfers both $$\operatorname{rank}_{\mathbb{Q}(i)} = 1$$ and the explicit generator $$P_{0, 4}$$ to Cell 4 without running a second search or a second Cassels–Tate computation.

---

## 3. Complete Unconditional Closure of All 71 Fibers for $$S \le 300$$

Combining the 48 closed pairs of $$S \le 200$$, the Saunderson square $$(15, 8)$$ [$$S = 289 = 17^2$$], the 14 Tier-I Quadratic Chabauty closures in `quadratic_chabauty_band300.json`, the three earlier band-300 closures $$(16, 1)$$, $$(16, 5)$$, and $$(17, 1)$$, and the five new v12.0 closures yields **100.000% unconditional closure of all 71 coprime pairs (68 fundamental fibers + 3 Saunderson squares) with $$S = u^2 + v^2 \le 300$$** [[claim:C-8dc2d9ee9a11]].

| Fiber $$(u, v)$$ | $$S$$ | Field $$K$$ ($$h$$) | Method / Cover | Rank Proof | Chabauty Prime(s) $$p$$ ($$m$$) | Saturation Witness Primes |
| --- | --- | --- | --- | --- | --- | --- |
| $$(12, 11)$$ | 265 | $$\mathbb{Q}(\sqrt{265})$$ ($$h = 2$$) | $$F_{c1}(L_6)$$ on $$X_{E_1, E_2}$$ | Exact $$\mathbb{P}^3$$ $$\|\operatorname{Sel}^2\| = 8$$ | 3-prime CRT: $$13\,(10), 19\,(42), 41\,(210)$$ | $$2, 3, 5, 7$$ (split witnesses) |
| $$(13, 9)$$ | 250 | $$\mathbb{Q}(\sqrt{10})$$ ($$h = 2$$) | $$F_{c1}(L_6)$$, **Rank $$10 = 2g$$** | Exact mod-$$\pi_2^5$$ $$\|\operatorname{Sel}^2\| = 8$$ | 2-prime CRT: $$7\,(12), 47\,(15)$$ | $$2$$; $$3\,(p{=}31), 5\,(37), 7\,(83), 47\,(757)$$ |
| $$(14, 9)$$ | 277 | $$\mathbb{Q}(i)$$ ($$h = 1$$) | 8 cells $$\to$$ 4 $$E_A$$ covers on $$H_2$$ | Two rk-0 CT ($$2{\to}0$$); $$E_A^{(31855)}$$ CT $$3{\to}1$$; $$E_A^{(115)}$$ $$\operatorname{Sel}^2{=}8$$ | Single-prime: $$191\,(15)$$, $$131\,(33)$$ | $$2$$; $$3\,(17), 5\,(37), 11\,(193)$$ |
| $$(13, 10)$$ | 269 | $$\mathbb{Q}(i)$$ ($$h = 1$$) | 4 cells on $$H_2$$ (LLL-69 + `conj_swap`) | CT $$3{\to}1$$, $$\operatorname{Sel}^2{=}8$$, $$4{\times}4$$ CT $$5{\to}1$$, `conj_swap` iso | $$19\,(30)\,\&\,43\,(240)$$; $$131\,(33)$$; $$127\,(51)$$, $$127\,(51)$$ | $$2$$; $$3\,(17,29), 5\,(53), 11\,(37), 17\,(61)$$ |
| $$(15, 7)$$ | 274 | $$\mathbb{Q}(\sqrt{274})$$ ($$h = 4$$) | $$F_{d1}(L_6)$$, ramified $$p = 2$$ | Exact mod-$$\pi_2^5$$ $$\|\operatorname{Sel}^2\| = 8$$ (no CT!) | Single-prime: $$19\,(5)$$ (20 cosets) | $$2$$; $$5\,(p{=}13), 19\,(p{=}151)$$ |

Table: The five final unconditional closures in $$200 < S \le 300$$ completing 71/71 coprime pairs (68/68 fundamental fibers) for $$S \le 300$$. [live] [[claim:C-67a2ec426a87]]

### Highlights of the Five Final Closures

- **Fiber $$(13, 9)$$ [$$S = 250$$, $$D = 10$$, $$h = 2$$, Rank $$10 = 2g$$]:** All five elliptic factors have global root number $$w(E_k) = +1$$, forcing $$\sum_k \operatorname{rank}_{\mathbb{Q}}(E_k) = 10 = 2g$$. With $$E_{C2}$$ rank-2 branch pinning, the cover $$F_{c1}: Y^2 = X(X - 18590)(X - 14630 - 2200\sqrt{10})$$ achieves exact $$\mathbb{P}^3$$ $$|\operatorname{Sel}^2| = 8$$ (`Cl_S = 1`, `GROUP_CLOSED = 1`) directly without Cassels–Tate. Lifting $$T = 250$$ gives the integral point $$P_0 = (11970 + 1800\sqrt{10},\; 291000 - 11820\sqrt{10})$$; split primes $$p = 31, 43$$ give $$\gcd(24, 44) = 4$$; and 2-prime inert CRT Chabauty at $$p = 7$$ ($$m = 12$$) and $$p = 47$$ ($$m = 15$$) closes the fiber in 0.32 s [[claim:C-67a2ec426a87]]. This is the fourth unconditional closure of a Rank $$10 = 2g$$ fiber (joining $$(6, 5)$$ [$$S = 61$$], $$(10, 9)$$ [$$S = 181$$], and $$(16, 5)$$ [$$S = 281$$]).
- **Fiber $$(15, 7)$$ [$$S = 274$$, $$h = 4$$, ramified $$p = 2$$]:** The highest-class-number fiber closed to date. On $$F_{d1}: Y^2 = X(X - 7640490 - 361680\sqrt{274})(X - 2215290)$$, exact mod-$$\pi_2^5$$ 2-Selmer gives $$|\operatorname{Sel}^2| = 8$$ (`Cl_S = 1`, `GROUP_CLOSED = 1`) directly. Lifting $$T = 274$$ yields $$P_0 = (10418850 + 493200\sqrt{274},\; 19527267600 + 1165678200\sqrt{274})$$; split prime $$p = 13$$ proves torsion $$(\mathbb{Z}/2\mathbb{Z})^2$$ ($$\gcd(12, 20) = 4$$) and 5-saturation; $$p = 151$$ proves 19-saturation; and single-prime inert Chabauty at $$p = 19$$ ($$m = 5$$, just 20 cosets) closes the fiber unconditionally in 0.01 s [[claim:C-67a2ec426a87]].
- **Fiber $$(14, 9)$$ [$$S = 277$$]:** Exact $$\mathbb{Q}$$-CT ($$3 \to 1$$) on $$E_2$$ yields $$d_2 \in \{115i, 805i\}$$, and the complete rank-2 basis of $$E_1$$ gives $$d_1 \in \{1, 7, 277, 1939\}$$. The 8 cells collapse modulo squares into four $$E_A$$ twists: $$E_A^{(805)}$$ and $$E_A^{(222985)}$$ drop $$2 \to 0$$ via six-way $$\mathbb{Q}(i)$$-CT, while $$E_A^{(31855)}$$ (CT $$3 \to 1$$) and $$E_A^{(115)}$$ ($$\operatorname{Sel}^2 = 8$$) close by single-prime Gaussian Chabauty at $$p = 191$$ and $$p = 131$$ [[claim:C-67a2ec426a87]].
- **Fiber $$(13, 10)$$ [$$S = 269$$]:** Exact $$\mathbb{Q}$$-CT ($$3 \to 1$$) on $$E_1$$ and the rank-2 basis of $$E_2$$ yield four cells. Cells 1 and 2 close on $$E_B^{(69)}$$ (CT $$3 \to 1$$, $$p \in \{19, 43\}$$) and $$E_B^{(18561)}$$ ($$\operatorname{Sel}^2 = 8$$, $$p = 131$$). On Cell 3, `MIN` $$E_A^{(4485, 0)}$$ drops $$5 \to 1$$ via a six-way $$4 \times 4$$ symplectic CT block; our mod-69 LLL search at $$A = -4 + 6i, B = -10 + 13i, s = 195 + 323i, t = 176 + 6i$$ finds the exact 22-digit generator
  $$P_0 = \left(\frac{-1378113319125068912352 - 1363505650266342662514\,i}{551835281^2},\; \frac{72403242068851328632722697285425 + 227338598688425986169218140221085\,i}{551835281^3}\right),$$
  closing Cell 3 via single-prime Chabauty at $$p = 127$$ ($$m = 51$$, 3- and 17-saturation at $$p = 29, 61$$) in 0.06 s. Applying the exact `conj_swap` isomorphism $$(13 + 10i)$$ transfers rank 1 and $$P_{0, 4}$$ to Cell 4 $$E_A^{(1206465, 0)}$$, which also closes at $$p = 127$$ ($$m = 51$$) in 0.06 s [[claim:C-67a2ec426a87]] [[claim:C-8dc2d9ee9a11]].
- **Fiber $$(12, 11)$$ [$$S = 265$$, $$h = 2$$]:** Closed over $$\mathbb{Q}(\sqrt{265})$$ via $$F_{c1}(L_6)$$ (exact $$|\operatorname{Sel}^2| = 8$$) and 3-prime inert CRT Chabauty at $$p \in \{13, 19, 41\}$$ ($$m \in \{10, 42, 210\}$$) [[claim:C-67a2ec426a87]].

[[figure:C-070a80d9b1ba]]

Figure: Complete map of all 71 coprime fibers in $$S = u^2 + v^2 \le 300$$ classified by Max Ostex closure tier (left) and cumulative tier breakdown showing zero Tier-IV residuals across both $$S \le 200$$ (48/48) and $$200 < S \le 300$$ (23/23) (right).

---

## 4. Universal Theorems for $$S \to \infty$$ and the Strict Max Ostex Formula (v12.0)

### 4.1. Theorem A: Universal Rank-5 Floor ($$\operatorname{rank}_{\mathbb{Q}}(J(C_{u, v})) \ge 5 = g$$)

For every coprime integer pair $$(u, v)$$ with $$u > v \ge 1$$ and $$S = u^2 + v^2$$, the five elliptic factors carry the exact polynomial rational points:

| Factor | Weierstrass Model $$Y^2 = X(X + R_1)(X + R_2)$$ | Exact Polynomial Point $$P_k(u, v) = (X_k, Y_k)$$ |
| --- | --- | --- |
| $$\widehat{E}_1$$ | $$R_1 = -8 S u v,\quad R_2 = +8 S u v$$ | $$\bigl(4 S^2,\; 8 S^2 (u^2 - v^2)\bigr)$$ |
| $$\widehat{E}_2$$ | $$R_1 = -8 u v (u - v)^2,\quad R_2 = +8 u v (u + v)^2$$ | $$\bigl(4(u^2 - v^2)^2,\; 8 S (u^2 - v^2)^2\bigr)$$ |
| $$E_0$$ | $$R_1 = S(u + v)^2,\quad R_2 = S(u - v)^2$$ | $$\bigl(u^2 v^2,\; u v (u^2 - u v + v^2)(u^2 + u v + v^2)\bigr)$$ |
| $$E_4$$ | $$R_1 = -2 S^2 u v,\quad R_2 = -2 S u v (u + v)^2$$ | $$\bigl(S^2 (u + v)^2,\; S^3 (u + v)^2 (u - v)\bigr)$$ |
| $$E_5$$ | $$R_1 = +2 S^2 u v,\quad R_2 = +2 S u v (u - v)^2$$ | $$\bigl(S^2 (u - v)^2,\; S^3 (u - v)^2 (u + v)\bigr)$$ |

**Proof of Infinite Order (Symbolic + Mazur):** Because every factor has full rational 2-torsion $$(\mathbb{Z}/2\mathbb{Z})^2 \subseteq E_k(\mathbb{Q})_{\mathrm{tors}}$$, Mazur's Torsion Theorem restricts $$E_k(\mathbb{Q})_{\mathrm{tors}}$$ to $$\mathbb{Z}/2 \times \mathbb{Z}/2m$$ with $$m \in \{1, 2, 3, 4\}$$, so any torsion point has order dividing $$2, 3, 4, 6,$$ or $$8$$.
- For $$E_0$$, the triple-square identities $$X_0 = (uv)^2$$, $$X_0 + R_1 = (u^2 + uv + v^2)^2$$, $$X_0 + R_2 = (u^2 - uv + v^2)^2$$ prove $$P_0 \in 2 E_0(\mathbb{Q})$$ identically; hence $$P_0$$ would have to lie in $$2 E_0(\mathbb{Q})_{\mathrm{tors}}$$, whose exponent is at most 4 (restricting torsion orders to $$\{2, 3, 4\}$$).
- For all five curves, stripping the strictly positive factors $$u, v, u - v, u + v, S$$ from the homogeneous numerators of $$y(P_k)$$, $$y(2 P_k)$$, $$x(2 P_k) - x(P_k)$$, $$y(3 P_k)$$, and $$y(4 P_k)$$ yields primitive integer polynomials with leading and constant coefficients in $$\{\pm 1, \pm 3\}$$ (specifically `LC = TC = 1` for every $$y(2 P_k)$$, $$y(3 P_k)$$, and $$y(4 P_k)$$, and `LC = TC = -3` for $$x(2 P_k) - x(P_k)$$ on $$\widehat{E}_1, \widehat{E}_2, E_4, E_5$$). By the Rational Root Theorem, any coprime root $$u > v \ge 1$$ would require $$t = u / v \in \{3\}$$, which is verified non-zero on every factor (`prove_universal_S_to_infinity.py`) [[claim:C-150b5dae37c3]]. Therefore $$\operatorname{rank}_{\mathbb{Q}}(E_k) \ge 1$$ for all five factors and $$\operatorname{rank}_{\mathbb{Q}}(J(C_{u, v})(\mathbb{Q})) \ge 5 = g$$ for **every** coprime pair $$u > v \ge 1$$.

### 4.2. Theorem B: Exact Global Root-Number and 2-Selmer Parity Census ($$S \le 1000$$)

Combining Theorem A ($$\operatorname{rank}_{\mathbb{Q}}(E_k) \ge 1$$) with the Dokchitser–Dokchitser 2-parity theorem forces $$\dim_{\mathbb{F}_2}\operatorname{Sel}^2(E_k)/E_k[2] \ge 2$$ whenever the global root number is $$w(E_k) = +1$$ (and $$\ge 1$$ when $$w(E_k) = -1$$). Evaluating exact root numbers in PARI/GP across all 238 coprime pairs with $$S \le 1000$$ (233 fundamental non-square fibers plus 5 Saunderson squares) yields the exact parity lower-bound distribution [[claim:C-13fbe5bc1653]]:

| Factors with $$w(E_k) = +1$$ | 2-Selmer Parity Lower Bound | Fundamental Fibers ($$S \le 1000$$) | Share (%) | Tier-I QC Parity Status |
| --- | --- | --- | --- | --- |
| 0 | $$\ge 5$$ | 8 | 3.43% | Compatible |
| 1 | $$\ge 6$$ | 30 | 12.88% | Compatible |
| 2 | $$\ge 7$$ | 79 | 33.91% | Compatible |
| 3 | $$\ge 8$$ | 77 | 33.05% | Compatible |
| 4 | $$\ge 9$$ | 27 | 11.59% | **Unconditionally Blocked** |
| 5 | $$\ge 10 = 2g$$ | 12 | 5.15% | **Unconditionally Blocked** |
| **Total** | — | **233** (+ 5 squares = 238) | **100.00%** | **194 compatible (83.26%) / 39 blocked (16.74%)** |

Table: Global root-number parity lower-bound distribution over all 233 fundamental fibers with $$S \le 1000$$. [live] [[claim:C-13fbe5bc1653]]

All 32 sign patterns in $$\{\pm 1\}^5$$ occur already for $$S \le 1000$$ [[claim:C-150b5dae37c3]]. Thus a positive-density family of at least 16.74% of fibers (39/233 in $$S \le 1000$$) cannot be closed by Tier I Quadratic Chabauty over $$\mathbb{Q}$$ and structurally requires quadratic-field descent (Tiers II–III). All four occurrences of the maximal $$5 \times (+1)$$ (Rank $$10 = 2g$$) class in $$S \le 300$$—$$(6, 5)$$ [$$S = 61$$], $$(10, 9)$$ [$$S = 181$$], $$(13, 9)$$ [$$S = 250$$], and $$(16, 5)$$ [$$S = 281$$]—have been closed unconditionally by Tier III [[claim:C-8dc2d9ee9a11]].

[[figure:C-698a7d628d28]]

Figure: Exact 2-Selmer parity lower-bound distribution across all 233 fundamental fibers in $$S \le 1000$$ (left) and cumulative empirical shares of Tier-I parity-blocked ($$\operatorname{sel}_2 \ge 9$$) and Rank-$$10 = 2g$$ ($$5\times +1$$) fibers compared to independent-sign baselines (right).

### 4.3. Theorem C: The Strict Max Ostex Formula (v12.0) and $$S \to \infty$$ Arithmetic Bound

The v12.0 Max Ostex Formula (denoted $$\mathrm{M_{os}}$$) organizes fiber closure into four tiers above the Saunderson-square Tier 0:

- **Tier 0 (Saunderson squares, $$S = c^2$$):** Infinite descent (`Module21`, `Module31`); **3/71** in $$S \le 300$$.
- **Tier I (Bielliptic $$\mathbb{Q}$$-QC + $$\mathbb{Q}$$-CT):** Requires two factors $$E_i, E_j$$ with post-$$\mathbb{Q}$$-CT ranks $$r_i + r_j \le 2$$; closes **39/68 (57.35%)** of fundamental fibers in $$S \le 300$$ (25 in $$S \le 200$$, 14 in $$200 < S \le 300$$).
- **Tier II (Gaussian $$\mathbb{Q}(i)$$ Symplectic CT + LLL + `conj_swap`):** Cell matrix on $$H_2 = X_{E_4, E_5}$$ over $$\mathbb{Q}(i)$$ with six-way symplectic CT blocks ($$\operatorname{sel}_2 - 2m \le 1$$), mod-$$N$$ LLL lattice search, conjugation isomorphisms, and inert Gaussian formal-group Chabauty; closes **18/68 (26.47%)** in $$S \le 300$$ (15 in $$S \le 200$$, 3 in $$200 < S \le 300$$).
- **Tier III (Class-Number-Free Real-Quadratic $$\mathbb{Q}(\sqrt{D})$$, arbitrary $$h \ge 1$$):** Descent on $$X_{E_1, E_2}$$ over $$K = \mathbb{Q}(\sqrt{\operatorname{sqfree}(S)})$$ for both $$D \equiv 1 \pmod 4$$ and ramified-2 $$D \equiv 2 \pmod 4$$ (`bnfsunit` $$\operatorname{Sel}^2$$, six-way CT when needed, principal inert CRT Chabauty, verified through $$h = 4$$ and Rank $$10 = 2g$$); closes **11/68 (16.18%)** in $$S \le 300$$ (6 in $$S \le 200$$, 5 in $$200 < S \le 300$$).
- **Tier IV (True Residual Barrier):** **0/71 (0.00%)** for $$S \le 300$$ [[claim:C-8dc2d9ee9a11]].

[[figure:C-d1d1c1a1b201]]

Figure: Architectural decision and verification pipeline of the Strict Max Ostex Formula v12.0 connecting Theorem A, Tiers 0–III, zero Tier-IV residuals for $$S \le 300$$, pure-core Lean 4 verification, and the Sniper v3.1 search horizon.

---

## 5. Pure-Core Formal Verification in Lean 4 v4.37.0 (12 Modules, 152 Theorems)

`Lean/Module33.lean` (627 lines, 9 axiom-checked theorems) verifies inside the trusted Lean 4 v4.37.0 kernel—with zero Mathlib, zero `sorry`, zero `native_decide`, zero warnings, and only standard axioms `{propext, Classical.choice, Quot.sound}`—the primality of all 22 v12.0 primes, the five final band-300 closures (including projective incidence of the 22-digit LLL-69 generator on `MIN` $$E_A^{(4485, 0)}$$ and the exact `(13 + 10i)` `conj_swap` isomorphism to Cell 4), all five universally quantified ($$\forall u, v \in \mathbb{Z}$$) polynomial curve identities plus the $$E_0$$ triple-square identity, the pure-core homogeneous Rational Root obstruction (`not_dvd_pow_of_coprime_gt1`), the bijective 71/71 $$S \le 300$$ ledger with 0 Tier-IV residuals, and the exact 238-pair / 233-fiber $$S \le 1000$$ census [[claim:C-ad6fb5ee4645]].

| Module | File | Lines | Axiom-Checked Theorems | Standalone Time (s) | Status |
| --- | --- | --- | --- | --- | --- |
| Module 21 | `Module21_SaundersonDescent.lean` | 1,504 | 5 | 10.61 | PASS |
| Module 23 | `Module23_GeneralEulerBrick.lean` | 630 | 7 | 4.02 | PASS |
| Module 24 | `Module24_VanLuijkFibration.lean` | 1,283 | 10 | 7.10 | PASS |
| Module 25 | `Module25_CompletenessAndFiber5.lean` | 1,168 | 8 | 4.88 | PASS |
| Module 26 | `Module26_Genus5ChabautyAndBarriers.lean` | 1,453 | 14 | 9.49 | PASS |
| Module 27 | `Module27_Fibers17to37Chabauty.lean` | 746 | 14 | 3.67 | PASS |
| Module 28 | `Module28_QuadraticChabautyAndSeries41to65.lean` | 948 | 16 | 8.61 | PASS |
| Module 29 | `Module29_UniformDescentAndFiber61.lean` | 1,104 | 20 | 15.98 | PASS |
| Module 30 | `Module30_GlobalObstructionAndBand200.lean` | 1,166 | 20 | 120.39 | PASS |
| Module 31 | `Module31.lean` | 618 | 16 | 3.01 | PASS |
| Module 32 | `Module32.lean` | 927 | 13 | 7.91 | PASS |
| **Module 33** | **`Module33.lean`** | **627** | **9** | **3.67** | **PASS** |
| **Total (v12.0)** | **12 modules + unified `lake build` (162.21 s)** | **12,174** | **152** | **199.33** | **PASS** |

Table: Pure-core Lean 4 v4.37.0 verification results across all 12 modules and unified `lake build` (`Lean/proof_calculations/results/lean_verification_v120.json`). [live] [[claim:C-87dea40c76c8]]

---

## 6. Scope, Limits, and Conclusion

Stage v12.0 unconditionally closes 100% of the Saunderson–Van Luijk fibration for $$S = u^2 + v^2 \le 300$$ (all 71 coprime pairs, 68 fundamental fibers plus 3 Saunderson squares) [[claim:C-8dc2d9ee9a11]], establishes the universal rank lower bound $$\operatorname{rank}_{\mathbb{Q}}(J(C_{u, v})) \ge 5 = g$$ for all coprime $$u > v \ge 1$$ together with the 233-fiber $$S \le 1000$$ root-number parity census [[claim:C-150b5dae37c3]], verifies 12 pure-core Lean 4 modules (12,174 lines, 152 theorems) [[claim:C-ad6fb5ee4645]], and pairs these algebraic closures with Sniper v3.1 search campaigns reaching $$g > 3.55 \times 10^{25}$$ with zero perfect cuboids [[claim:C-1d3544d1c1e6]]. Global non-existence across all $$S > 300$$ remains open; extending unconditional closure beyond $$S = 300$$ faces high-rank Sha-free covers and larger class numbers where the class-number-free Tier III engine and LLL-guided symplectic Tier II engine established here provide the direct path forward.
