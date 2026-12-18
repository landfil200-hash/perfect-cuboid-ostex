# Worked Example & Proof: Applying the Max Ostex Formula $$\mathrm{M_{os}}$$

**Author:** Max Ostex (v12.0, 2026)

This standalone guide shows **step by step on real numbers** how the Max Ostex Formula $$\mathrm{M_{os}}(u, v)$$ proves that no primitive perfect Euler cuboid exists on a given fiber $$S = u^2 + v^2$$, and explains why $$\mathrm{M_{os}}$$ is useful beyond single-fiber computations.

---

## 1. The Max Ostex Formula $$\mathrm{M_{os}}(u, v)$$

Every primitive perfect cuboid corresponds to a non-degenerate rational point on a genus-5 curve $$C_{u, v}$$ indexed by coprime integers $$u > v \ge 1$$ with $$S = u^2 + v^2$$ and square-free core $$D = \operatorname{sqfree}(S)$$. Its Jacobian splits over $$\mathbb{Q}$$ into five elliptic curves:

$$
J(C_{u, v}) \;\sim_{\mathbb{Q}}\; E_1 \times E_2 \times E_0 \times E_4 \times E_5.
$$

Let $$r_{(1)} \le r_{(2)} \le \dots \le r_{(5)}$$ be the ordered post-$$\mathbb{Q}$$-CT ranks of the five elliptic factors. The **Max Ostex Formula $$\mathrm{M_{os}}(u, v)$$** is the four-tier closure operator above Saunderson's square case:

$$
\mathrm{M_{os}}(u, v) =
\begin{cases}
\textbf{Tier 0 (Saunderson):} & D = 1 \;\;(S = c^2) \;\implies\; \text{infinite descent (3/71 in } S \le 300\text{)}, \\[6pt]
\textbf{Tier I (}\mathbb{Q}\textbf{-QC + }\mathbb{Q}\textbf{-CT):} & r_{(1)} = 0 \;\lor\; r_{(1)} + r_{(2)} \le 2 \;\implies\; \text{bielliptic Quadratic Chabauty on } X_{E_{(1)}, E_{(2)}}/\mathbb{Q}\;\; (39/68), \\[6pt]
\textbf{Tier II (}\mathbb{Q}(i)\textbf{, CT + LLL):} & \forall \text{ cells of } H_2/\mathbb{Q}(i):\; \operatorname{sel}_2 - 2m_{\mathrm{CT}} \le 1 \;\implies\; \text{symplectic CT + LLL + inert Chabauty}\;\; (18/68), \\[6pt]
\textbf{Tier III (}\mathbb{Q}(\sqrt{D}),\, h \ge 1\textbf{):} & \exists \text{ 4-root cover } F/K \text{ with } \operatorname{rk}_K(F) \le 1 \;\implies\; \text{principal inert CRT Chabauty}\;\; (11/68), \\[6pt]
\textbf{Tier IV (Residual):} & \text{otherwise — true residual barrier } (\mathbf{0/71} \text{ in } S \le 300!).
\end{cases}
$$

---

## 2. Complete Numeric Walkthrough — Fiber $$(10, 1)$$ [$$S = 101$$]

Every number below comes directly from `Lean/proof_calculations/results/closure_fiber_10_1_Qsqrt101.json` and is formally checked inside the pure Lean 4 kernel in `Lean/Module32.lean`.

1. **Input & Tier I Obstruction:**
   Take $$u = 10, v = 1$$ ($$\gcd(10, 1) = 1$$), so $$S = 10^2 + 1^2 = 101$$ (prime, $$D = 101 > 1$$) and $$A = 4uv = 40$$. After $$\mathbb{Q}$$-Cassels–Tate descent, the five elliptic factors have rank signature $$[1, 2, 2, 2, 2]$$ (sum 9). Every pair $$(E_i, E_j)$$ has $$r_i + r_j \ge 3 > 2$$, so **Tier I is unconditionally blocked**.
2. **Tier III Field Splitting over $$K = \mathbb{Q}(\sqrt{101})$$:**
   Adjoin $$\theta = \frac{1 + \sqrt{101}}{2}$$ ($$\theta^2 = \theta + 25$$). Over $$K$$, the six branch points of the bielliptic quotient $$X_{E_1, E_2}$$ split completely. Because $$\operatorname{rank}_{\mathbb{Q}}(E_5) = 1$$, the quotient $$E_{C1}(\mathbb{Q})/2E_{C1}(\mathbb{Q})$$ has size 4 and pins the branch ratio $$L_3/L_1 \in K^\times/(K^\times)^2$$ to the unique Galois-conjugate pair $$\{-56 + 11\theta,\; -45 - 11\theta\}$$, yielding the explicit elliptic cover:
   $$F_{f2} :\qquad Y^2 = X\bigl(X - 605 + 110\theta\bigr)(X + 5).$$
3. **All-Primes 2-Selmer Bound:**
   Exact simultaneous $$\mathbb{P}^3$$ 2-Selmer computation gives $$\dim_{\mathbb{F}_2}\operatorname{Sel}^2(F_{f2}/K)/E[2] = 3$$ (so $$\operatorname{rank}_K(F_{f2}) \le 3$$, still too large for Chabauty).
4. **Six-Way Audited Cassels–Tate Pairing (Rank Drops $$3 \to 1$$):**
   Pick two 2-Selmer classes $$d_A = (-9 - 2\theta, -9 - 2\theta, 1)$$ and $$d_B = (1, 5 + \theta, 5 + \theta)$$. Solving three exact global conic equations over $$\mathbb{Z}[\theta]$$ and summing local Hilbert symbols gives a unique minus place at $$\pi_5 = -5 - \theta$$ (norm 5):
   $$\langle d_A, d_B \rangle_{\mathrm{CT}} = -1 \qquad (\text{all 6 invariance audits PASS}).$$
   Hence $$\dim_{\mathbb{F}_2}\operatorname{Sha}(F_{f2}/K)[2] \ge 2$$, proving **$$\operatorname{rank}_K(F_{f2}) = 1$$**.
5. **Generator, Torsion, and Saturation:**
   The degenerate cuboid coordinate $$T = 101$$ lifts to the integral point
   $$P_0 = (1100 - 200\theta,\; 33150 - 6000\theta) \in F_{f2}(K).$$
   Split primes $$p = 13$$ ($$\#F_{f2}(\mathbb{F}_{13}) = 16$$) and $$p = 17$$ ($$\# = 20$$) give $$\gcd(16, 20) = 4 \implies F_{f2}(K)_{\mathrm{tors}} \cong (\mathbb{Z}/2\mathbb{Z})^2$$. Global 2-saturation, 29-saturation (at $$p = 211, \# = 232$$), and 67-saturation (at $$p = 251, \# = 268$$) prove that $$P_0$$ is primitive at every prime needed for $$p = 67$$.
6. **Inert-Prime Formal-Group Chabauty Lock at $$p = 67$$:**
   The prime $$p = 67$$ is inert in $$K$$ ($$\left(\frac{101}{67}\right) = -1$$), so $$(67)$$ is a principal prime ideal. Over $$\mathbb{F}_{67^2}$$, $$Q_{\mathrm{ker}} = 29 P_0 + T_2$$ generates the kernel of reduction with index **116** in $$F_{f2}(K)$$.
   - Sweeping all 116 cosets finds only 5 cosets with $$T \in \mathbb{F}_{67}$$ (`35, 34, 13, 13, 34`).
   - The exact Legendre filter eliminates `35` and `13`, leaving only the 2 degenerate cosets $$\pm P_0$$ ($$T \equiv 34 \equiv 101 \pmod{67}$$).
   - Computing the mod-$$67^2$$ formal-group tangent gives $$t_{67}(Q_{\mathrm{ker}}) = 19 + 66\theta$$ and $$\operatorname{Im}(c_1(P_0)) = \mathbf{10} \not\equiv 0 \pmod{67}$$.
   - By Strassmann's theorem, each of the two residue disks contains **at most one** point with $$T \in \mathbb{Q}$$, and both are already occupied by $$\pm P_0$$.
   - **Conclusion:** **ZERO** non-degenerate rational points exist on $$C_{10, 1}(\mathbb{Q})$$ — no perfect cuboid exists on fiber $$(10, 1)$$.

---

## 3. Scaling $$\mathrm{M_{os}}$$ to Non-UFD Class Numbers ($$h = 3, 4$$) and Large Generators

The exact same operator $$\mathrm{M_{os}}$$ scales to harder regimes closed in v12.0:
- **Non-trivial class number $$h = 3$$ — Fiber $$(16, 1)$$ [$$S = 257$$]** (`closure_fiber_16_1_Qsqrt257.json`): Rank-2 branch pinning on $$E_{C1}$$, `bnfsunit` $$\mathbb{P}^3$$ 2-Selmer ($$|\operatorname{Sel}^2| = 32$$), 6-way CT ($$3 \to 1$$), and **2-prime CRT inert Chabauty** at $$p = 19$$ ($$m = 30$$) and $$p = 41$$ ($$m = 210$$), whose open cosets are strictly disjoint $$\bmod 30$$.
- **Class number $$h = 4$$ with ramified $$p = 2$$ — Fiber $$(15, 7)$$ [$$S = 274$$]** (`closure_fiber_15_7_Qsqrt274.json`): Exact mod-$$\pi_2^5$$ local square test yields $$|\operatorname{Sel}^2| = 8$$ directly (zero CT needed!), closing in 0.01 s via single-prime inert Chabauty at $$p = 19$$ ($$m = 5$$, 20 cosets).
- **High-height Tier II — Fiber $$(13, 10)$$ [$$S = 269$$]** (`closure_fiber_13_10_Qi.json`): $$4 \times 4$$ symplectic CT collapses rank $$5 \to 1$$ on Cell 3 `MIN` $$E_A^{(4485, 0)}$$; mod-69 LLL lattice reduction ($$4761\times$$ sieve) recovers its 22-digit generator $$P_0$$ in 12 s; exact conjugation isomorphism $$X_4 = (13 + 10i)^2 \overline{X_3}$$ closes Cell 4 at $$p = 127$$.

---

## 4. Why $$\mathrm{M_{os}}$$ Is Useful

1. **Eliminates infinite families of arbitrarily large cuboids:** Closing one fiber $$S = u^2 + v^2$$ proves non-existence for *all* space diagonals $$g \in [1, \infty)$$ on that fiber — something finite search can never achieve.
2. **Bypasses the universal $$\operatorname{rank} \ge 5 = g$$ wall:** By Theorem A, classical Chabauty fails on every fiber $$u > v \ge 1$$, and by Theorem B, 16.74% (39/233 in $$S \le 1000$$) fail Tier I by parity alone. $$\mathrm{M_{os}}$$ routes those obstructed fibers systematically into Tiers II–III, achieving **71/71 (100%)** closure for $$S \le 300$$ with **0** Tier-IV residuals.
3. **Generalizes to any genus-2 curve with quadratic branch splitting:** Class-number-free `bnfsunit` $$\mathbb{P}^3$$ 2-Selmer (including ramified $$p = 2$$), mod-$$N$$ LLL generator recovery, and principal inert-prime Chabauty transfer directly to other Diophantine equations (rational-distance problems, generalized congruent numbers, Euler brick variants).
4. **Machine-auditable:** Every arithmetic certificate produced by $$\mathrm{M_{os}}$$ compiles down to finite witnesses checked inside pure-core Lean 4 (`Lean/Module32.lean`, `Lean/Module33.lean`) with zero `sorry` and zero `native_decide`.
