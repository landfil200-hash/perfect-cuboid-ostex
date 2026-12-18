---
qualia: writeup
---

# Reproducibility Guide and Worked Numeric Walkthrough (Perfect Cuboid v12.0)

**Author:** Max Ostex (v12.0, 2026)

This guide gives exact commands to independently reproduce every arithmetic closure certificate, universal $$S \to \infty$$ theorem, pure-core Lean 4 v4.37.0 proof, publication figure, and SHA-256 checksum in `perfect_cuboid_v120.zip`, followed by a complete worked numeric walkthrough of class-number-free descent on fiber $$(16, 1)$$ [$$S = 257, h = 3$$].

## 1. Software Environment

| Component | Tested Version | Role |
| --- | --- | --- |
| Lean 4 & Lake | `leanprover/lean4:v4.37.0` (pure core, no Mathlib) | Formal verification of all 12 modules (`Module21`, `Module23`–`Module33`) |
| Python | `3.11+` (`sympy`, `matplotlib`, `numpy`) | Exact arithmetic, Chabauty certificates, universal theorems, 300-DPI figures |
| PARI/GP | `2.15.2+` (`gp`) | `bnfsunit` 2-Selmer, `rnfisnorm` conics, `ellrootno`, `qflll` lattice reduction |
| C++ compiler | `g++` (`-std=c++20 -O3 -fopenmp`) | Building `sniper_cluster_v31` and optional LLL generator checks |

## 2. Step-by-Step Verification Commands

All commands run from the unpacked repository root (`EN/`, `RU/`, `Lean/`, `README.md`, `SHA256SUMS_v120.txt`).

### 2.1. Verify Cryptographic Integrity (SHA-256)

```bash
sha256sum -c SHA256SUMS_v120.txt
```

Every file must report `OK`.

### 2.2. Verify All 12 Pure-Core Lean 4 v4.37.0 Modules and Unified Lake Build

```bash
export PATH="$HOME/.elan/bin:$PATH"
python3 Lean/verify_lean_all.py
```

Expected output (recorded in `Lean/proof_calculations/results/lean_verification_v120.json`) [[claim:C-87dea40c76c8]] [[claim:C-ad6fb5ee4645]]:
- **12 modules**, **12,174 lines**, **152 axiom-checked theorems**, `0 sorry`, `0 native_decide`, `0` warnings, only `{propext, Classical.choice, Quot.sound}`.
- `Module33.lean`: 627 lines, 9 theorems (~3.7 s standalone); `lake build`: `PASS`.

### 2.3. Reproduce the Final 5 Band-300 Closures and 71/71 Master Audit

```bash
cd Lean/proof_calculations
python3 analysis/seal_12_11_Qsqrt265_100pct.py
python3 analysis/seal_final5_band300_v120.py
```

Outputs verified JSON certificates (`closure_fiber_12_11_Qsqrt265.json`, `closure_fiber_13_9_Qsqrt10.json`, `closure_fiber_14_9_Qi.json`, `closure_fiber_13_10_Qi.json`, `closure_fiber_15_7_Qsqrt274.json`) and `band300_complete_71_of_71_audit.json` confirming **71/71 coprime pairs (68/68 fundamental + 3 Saunderson squares) = 100.000% closed** [[claim:C-8dc2d9ee9a11]] [[claim:C-67a2ec426a87]].

### 2.4. Reproduce Universal Theorems A–C ($$S \to \infty$$ and $$S \le 1000$$ Census)

```bash
cd Lean/proof_calculations
python3 analysis/prove_universal_S_to_infinity.py
```

Produces `Lean/proof_calculations/results/universal_S_to_infinity_v120.json` certifying $$\operatorname{rank}_{\mathbb{Q}}(J(C_{u, v})) \ge 5 = g$$ for all coprime $$u > v \ge 1$$ and the 233-fundamental-fiber root-number census (39/233 = 16.74% Tier-I parity-blocked; 12/233 = 5.15% Rank $$10 = 2g$$) [[claim:C-150b5dae37c3]] [[claim:C-13fbe5bc1653]].

### 2.5. Regenerate All 8 Publication Figures (EN + RU, 300 DPI)

```bash
python3 Lean/proof_calculations/analysis/generate_figures_v120.py
```

Outputs 4 PNG figures (300 DPI) in `EN/figures/` and 4 in `RU/figures/`.

### 2.6. Build `sniper_cluster_v31`

```bash
g++ -std=c++20 -O3 -march=native -fopenmp -Wall -Wextra Lean/proof_calculations/cpp/sniper_cluster_v31.cpp -o /tmp/sniper_cluster_v31
/tmp/sniper_cluster_v31 --help
```

---

## 3. Worked Numeric Example: Class-Number-Free Closure of Fiber $$(16, 1)$$ [$$S = 257$$, $$h = 3$$]

To illustrate every step of the Tier III pipeline concretely on a non-UFD field, we trace the exact certificate stored in `Lean/proof_calculations/results/closure_fiber_16_1_Qsqrt257.json`:

1. **Fiber parameters and field:** Take $$u = 16, v = 1$$ ($$\gcd(16, 1) = 1$$, opposite parity). Then $$S = 16^2 + 1^2 = 257$$ (prime, $$257 \equiv 1 \pmod 4$$), so $$K = \mathbb{Q}(\sqrt{257})$$ has ring of integers $$\mathcal{O}_K = \mathbb{Z}[\theta]$$ with $$\theta^2 = \theta + 64$$ and non-trivial **class number $$h(257) = 3$$**.
2. **Rank-2 branch pinning on $$E_{C1} \sim_{\mathbb{Q}} E_5$$:** Here $$k = uv/2 = 8$$, $$c_0 = kS = 2056$$. The auxiliary curve $$E_{C1}$$ has $$\operatorname{rank}_{\mathbb{Q}} = 2$$ with verified independent generators
   $$P_{1, \mathrm{deg}} = \left(\frac{257}{4},\; \frac{990735}{8}\right) \;\; (\operatorname{sqfree}_{\mathbb{Q}} = 257), \qquad P_2 = \left(\frac{131469374677504}{3142823385601},\; \frac{569558191972978016346112}{5571600440816838401}\right) \;\; (\operatorname{sqfree}_{\mathbb{Q}} = 514).$$
   Together with $$T_0 = (0, 0)$$ ($$\operatorname{sqfree}_{\mathbb{Q}}(b_c) = 1$$), these generate the full 8-element quotient $$E_{C1}(\mathbb{Q})/2E_{C1}(\mathbb{Q})$$. Only the two cosets $$\{P_{1, \mathrm{deg}},\, P_{1, \mathrm{deg}} + T_0\}$$ have rational square-free part $$257$$, pinning $$L_3/L_1$$ in $$K^\times/(K^\times)^2$$ to a single Galois-conjugate pair regardless of $$h = 3$$.
3. **4-root elliptic cover and all-primes 2-Selmer + 6-way CT:** Clearing the square factor $$d_{\mathrm{sq}}^2 = 8^2 = 64$$ produces
   $$F_{f2} :\qquad Y^2 = X\bigl(X - 2228190 + 262140\theta\bigr)(X + 7710).$$
   Computing `bnfsunit` over all bad primes and checking simultaneous $$\mathbb{P}^3$$ local solubility yields exact $$|\operatorname{Sel}^2(F_{f2}/K)| = 32$$ (rank bound 3). A six-way audited quadratic Cassels–Tate pairing returns $$\langle d_A, d_B \rangle_{\mathrm{CT}} = -1$$ (`6-WAY AUDIT=1`), collapsing $$\operatorname{rank}_K(F_{f2}) = 3 - 2 = 1$$.
4. **Generator, torsion, and saturation:** Lifting degenerate $$T = 257$$ yields $$P_0 \in F_{f2}(K)$$, verified globally non-2-divisible on all four translates $$P_0 + T_j$$. The two split places above $$p = 11$$ ($$\theta \equiv 7, 5 \pmod{11}$$) give $$\#F_{f2}(\mathbb{F}_{11}) = 16$$ and $$12$$, so $$\gcd(16, 12) = 4 \implies F_{f2}(K)_{\mathrm{tors}} \cong (\mathbb{Z}/2\mathbb{Z})^2$$. Split primes $$p = 11$$ ($$\# = 12$$), $$p = 79$$ ($$\# = 80$$), and $$p = 89$$ ($$\# = 84$$) certify 3-, 5-, and 7-saturation of $$P_0$$.
5. **Principal inert CRT formal-group Chabauty:** Both $$p = 19$$ and $$p = 41$$ are inert in $$\mathbb{Q}(\sqrt{257})$$ (hence principal ideals even though $$h = 3$$!). Running mod-$$p^2$$ formal-group Chabauty gives:
   - $$p = 19$$: $$m = 30$$, $$u_0 = (0, 11)$$, open cosets `[[9, 21], [], [6, 14, 16, 24], [15]]`;
   - $$p = 41$$: $$m = 210$$, $$u_0 = (9, 17)$$, open cosets disjoint from $$p = 19$$ modulo $$\gcd(30, 210) = 30$$ across all four torsion cosets!
   Therefore no non-degenerate rational point exists on $$C_{16, 1}(\mathbb{Q})$$.
