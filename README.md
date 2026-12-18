# Perfect Cuboid v12.0 — Unconditional Closure for $$S \le 300$$ (71/71), Universal Rank-5 Theorem, Max Ostex Formula $$\mathrm{M_{os}}$$, and Pure-Core Lean 4 Formalization

**Author:** Max Ostex (Макс Остекс) — 2nd-year student, Institute of Civil Engineering, Vladimir State University (Строительный институт ВлГУ), 2026

A self-contained, machine-verified open research repository organized into **three clean top-level directories** (`EN/`, `RU/`, `Lean/`) for mathematicians, computer scientists, and independent verifiers.

- **Presentation Slides (16:9 PDF, 6 slides — viewable directly on GitHub):** [English Slide Deck (`EN/slides/Perfect_Cuboid_v120_Slides_EN.pdf`)](EN/slides/Perfect_Cuboid_v120_Slides_EN.pdf) | [Русская презентация (`RU/slides/Perfect_Cuboid_v120_Slides_RU.pdf`)](RU/slides/Perfect_Cuboid_v120_Slides_RU.pdf)
- **Step-by-Step Worked Proof of Formula $$\mathrm{M_{os}}$$:** [English (`EN/EXAMPLE_PROOF_EN.md`)](EN/EXAMPLE_PROOF_EN.md) | [Русский (`RU/ПРИМЕР_И_ДОКАЗАТЕЛЬСТВО_RU.md`)](RU/ПРИМЕР_И_ДОКАЗАТЕЛЬСТВО_RU.md)

---

## Visual Overview (Key Figures)

### 1. Computational Search Horizon (Sniper v3.1 vs. Prior Literature)
![Perfect Cuboid Computational Horizon](EN/figures/fig1_search_horizon.png)

### 2. Complete 71/71 Closure Map for $$S = u^2 + v^2 \le 300$$ (0 Tier-IV Residuals)
![Complete 71/71 Fiber Closure Map](EN/figures/fig2_fiber_closure_S300.png)

### 3. Global 2-Selmer Parity Census across All 233 Fundamental Fibers ($$S \le 1000$$)
![2-Selmer Parity Census](EN/figures/fig3_selmer_rank_distribution.png)

### 4. The Max Ostex Formula $$\mathrm{M_{os}}$$ (v12.0) — Four-Tier Pipeline & Lean 4 Verification
![Max Ostex Formula M_os Pipeline](EN/figures/fig4_mos_formula_pipeline.png)

---

## Repository Structure (`EN/`, `RU/`, `Lean/`)

| Folder | Contents |
| --- | --- |
| **`EN/`** | Complete English publication package: research paper (`PAPER_EN.md`, `PAPER_EN.tex`), worked example & proof of formula $$\mathrm{M_{os}}$$ (`EXAMPLE_PROOF_EN.md`), applications (`APPLICATIONS_EN.md`), reproducibility guide (`REPRODUCIBILITY_EN.md`), `SUMMARY_EN.md`, 4 figures at 300 DPI (`EN/figures/`), and 6-slide presentation PDF (`EN/slides/`). |
| **`RU/`** | Полный русскоязычный пакет: научная статья (`PAPER_RU.md`, `PAPER_RU.tex`), отдельный пример и доказательство по формуле $$\mathrm{M_{os}}$$ (`ПРИМЕР_И_ДОКАЗАТЕЛЬСТВО_RU.md`), `APPLICATIONS_RU.md`, `REPRODUCIBILITY_RU.md`, `SUMMARY_RU.md`, `ГИД_ДЛЯ_АВТОРА_МАКСА_ОСТЕКСА.md`, 4 иллюстрации 300 DPI (`RU/figures/`) и 6-слайдовая презентация PDF (`RU/slides/`). |
| **`Lean/`** | Complete formal & computational core: **12 pure-core Lean 4 v4.37.0 modules** (`Module21`, `Module23`–`Module33`, `PerfectCuboid.lean`, `lakefile.toml`, `lean-toolchain`, `verify_lean_all.py` — 12,174 lines, 152 axiom-checked theorems, 0 Mathlib, 0 `sorry`, 0 `native_decide`) plus **`Lean/proof_calculations/`** containing all Python / PARI/GP descent & Chabauty scripts (`analysis/`), C++20/OpenMP CRT sieving engine (`cpp/sniper_cluster_v31.cpp`), and verified JSON certificates (`results/`). |

---

## Headline Results (v12.0)

1. **100.000% Unconditional Closure for $$S = u^2 + v^2 \le 300$$ (71/71 coprime pairs, 68/68 fundamental fibers + 3 Saunderson squares):**
   Verified via the four-tier **Max Ostex Formula $$\mathrm{M_{os}}$$**: Tier 0 = 3, Tier I = 39 (57.35%), Tier II = 18 (26.47%), Tier III = 11 (16.18%, up to class number $$h = 4$$ and all 4 Rank $$10 = 2g$$ fibers), **Tier IV = 0 (0.00%)**.
2. **Universal $$S \to \infty$$ Theorems (`Lean/proof_calculations/results/universal_S_to_infinity_v120.json`):**
   - **Theorem A:** Five explicit polynomial rational points $$P_k(u, v)$$ + Rational Root Theorem + Mazur's theorem prove $$\operatorname{rank}_{\mathbb{Q}}(J(C_{u, v})) \ge 5 = g$$ for **every** coprime pair $$u > v \ge 1$$.
   - **Theorem B:** Exact global root-number census over all 233 fundamental fibers in $$S \le 1000$$ (238 coprime pairs): all 32 sign patterns in $$\{\pm 1\}^5$$ occur; **39/233 (16.74%)** fail Tier I unconditionally by 2-Selmer parity alone (12/233 = 5.15% with $$\sum \operatorname{sel}_2 \ge 10 = 2g$$).
3. **Pure-Core Lean 4 v4.37.0 Verification (`Lean/proof_calculations/results/lean_verification_v120.json`):**
   **12 modules, 12,174 lines, 152 axiom-checked theorems**, `0 Mathlib`, `0 sorry`, `0 native_decide`, `0` warnings, only `{propext, Classical.choice, Quot.sound}`, unified `lake build` PASS.
4. **Sniper v3.1 Computational Horizon (`Lean/proof_calculations/results/sniper_v31_campaigns_summary.json`):**
   Four sharded C++20/OpenMP CRT-folded campaigns reaching $$\log_{10}(g) = 25.5506$$ ($$g > 3.55 \times 10^{25}$$, +12.55 orders beyond $$10^{13}$$), 0 perfect cuboids found.

---

## Independent Verification (3 Minutes)

```bash
# 1. Verify cryptographic integrity of every file in the release
sha256sum -c SHA256SUMS_v120.txt

# 2. Verify all 12 pure-core Lean 4 v4.37.0 modules + unified lake build
export PATH="$HOME/.elan/bin:$PATH"
python3 Lean/verify_lean_all.py

# 3. Reproduce the final 5 band-300 closures & universal S -> infinity theorems
cd Lean/proof_calculations
python3 analysis/seal_final5_band300_v120.py
python3 analysis/prove_universal_S_to_infinity.py
cd ../..

# 4. Regenerate all 8 figures (300 DPI) & 6-slide EN/RU PDF decks
python3 Lean/proof_calculations/analysis/generate_figures_v120.py
python3 Lean/proof_calculations/analysis/generate_slides_v120.py
```

---

## Support Continued Open Research Toward $$S \to \infty$$ / Поддержка продолжения исследований

This entire project was built independently and free of charge, and every proof, certificate, and Lean 4 module is open to the world. I plan to continue pushing this problem further — scaling the $$\mathrm{M_{os}}$$ engine across $$300 < S \le 1000+$$, funding compute clusters for deep Sniper searches, and pursuing the theoretical road toward $$S \to \infty$$.

If you or your organization would like to sponsor compute time or independent student research:

- **Crypto — ETH / USDT (ERC-20 / Ethereum, Bybit):** `0x8f3ef5b4274360cdfb6c640ac20a9f458bd6c0d3`
- **Crypto — USDT (TRC-20 / Tron, Bybit):** `TN5KG3wUY5ktfwr9BL5XRNuULbm5Qhc3j5`
- **Direct Card / Bank Transfer (by request):** `If you would like to support the research via a card or bank transfer, please message me directly on Telegram (`@anza_kadze`) or Discord (`@yoh_liebert`).`
- **ЮMoney (сбор РФ):** yoomoney.ru/to/4100119626855153

*(All research outputs remain 100% open and freely verifiable regardless of sponsorship.)*
