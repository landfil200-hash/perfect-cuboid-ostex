#!/usr/bin/env python3
"""
Generate 6-slide 16:9 scientific presentation PDFs (EN & RU) for GitHub and talks:
  - EN/slides/Perfect_Cuboid_v120_Slides_EN.pdf
  - RU/slides/Perfect_Cuboid_v120_Slides_RU.pdf

Embeds the verified 300-DPI figures directly from EN/figures/ and RU/figures/.
"""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.image as mpimg
from matplotlib.patches import FancyBboxPatch
from matplotlib.backends.backend_pdf import PdfPages

PC_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WS_ROOT = os.path.dirname(os.path.dirname(PC_ROOT)) if os.path.basename(os.path.dirname(PC_ROOT)) == "Lean" else os.path.dirname(PC_ROOT)

PAL = {
    "navy":   "#0F172A",
    "blue":   "#1D4ED8",
    "teal":   "#0D9488",
    "amber":  "#D97706",
    "green":  "#059669",
    "red":    "#DC2626",
    "muted":  "#475569",
    "soft":   "#F8FAFC",
    "border": "#CBD5E1",
}

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "figure.facecolor": "white",
    "savefig.facecolor": "white",
})


def new_slide(slide_num, total_slides, header, footer):
    fig = plt.figure(figsize=(13.333, 7.5), dpi=200)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)
    ax.axis("off")
    # Top accent bar
    ax.add_patch(FancyBboxPatch((0, 8.84), 16, 0.16, boxstyle="square,pad=0", facecolor=PAL["blue"], edgecolor="none"))
    if header:
        ax.text(0.55, 8.42, header, fontsize=17.5, fontweight="bold", color=PAL["navy"], va="center", ha="left")
        ax.plot([0.55, 15.45], [8.06, 8.06], color=PAL["border"], linewidth=1.1)
    # Footer
    ax.plot([0.55, 15.45], [0.58, 0.58], color="#E2E8F0", linewidth=0.9)
    ax.text(0.55, 0.30, footer, fontsize=9.2, color=PAL["muted"], va="center", ha="left")
    ax.text(15.45, 0.30, f"{slide_num} / {total_slides}", fontsize=9.2, fontweight="bold", color=PAL["blue"], va="center", ha="right")
    return fig, ax


def draw_kpi(ax, x, y, w, h, big, label, sub, accent):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.06,rounding_size=0.18",
                                facecolor=PAL["soft"], edgecolor=accent, linewidth=1.8))
    ax.add_patch(FancyBboxPatch((x, y + h - 0.14), w, 0.14, boxstyle="round,pad=0,rounding_size=0.06",
                                facecolor=accent, edgecolor="none"))
    ax.text(x + w/2, y + h*0.64, big, fontsize=22, fontweight="bold", color=accent, ha="center", va="center")
    ax.text(x + w/2, y + h*0.34, label, fontsize=10.5, fontweight="bold", color=PAL["navy"], ha="center", va="center")
    ax.text(x + w/2, y + h*0.14, sub, fontsize=8.8, color=PAL["muted"], ha="center", va="center")


def build_deck(lang, save_preview_dir=None):
    is_ru = (lang == "RU")
    fig_dir = os.path.join(WS_ROOT, lang, "figures")
    out_dir = os.path.join(WS_ROOT, lang, "slides")
    os.makedirs(out_dir, exist_ok=True)
    pdf_path = os.path.join(out_dir, f"Perfect_Cuboid_v120_Slides_{lang}.pdf")

    footer = ("Max Ostex — Perfect Cuboid v12.0  |  Formula M_os  |  Pure-Core Lean 4 v4.37.0" if not is_ru else
              "Макс Остекс (Max Ostex) — Perfect Cuboid v12.0  |  Формула M_os  |  Чистое ядро Lean 4 v4.37.0")

    with PdfPages(pdf_path) as pdf:
        # ---- SLIDE 1: COVER ----
        fig, ax = new_slide(1, 6, None, footer)
        ax.add_patch(FancyBboxPatch((0.55, 5.15), 14.90, 3.30, boxstyle="round,pad=0.08,rounding_size=0.22",
                                    facecolor="#EFF6FF", edgecolor=PAL["blue"], linewidth=1.6))
        if not is_ru:
            ax.text(0.95, 7.85, "PERFECT CUBOID RESEARCH PROGRAM  •  RELEASE v12.0", fontsize=11,
                    fontweight="bold", color=PAL["blue"])
            ax.text(0.95, 6.95, "100% Unconditional Closure for S ≤ 300 (71/71),\nMax Ostex Formula M_os, Universal Rank ≥ 5 & Lean 4",
                    fontsize=22.5, fontweight="bold", color=PAL["navy"], linespacing=1.25, va="center")
            ax.text(0.95, 5.58, "Author: Max Ostex  (2nd-year student, Institute of Civil Engineering, VlSU)  •  2026\nOpen reproducible repository:  EN/   |   RU/   |   Lean/",
                    fontsize=11.5, color=PAL["muted"], linespacing=1.45)
            kpis = [
                ("71 / 71", "100% Closed for S ≤ 300", "68 fundamental + 3 squares, 0 Tier-IV", PAL["green"]),
                ("rank ≥ 5", "Universal Floor (S → ∞)", "5 polynomial points + Mazur ∀ u > v ≥ 1", PAL["red"]),
                ("3.55×10²⁵", "Sniper v3.1 Horizon", "log₁₀(g) = 25.55 (+12.55 orders), 0 cuboids", PAL["blue"]),
                ("152 Thms", "Pure-Core Lean 4 v4.37", "12 modules, 12,174 LOC, 0 sorry, 0 Mathlib", PAL["amber"]),
            ]
            note = "Scope: Global non-existence for S > 300 remains open; every result in v12.0 is independently reproducible via sha256sum and Lean 4."
        else:
            ax.text(0.95, 7.85, "ПРОГРАММА ИССЛЕДОВАНИЙ ИДЕАЛЬНОГО КУБОИДА  •  РЕЛИЗ v12.0", fontsize=11,
                    fontweight="bold", color=PAL["blue"])
            ax.text(0.95, 6.95, "100% безусловное закрытие S ≤ 300 (71/71),\nформула Макса Остекса M_os, ранг ≥ 5 и Lean 4",
                    fontsize=21.5, fontweight="bold", color=PAL["navy"], linespacing=1.25, va="center")
            ax.text(0.95, 5.58, "Автор: Макс Остекс / Max Ostex  (2 курс, Строительный институт ВлГУ)  •  2026\nОткрытый научный репозиторий для GitHub:  EN/   |   RU/   |   Lean/",
                    fontsize=11.5, color=PAL["muted"], linespacing=1.45)
            kpis = [
                ("71 / 71", "100% закрыто при S ≤ 300", "68 фундамент. + 3 кв. Сондерсона, 0 Ур. IV", PAL["green"]),
                ("ранг ≥ 5", "Универсальный порог", "5 полином. точек + Мазур для всех u > v ≥ 1", PAL["red"]),
                ("3.55×10²⁵", "Горизонт Sniper v3.1", "log₁₀(g) = 25.55 (+12.55 порядка), 0 кубоидов", PAL["blue"]),
                ("152 теоремы", "Чистое ядро Lean 4", "12 модулей, 12 174 строк, 0 sorry, 0 Mathlib", PAL["amber"]),
            ]
            note = "Границы: глобальная гипотеза при S > 300 остаётся открытой; все результаты v12.0 воспроизводятся за 3 минуты через Lean 4 и SHA-256."

        for i, (big, lbl, sub, col) in enumerate(kpis):
            draw_kpi(ax, 0.55 + i*3.80, 1.85, 3.50, 2.85, big, lbl, sub, col)
        ax.text(8.0, 1.15, note, fontsize=10.0, color=PAL["muted"], ha="center", va="center",
                bbox=dict(boxstyle="round,pad=0.35", facecolor="#F8FAFC", edgecolor=PAL["border"], lw=0.9))
        pdf.savefig(fig)
        if save_preview_dir:
            fig.savefig(os.path.join(save_preview_dir, f"slide1_{lang}.png"), dpi=140)
        plt.close(fig)

        # ---- SLIDES 2–5: EMBEDDED 300-DPI FIGURES + TAKEAWAY STRIP ----
        fig_slides = [
            (
                2,
                "fig1_search_horizon.png",
                "1. Computational Horizon: Sniper v3.1 vs. Prior Literature" if not is_ru else "1. Вычислительный горизонт: Sniper v3.1 и литература",
                "C++20/OpenMP CRT-folded local bitmasks + 256-bit arithmetic: 2.175×10¹⁶ blind-equivalent checks, peak log₁₀(g) = 25.5506 (g > 3.55×10²⁵), 0 cuboids."
                if not is_ru else
                "C++20/OpenMP CRT-свёртка L2-битовых масок + 256-бит арифметика: 2.175×10¹⁶ эквивалентных проверок, пик log₁₀(g) = 25.5506 (g > 3.55×10²⁵), 0 кубоидов."
            ),
            (
                3,
                "fig2_fiber_closure_S300.png",
                "2. Complete Unconditional Closure for S = u² + v² ≤ 300 (71/71)" if not is_ru else "2. Полное безусловное закрытие S = u² + v² ≤ 300 (71/71)",
                "Final 5 v12.0 closures: (13,9) Rank 10=2g via ramified-2 Q(√10); (15,7) h=4 via p=19; (13,10) 22-digit mod-69 LLL + conj_swap; (14,9) 8/8 cells; (12,11) h=2 CRT."
                if not is_ru else
                "Финальные 5 закрытий v12.0: (13,9) ранг 10=2g в Q(√10); (15,7) h=4 при p=19; (13,10) 22-значный LLL-69 + conj_swap; (14,9) 8/8 клеток; (12,11) h=2 CRT."
            ),
            (
                4,
                "fig3_selmer_rank_distribution.png",
                "3. Universal Rank ≥ 5 (S → ∞) & 233-Fiber Parity Census (S ≤ 1000)" if not is_ru else "3. Универсальный ранг ≥ 5 (S → ∞) и перепись 233 волокон (S ≤ 1000)",
                "Theorem A proves rank_Q(J) ≥ 5 = g for EVERY coprime pair. Theorem B: all 32 sign patterns occur in S ≤ 1000; 39/233 (16.74%) unconditionally require Tiers II–III."
                if not is_ru else
                "Теорема A: rank_Q(J) ≥ 5 = g для КАЖДОЙ пары u > v ≥ 1. Теорема B: все 32 комбинации знаков в S ≤ 1000; 39/233 (16.74%) структурно требуют Уровней II–III."
            ),
            (
                5,
                "fig4_mos_formula_pipeline.png",
                "4. The Max Ostex Formula M_os (v12.0) — Four-Tier Pipeline" if not is_ru else "4. Формула Макса Остекса M_os (v12.0) — 4-уровневый конвейер",
                "M_os routes obstructed fibers systematically from Q-QC (Tier I) to Q(i) symplectic CT+LLL (Tier II) and class-number-free Q(√D) (Tier III) → 0/71 Tier-IV residuals."
                if not is_ru else
                "Формула M_os системно переводит трудные волокна из Q-QC (Ур. I) в Q(i) КТ+LLL (Ур. II) и Q(√D) с любым h ≥ 1 (Ур. III) → 0/71 остатков Уровня IV."
            ),
        ]
        for snum, fname, hdr, takeaway in fig_slides:
            fig, ax = new_slide(snum, 6, hdr, footer)
            img = mpimg.imread(os.path.join(fig_dir, fname))
            # Fit cleanly inside [0.55..15.45] x [1.65..7.90] preserving aspect ratio
            ih, iw = img.shape[:2]
            box_w, box_h = 14.8, 6.15
            scale = min(box_w / iw, box_h / ih)
            w_draw, h_draw = iw * scale, ih * scale
            x0 = 8.0 - w_draw / 2
            y0 = 4.78 - h_draw / 2
            ax_img = fig.add_axes([x0 / 16.0, y0 / 9.0, w_draw / 16.0, h_draw / 9.0])
            ax_img.imshow(img)
            ax_img.axis("off")
            ax.text(8.0, 1.12, takeaway, fontsize=9.8, fontweight="bold", color=PAL["navy"], ha="center", va="center",
                    bbox=dict(boxstyle="round,pad=0.35", facecolor="#EFF6FF", edgecolor=PAL["blue"], lw=1.0))
            pdf.savefig(fig)
            plt.close(fig)

        # ---- SLIDE 6: LEAN 4 VERIFICATION + ROADMAP TO S -> INFINITY ----
        hdr6 = ("5. Pure-Core Lean 4 v4.37.0 Verification & Roadmap to S → ∞" if not is_ru else
                "5. Верификация в чистом ядре Lean 4 v4.37.0 и путь к S → ∞")
        fig, ax = new_slide(6, 6, hdr6, footer)

        # Left card: Lean 4
        ax.add_patch(FancyBboxPatch((0.55, 1.35), 7.20, 6.35, boxstyle="round,pad=0.06,rounding_size=0.20",
                                    facecolor="#F0FDF4", edgecolor=PAL["green"], linewidth=1.6))
        if not is_ru:
            ax.text(0.90, 7.25, "Independent Machine Judge: Pure-Core Lean 4", fontsize=13.5, fontweight="bold", color=PAL["green"])
            left_lines = [
                "• 12 modules (Module21, Module23–Module33)",
                "• 12,174 lines of pure Lean 4 v4.37.0 code",
                "• 152 axiom-checked theorems — unified lake build PASS",
                "• 0 Mathlib, 0 sorry, 0 native_decide, 0 warnings",
                "• Only standard axioms: {propext, Classical.choice, Quot.sound}",
                "",
                "Module33.lean (627 LOC, 9 theorems, 3.67 s):",
                "  ✓ All 5 final band-300 closures (incl. 22-digit LLL-69 P₀)",
                "  ✓ Universal ∀ u v : Int curve identities (5 polynomial points)",
                "  ✓ Homogeneous Rational Root obstruction (pure core)",
                "  ✓ Bijective 71/71 S ≤ 300 ledger & 238-pair S ≤ 1000 census",
                "",
                "Verify locally in 3 minutes:",
                "  sha256sum -c SHA256SUMS_v120.txt",
                "  python3 Lean/verify_lean_all.py",
            ]
        else:
            ax.text(0.90, 7.25, "Независимый судья: чистое ядро Lean 4 v4.37.0", fontsize=13.5, fontweight="bold", color=PAL["green"])
            left_lines = [
                "• 12 модулей (Module21, Module23–Module33)",
                "• 12 174 строки чистого кода Lean 4 v4.37.0",
                "• 152 аксиоматически проверенные теоремы — lake build PASS",
                "• 0 Mathlib, 0 sorry, 0 native_decide, 0 предупреждений",
                "• Только стандартные аксиомы {propext, Classical.choice, Quot.sound}",
                "",
                "Module33.lean (627 строк, 9 теорем, 3.67 с):",
                "  ✓ Все 5 финальных закрытий (вкл. 22-значный LLL-69 P₀)",
                "  ✓ Универсальные ∀ u v : Int тождества 5 полиномиальных точек",
                "  ✓ Однородное препятствие теоремы о рациональных корнях",
                "  ✓ Биективный реестр 71/71 (S ≤ 300) и перепись S ≤ 1000",
                "",
                "Проверка на любом ноутбуке за 3 минуты:",
                "  sha256sum -c SHA256SUMS_v120.txt",
                "  python3 Lean/verify_lean_all.py",
            ]
        ax.text(0.90, 6.75, "\n".join(left_lines), fontsize=9.8, color=PAL["navy"], va="top", linespacing=1.42)

        # Right card: Roadmap to S -> infinity
        ax.add_patch(FancyBboxPatch((8.25, 1.35), 7.20, 6.35, boxstyle="round,pad=0.06,rounding_size=0.20",
                                    facecolor="#EFF6FF", edgecolor=PAL["blue"], linewidth=1.6))
        if not is_ru:
            ax.text(8.60, 7.25, "Next Frontiers: Toward S ≤ 1000 & S → ∞", fontsize=13.5, fontweight="bold", color=PAL["blue"])
            right_lines = [
                "1. Automated M_os Engine for 300 < S ≤ 1000:",
                "   • 162 remaining fundamental fibers above S = 300",
                "   • Scaling class-number-free bnfsunit + LLL mod-N sieves",
                "   • Testing whether Tier-IV residuals stay 0 beyond S = 300",
                "",
                "2. Deep Sniper v3.2 Compute Runs:",
                "   • GPU / multi-node CRT sweeps pushing past g > 10²⁸",
                "",
                "3. Theoretical Bridge to S → ∞:",
                "   • Uniform / inductive control of M_os Tiers I–III ranks",
                "   • Parametric Chabauty–Kim covers over the cuboid surface",
                "",
                "4. Open Collaboration & Sponsorship:",
                "   • Clean 3-folder GitHub repo: EN/  |  RU/  |  Lean/",
                "   • Step-by-step worked proofs in EN/EXAMPLE_PROOF_EN.md",
            ]
        else:
            ax.text(8.60, 7.25, "Следующие рубежи: к S ≤ 1000 и S → ∞", fontsize=13.5, fontweight="bold", color=PAL["blue"])
            right_lines = [
                "1. Автоматизация формулы M_os для 300 < S ≤ 1000:",
                "   • 162 оставшихся фундаментальных волокна выше S = 300",
                "   • Масштабирование bnfsunit (любое h) + LLL-решёт mod N",
                "   • Проверка, остаётся ли Уровень IV пустым за S = 300",
                "",
                "2. Вычислительные кампании Sniper v3.2:",
                "   • Кластерные CRT-пробеги за рубеж g > 10²⁸",
                "",
                "3. Теоретический прорыв к бесконечности S → ∞:",
                "   • Равномерный контроль рангов по Уровням I–III",
                "   • Параметрические накрытия поверхности кубоидов",
                "",
                "4. Открытая наука и поддержка проекта:",
                "   • Репозиторий в 3 папках: EN/  |  RU/  |  Lean/",
                "   • Разбор на числах: RU/ПРИМЕР_И_ДОКАЗАТЕЛЬСТВО_RU.md",
            ]
        ax.text(8.60, 6.75, "\n".join(right_lines), fontsize=9.8, color=PAL["navy"], va="top", linespacing=1.42)

        pdf.savefig(fig)
        if save_preview_dir:
            fig.savefig(os.path.join(save_preview_dir, f"slide6_{lang}.png"), dpi=140)
        plt.close(fig)

    print(f"[{lang}] Generated 6-slide 16:9 presentation PDF: {pdf_path}")


def main():
    preview_dir = "/tmp/slides_preview"
    os.makedirs(preview_dir, exist_ok=True)
    for lang in ("EN", "RU"):
        build_deck(lang, save_preview_dir=preview_dir)


if __name__ == "__main__":
    main()
