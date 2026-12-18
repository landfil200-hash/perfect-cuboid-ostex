/-
  Module 21: Complete Fermat Infinite Descent for Saunderson Perfect Cuboids
  Pure-core Lean 4 (no Mathlib, no sorry, no axiom, no native_decide).

  Main results:
  1. `saunderson_sum_sq_factorization`:
       (u*(4*v^2 - w^2))^2 + (v*(4*u^2 - w^2))^2 + (4*u*v*w)^2
         = (u^2 + v^2) * (16*u^2*v^2 + w^4)
  2. `exists_nontrivial_d1_without_saunderson`:
       Explicit witness (u,v,w,X,Y) = (21,20,15,29,1695) proving the standalone
       d=1 system {u^2+v^2 = X^2, w^4+(4uv)^2 = Y^2, gcd = 1} HAS solutions
       (yielding face cuboids with non-square a^2+b^2) when u^2+v^2 = w^2 is omitted.
  3. `quartic_18_no_nontrivial_solution`:
       For all u, v, Y : Nat with u > 0 and v > 0,
       u^4 + 18*u^2*v^2 + v^4 ≠ Y^2.
  4. `saunderson_no_perfect_cuboid`:
       For all u, v, w, g : Nat with u > 0, v > 0, w > 0 and u^2 + v^2 = w^2,
       (u^2 + v^2) * (16*u^2*v^2 + w^4) ≠ g^2  (and w^4 + (4*u*v)^2 ≠ Y^2).
-/

namespace Module21

/-! ## Section 1: Pure-Core GCD, Primes, Coprime Squares & Squarefree Part -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem exists_prime_dvd : ∀ n : Nat, n ≥ 2 → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn
  by_cases hprim : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
  · exact ⟨n, ⟨hn, hprim⟩, Nat.dvd_refl n⟩
  · have hcomp : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      have : ¬ ∀ d, d ∣ n → d = 1 ∨ d = n := hprim
      -- constructive search for a proper divisor using bounded check
      have hsearch : ∀ k, k ≤ n → (∃ d, 2 ≤ d ∧ d < k ∧ d ∣ n) ∨ (∀ d, 2 ≤ d → d < k → ¬ (d ∣ n)) := by
        intro k
        induction k with
        | zero => intro _; right; intro d h2 hlt; omega
        | succ k ihk =>
          intro hle
          rcases ihk (by omega) with ⟨d, hd2, hdlt, hdd⟩ | hall
          · exact Or.inl ⟨d, hd2, by omega, hdd⟩
          · by_cases hk2 : 2 ≤ k
            · by_cases hkd : k ∣ n
              · exact Or.inl ⟨k, hk2, by omega, hkd⟩
              · right
                intro d hd2 hdlt
                by_cases hdk : d = k
                · subst hdk; exact hkd
                · exact hall d hd2 (by omega)
            · right
              intro d hd2 hdlt
              omega
      rcases hsearch n (Nat.le_refl n) with ⟨d, hd2, hdlt, hdd⟩ | hall
      · exact ⟨d, hdd, by omega, by omega⟩
      · exfalso
        apply hprim
        intro d hdn
        have hpos : d > 0 := Nat.pos_of_dvd_of_pos hdn (by omega)
        have hle : d ≤ n := Nat.le_of_dvd (by omega) hdn
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases hdn' : d = n
          · exact Or.inr hdn'
          · exact False.elim (hall d (by omega) (by omega) hdn)
    rcases hcomp with ⟨d, hdn, hd1, hdn'⟩
    have hdpos : d > 0 := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
    have hdlt : d < n := by omega
    have hd2 : d ≥ 2 := by omega
    rcases ih d hdlt hd2 with ⟨p, hp, hpd⟩
    exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩

theorem coprime_dvd_of_dvd_mul_left {p a b : Nat} (hcop : Nat.gcd p a = 1) (hdvd : p ∣ a * b) : p ∣ b := by
  have h1 : Nat.gcd (p * b) (a * b) = Nat.gcd p a * b := Nat.gcd_mul_right p b a
  rw [hcop, Nat.one_mul] at h1
  have h2 : p ∣ p * b := Nat.dvd_mul_right p b
  have h3 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd h2 hdvd
  rw [h1] at h3
  exact h3

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg with h1 | hp'
  · exact Or.inr (coprime_dvd_of_dvd_mul_left h1 hdvd)
  · left
    rw [← hp']
    exact Nat.gcd_dvd_right p a

theorem prime_dvd_of_dvd_sq {p a : Nat} (hp : IsPrime p) (h : p ∣ a * a) : p ∣ a := by
  rcases prime_dvd_mul hp h with h1 | h1 <;> exact h1

theorem coprime_mul_right {a b c : Nat} (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  apply Classical.byContradiction; intro hne
  have hg_pos : Nat.gcd a (b * c) > 0 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [Nat.gcd_zero_left] at hb; subst hb
      rw [Nat.gcd_zero_left] at hc; subst hc
      simp at hne
    · exact Nat.gcd_pos_of_pos_left _ ha
  have hge2 : Nat.gcd a (b * c) ≥ 2 := by omega
  rcases exists_prime_dvd _ hge2 with ⟨p, hp, hpg⟩
  have hpa : p ∣ a := Nat.dvd_trans hpg (Nat.gcd_dvd_left a (b * c))
  have hpbc : p ∣ b * c := Nat.dvd_trans hpg (Nat.gcd_dvd_right a (b * c))
  rcases prime_dvd_mul hp hpbc with hpb | hpc
  · have : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hb] at this
    have := Nat.le_of_dvd (by omega) this
    have := hp.1
    omega
  · have : p ∣ Nat.gcd a c := Nat.dvd_gcd hpa hpc
    rw [hc] at this
    have := Nat.le_of_dvd (by omega) this
    have := hp.1
    omega

theorem gcd_sq (a b : Nat) : Nat.gcd (a * a) (b * b) = Nat.gcd a b * Nat.gcd a b := by
  rcases Nat.eq_zero_or_pos (Nat.gcd a b) with hg0 | hgpos
  · have ha0 : a = 0 := by
      have : a = 0 ∧ b = 0 := Nat.gcd_eq_zero_iff.mp hg0
      exact this.1
    have hb0 : b = 0 := by
      have : a = 0 ∧ b = 0 := Nat.gcd_eq_zero_iff.mp hg0
      exact this.2
    subst ha0; subst hb0; simp
  · let g := Nat.gcd a b
    obtain ⟨a1, ha1⟩ := Nat.gcd_dvd_left a b
    obtain ⟨b1, hb1⟩ := Nat.gcd_dvd_right a b
    have hcop : Nat.gcd a1 b1 = 1 := by
      have hmul : Nat.gcd (g * a1) (g * b1) = g * Nat.gcd a1 b1 := Nat.gcd_mul_left g a1 b1
      rw [← ha1, ← hb1] at hmul
      have hgg : g * 1 = g * Nat.gcd a1 b1 := by simpa [g] using hmul
      exact (Nat.mul_left_cancel hgpos hgg).symm
    have hcop_sq : Nat.gcd (a1 * a1) (b1 * b1) = 1 := by
      have h1 : Nat.gcd a1 (b1 * b1) = 1 := coprime_mul_right hcop hcop
      have h2 : Nat.gcd (b1 * b1) a1 = 1 := by rw [Nat.gcd_comm]; exact h1
      have h3 : Nat.gcd (b1 * b1) (a1 * a1) = 1 := coprime_mul_right h2 h2
      rw [Nat.gcd_comm]; exact h3
    have haa : a * a = (g * g) * (a1 * a1) := by
      rw [ha1]; grind
    have hbb : b * b = (g * g) * (b1 * b1) := by
      rw [hb1]; grind
    rw [haa, hbb, Nat.gcd_mul_left, hcop_sq, Nat.mul_one]

theorem coprime_mul_eq_sq {r s b : Nat} (hcop : Nat.gcd r s = 1) (heq : r * s = b * b) :
    ∃ m n : Nat, r = m * m ∧ s = n * n := by
  refine ⟨Nat.gcd r b, Nat.gcd s b, ?_, ?_⟩
  · have h1 : Nat.gcd r b * Nat.gcd r b = Nat.gcd (r * r) (b * b) := (gcd_sq r b).symm
    rw [h1, ← heq, Nat.gcd_mul_left, hcop, Nat.mul_one]
  · have h1 : Nat.gcd s b * Nat.gcd s b = Nat.gcd (s * s) (b * b) := (gcd_sq s b).symm
    rw [h1, ← heq, Nat.mul_comm r s, Nat.gcd_mul_left, Nat.gcd_comm s r, hcop, Nat.mul_one]

def Squarefree (d : Nat) : Prop :=
  d > 0 ∧ ∀ k : Nat, k > 1 → ¬ (k * k ∣ d)

theorem squarefree_decomp : ∀ n : Nat, n > 0 → ∃ d z : Nat, Squarefree d ∧ z > 0 ∧ n = d * (z * z) := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn
  have hsearch : ∀ bound, (∃ k, 2 ≤ k ∧ k < bound ∧ k * k ∣ n) ∨ (∀ k, 2 ≤ k → k < bound → ¬ (k * k ∣ n)) := by
    intro bound
    induction bound with
    | zero => right; intro k _ hlt; omega
    | succ b ihb =>
      rcases ihb with ⟨k, hk2, hklt, hkd⟩ | hall
      · exact Or.inl ⟨k, hk2, by omega, hkd⟩
      · by_cases hb2 : 2 ≤ b
        · by_cases hbd : b * b ∣ n
          · exact Or.inl ⟨b, hb2, by omega, hbd⟩
          · right
            intro k hk2 hklt
            by_cases hkb : k = b
            · subst hkb; exact hbd
            · exact hall k hk2 (by omega)
        · right; intro k hk2 hklt; omega
  rcases hsearch (n + 1) with ⟨k, hk2, _, hkd⟩ | hall
  · obtain ⟨m, hm⟩ := hkd
    have hmpos : m > 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hmp
      · simp at hm; omega
      · exact hmp
    have hkk : k * k ≥ 4 := Nat.mul_le_mul hk2 hk2
    have hmlt : m < n := by
      have : 4 * m ≤ k * k * m := Nat.mul_le_mul_right m hkk
      omega
    rcases ih m hmlt hmpos with ⟨d, z, hdsf, hzpos, hmeq⟩
    refine ⟨d, k * z, hdsf, Nat.mul_pos (by omega) hzpos, ?_⟩
    rw [hm, hmeq]
    grind
  · refine ⟨n, 1, ⟨hn, ?_⟩, by omega, by simp⟩
    intro k hk1 hkd
    have hk_le : k ≤ n := by
      have hkle : k * k ≤ n := Nat.le_of_dvd hn hkd
      have hk1' : k ≤ k * k := Nat.le_mul_self k
      omega
    exact hall k (by omega) (by omega) hkd

theorem squarefree_of_dvd {d e : Nat} (hd : Squarefree d) (he : e > 0) (hdvd : e ∣ d) : Squarefree e :=
  ⟨he, fun k hk hkk => hd.2 k hk (Nat.dvd_trans hkk hdvd)⟩

theorem squarefree_mul_coprime {a b : Nat} (ha : Squarefree a) (hb : Squarefree b)
    (hcop : Nat.gcd a b = 1) : Squarefree (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, ?_⟩
  intro k hk1 hkk
  rcases exists_prime_dvd k (by omega) with ⟨p, hp, hpk⟩
  have hpp : p * p ∣ a * b := Nat.dvd_trans (Nat.mul_dvd_mul hpk hpk) hkk
  have hpa_or_b : p ∣ a ∨ p ∣ b := prime_dvd_mul hp (Nat.dvd_trans (Nat.dvd_mul_right p p) hpp)
  rcases hpa_or_b with hpa | hpb
  · have hcop_pb : Nat.gcd (p * p) b = 1 := by
      have h1 : Nat.gcd p b = 1 := by
        rcases hp.2 (Nat.gcd p b) (Nat.gcd_dvd_left p b) with h1 | hp'
        · exact h1
        · exfalso
          have hpb : p ∣ b := by rw [← hp']; exact Nat.gcd_dvd_right p b
          have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
          rw [hcop] at hpg
          have := Nat.le_of_dvd (by omega) hpg
          have := hp.1
          omega
      rw [Nat.gcd_comm]
      have := coprime_mul_right (by rw [Nat.gcd_comm]; exact h1) (by rw [Nat.gcd_comm]; exact h1)
      exact this
    have hppa : p * p ∣ a := by
      rw [Nat.mul_comm a b] at hpp
      exact coprime_dvd_of_dvd_mul_left hcop_pb hpp
    exact ha.2 p (by have := hp.1; omega) hppa
  · have hcop_pa : Nat.gcd (p * p) a = 1 := by
      have h1 : Nat.gcd p a = 1 := by
        rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
        · exact h1
        · exfalso
          have hpa : p ∣ a := by rw [← hp']; exact Nat.gcd_dvd_right p a
          have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
          rw [hcop] at hpg
          have := Nat.le_of_dvd (by omega) hpg
          have := hp.1
          omega
      rw [Nat.gcd_comm]
      exact coprime_mul_right (by rw [Nat.gcd_comm]; exact h1) (by rw [Nat.gcd_comm]; exact h1)
    have hppb : p * p ∣ b := coprime_dvd_of_dvd_mul_left hcop_pa hpp
    exact hb.2 p (by have := hp.1; omega) hppb

theorem squarefree_eq_of_mul_sq {a b x y : Nat} (ha : Squarefree a) (hb : Squarefree b)
    (hx : x > 0) (hy : y > 0) (heq : a * (x * x) = b * (y * y)) : a = b := by
  let g := Nat.gcd a b
  have hgpos : g > 0 := Nat.gcd_pos_of_pos_left b ha.1
  obtain ⟨a1, ha1⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b1, hb1⟩ := Nat.gcd_dvd_right a b
  have hcop_ab : Nat.gcd a1 b1 = 1 := by
    have hmul := Nat.gcd_mul_left g a1 b1
    rw [← ha1, ← hb1] at hmul
    exact (Nat.mul_left_cancel hgpos (by simpa [g] using hmul)).symm
  have ha1_pos : a1 > 0 := by rcases Nat.eq_zero_or_pos a1 with rfl | h; simp at ha1; have := ha.1; omega; exact h
  have hb1_pos : b1 > 0 := by rcases Nat.eq_zero_or_pos b1 with rfl | h; simp at hb1; have := hb.1; omega; exact h
  have ha1_sf : Squarefree a1 := squarefree_of_dvd ha ha1_pos ⟨g, by rw [ha1, Nat.mul_comm]⟩
  have hb1_sf : Squarefree b1 := squarefree_of_dvd hb hb1_pos ⟨g, by rw [hb1, Nat.mul_comm]⟩
  let h := Nat.gcd x y
  have hhpos : h > 0 := Nat.gcd_pos_of_pos_left y hx
  obtain ⟨x1, hx1⟩ := Nat.gcd_dvd_left x y
  obtain ⟨y1, hy1⟩ := Nat.gcd_dvd_right x y
  have hcop_xy : Nat.gcd x1 y1 = 1 := by
    have hmul := Nat.gcd_mul_left h x1 y1
    rw [← hx1, ← hy1] at hmul
    exact (Nat.mul_left_cancel hhpos (by simpa [h] using hmul)).symm
  have hcop_xy_sq : Nat.gcd (x1 * x1) (y1 * y1) = 1 := by
    have h1 := coprime_mul_right hcop_xy hcop_xy
    have h2 := coprime_mul_right (by rw [Nat.gcd_comm]; exact h1) (by rw [Nat.gcd_comm]; exact h1)
    rw [Nat.gcd_comm]; exact h2
  have heq1 : a1 * (x1 * x1) = b1 * (y1 * y1) := by
    have hgh : g * (h * h) > 0 := Nat.mul_pos hgpos (Nat.mul_pos hhpos hhpos)
    apply Nat.mul_left_cancel hgh
    have hl : g * (h * h) * (a1 * (x1 * x1)) = a * (x * x) := by rw [ha1, hx1]; grind
    have hr : g * (h * h) * (b1 * (y1 * y1)) = b * (y * y) := by rw [hb1, hy1]; grind
    rw [hl, hr, heq]
  have hy1_sq_dvd_a1 : y1 * y1 ∣ a1 := by
    have hd : y1 * y1 ∣ a1 * (x1 * x1) := ⟨b1, by rw [heq1, Nat.mul_comm]⟩
    rw [Nat.mul_comm a1 (x1 * x1)] at hd
    exact coprime_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hcop_xy_sq) hd
  have hx1_sq_dvd_b1 : x1 * x1 ∣ b1 := by
    have hd : x1 * x1 ∣ b1 * (y1 * y1) := ⟨a1, by rw [← heq1, Nat.mul_comm]⟩
    rw [Nat.mul_comm b1 (y1 * y1)] at hd
    exact coprime_dvd_of_dvd_mul_left hcop_xy_sq hd
  have hy1_pos : y1 > 0 := by rcases Nat.eq_zero_or_pos y1 with rfl | hp; simp at hy1; omega; exact hp
  have hx1_pos : x1 > 0 := by rcases Nat.eq_zero_or_pos x1 with rfl | hp; simp at hx1; omega; exact hp
  have hy1_eq1 : y1 = 1 := by
    apply Classical.byContradiction; intro hne
    exact ha1_sf.2 y1 (by omega) hy1_sq_dvd_a1
  have hx1_eq1 : x1 = 1 := by
    apply Classical.byContradiction; intro hne
    exact hb1_sf.2 x1 (by omega) hx1_sq_dvd_b1
  subst hy1_eq1; subst hx1_eq1
  simp at heq1
  calc a = g * a1 := ha1
    _ = g * b1 := by rw [heq1]
    _ = b := hb1.symm

theorem exact_prime_pow (p : Nat) (hp : IsPrime p) :
    ∀ n : Nat, n > 0 → ∃ k r : Nat, r > 0 ∧ ¬ (p ∣ r) ∧ n = p ^ k * r := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn
  by_cases hpd : p ∣ n
  · obtain ⟨m, hm⟩ := hpd
    have hmpos : m > 0 := by rcases Nat.eq_zero_or_pos m with rfl | h; simp at hm; omega; exact h
    have hp2 : p ≥ 2 := hp.1
    have hmlt : m < n := by
      have : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp2
      omega
    rcases ih m hmlt hmpos with ⟨k, r, hrpos, hpr, hmeq⟩
    refine ⟨k + 1, r, hrpos, hpr, ?_⟩
    rw [hm, hmeq, Nat.pow_succ]
    grind
  · exact ⟨0, n, hn, hpd, by simp⟩

theorem prime_pow_dvd_of_coprime_mul {p k a b : Nat} (hp : IsPrime p) (hpa : ¬ (p ∣ a))
    (hdvd : p ^ k ∣ a * b) : p ^ k ∣ b := by
  have hcop : ∀ m, Nat.gcd (p ^ m) a = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have h1 : Nat.gcd p a = 1 := by
        rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
        · exact h1
        · exfalso; apply hpa; rw [← hp']; exact Nat.gcd_dvd_right p a
      rw [Nat.pow_succ, Nat.gcd_comm]
      exact coprime_mul_right (by rw [Nat.gcd_comm]; exact ihm) (by rw [Nat.gcd_comm]; exact h1)
  exact coprime_dvd_of_dvd_mul_left (hcop k) hdvd

theorem squarefree_only_2_5 {d : Nat} (hd : Squarefree d)
    (h : ∀ p : Nat, IsPrime p → p ∣ d → p = 2 ∨ p = 5) :
    d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 10 := by
  have hp2 : IsPrime 2 := ⟨by omega, fun x hx => by
    have hxpos : x > 0 := Nat.pos_of_dvd_of_pos hx (by omega)
    have hxle : x ≤ 2 := Nat.le_of_dvd (by omega) hx
    omega⟩
  have hp5 : IsPrime 5 := ⟨by omega, fun x hx => by
    have hxpos : x > 0 := Nat.pos_of_dvd_of_pos hx (by omega)
    have hxle : x ≤ 5 := Nat.le_of_dvd (by omega) hx
    obtain ⟨q, hq⟩ := hx
    have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega⟩
  rcases exact_prime_pow 2 hp2 d hd.1 with ⟨a, r1, hr1pos, h2r1, hd1⟩
  rcases exact_prime_pow 5 hp5 r1 hr1pos with ⟨b, r, hrpos, h5r, hr1⟩
  have ha_le1 : a ≤ 1 := by
    apply Classical.byContradiction; intro hge
    have h4 : 2 * 2 ∣ 2 ^ a := by
      have ha2 : a ≥ 2 := by omega
      obtain ⟨t, ht⟩ : ∃ t, a = t + 2 := ⟨a - 2, by omega⟩
      subst ht
      refine ⟨2 ^ t, ?_⟩
      simp [Nat.pow_succ]; grind
    exact hd.2 2 (by omega) (Nat.dvd_trans h4 ⟨r1, hd1⟩)
  have hb_le1 : b ≤ 1 := by
    apply Classical.byContradiction; intro hge
    have h25 : 5 * 5 ∣ 5 ^ b := by
      have hb2 : b ≥ 2 := by omega
      obtain ⟨t, ht⟩ : ∃ t, b = t + 2 := ⟨b - 2, by omega⟩
      subst ht
      refine ⟨5 ^ t, ?_⟩
      simp [Nat.pow_succ]; grind
    have h25r1 : 5 * 5 ∣ r1 := Nat.dvd_trans h25 ⟨r, hr1⟩
    exact hd.2 5 (by omega) (Nat.dvd_trans h25r1 ⟨2 ^ a, by rw [hd1, Nat.mul_comm]⟩)
  have hr_eq1 : r = 1 := by
    apply Classical.byContradiction; intro hne
    have hrge2 : r ≥ 2 := by omega
    rcases exists_prime_dvd r hrge2 with ⟨p, hp, hpr⟩
    have hpr1 : p ∣ r1 := Nat.dvd_trans hpr ⟨5 ^ b, by rw [hr1, Nat.mul_comm]⟩
    have hpd : p ∣ d := Nat.dvd_trans hpr1 ⟨2 ^ a, by rw [hd1, Nat.mul_comm]⟩
    rcases h p hp hpd with rfl | rfl
    · exact h2r1 hpr1
    · exact h5r hpr
  subst hr_eq1
  rw [hr1, Nat.mul_one] at hd1
  have : a = 0 ∨ a = 1 := by omega
  have : b = 0 ∨ b = 1 := by omega
  rcases ‹a = 0 ∨ a = 1› with rfl | rfl <;> rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;> simp at hd1 <;> omega

/-! ## Section 2: Squarefree Parts of (N1, N2, N3) & Local Obstructions -/

theorem prime_not_dvd_d_triple
    {N1 N2 N3 u v d1 d2 d3 z1 z2 z3 p : Nat}
    (hv : v > 0) (hu : u > 0) (hcop : Nat.gcd u v = 1)
    (h12 : N1 = N2 + 4 * (v * v))
    (h23 : N2 = N3 + v * v)
    (hprod : N2 * N3 = u * u * N1)
    (hN1 : N1 = d1 * (z1 * z1)) (hN2 : N2 = d2 * (z2 * z2)) (hN3 : N3 = d3 * (z3 * z3))
    (hd1 : Squarefree d1) (hd2 : Squarefree d2) (hd3 : Squarefree d3)
    (hz1 : z1 > 0) (hz2 : z2 > 0) (hz3 : z3 > 0)
    (hp : IsPrime p) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    ¬ (p ∣ d1) ∧ ¬ (p ∣ d2) ∧ ¬ (p ∣ d3) := by
  have hN1pos : N1 > 0 := by rw [hN1]; exact Nat.mul_pos hd1.1 (Nat.mul_pos hz1 hz1)
  have hN2pos : N2 > 0 := by rw [hN2]; exact Nat.mul_pos hd2.1 (Nat.mul_pos hz2 hz2)
  have hN3pos : N3 > 0 := by rw [hN3]; exact Nat.mul_pos hd3.1 (Nat.mul_pos hz3 hz3)
  -- First, relate d1, d2, d3 via N2*N3 = u^2*N1: every prime dividing d1*d2*d3 divides at least two of d1,d2,d3.
  have hd_pair : ∀ q : Nat, IsPrime q → (q ∣ d1 ∨ q ∣ d2 ∨ q ∣ d3) →
      (q ∣ d1 ∧ q ∣ d2) ∨ (q ∣ d1 ∧ q ∣ d3) ∨ (q ∣ d2 ∧ q ∣ d3) := by
    intro q hq hqany
    let g23 := Nat.gcd d2 d3
    have hg23pos : g23 > 0 := Nat.gcd_pos_of_pos_left d3 hd2.1
    obtain ⟨e2, he2⟩ := Nat.gcd_dvd_left d2 d3
    obtain ⟨e3, he3⟩ := Nat.gcd_dvd_right d2 d3
    have he2pos : e2 > 0 := by rcases Nat.eq_zero_or_pos e2 with rfl | h; simp at he2; have := hd2.1; omega; exact h
    have he3pos : e3 > 0 := by rcases Nat.eq_zero_or_pos e3 with rfl | h; simp at he3; have := hd3.1; omega; exact h
    have hcop23 : Nat.gcd e2 e3 = 1 := by
      have hm := Nat.gcd_mul_left g23 e2 e3
      rw [← he2, ← he3] at hm
      exact (Nat.mul_left_cancel hg23pos (by simpa [g23] using hm)).symm
    have he2sf : Squarefree e2 := squarefree_of_dvd hd2 he2pos ⟨g23, by rw [he2, Nat.mul_comm]⟩
    have he3sf : Squarefree e3 := squarefree_of_dvd hd3 he3pos ⟨g23, by rw [he3, Nat.mul_comm]⟩
    have he23sf : Squarefree (e2 * e3) := squarefree_mul_coprime he2sf he3sf hcop23
    have hd1_eq : d1 = e2 * e3 := by
      apply squarefree_eq_of_mul_sq hd1 he23sf (Nat.mul_pos hu hz1)
        (Nat.mul_pos hg23pos (Nat.mul_pos hz2 hz3))
      have h1 : d1 * (u * z1 * (u * z1)) = u * u * N1 := by rw [hN1]; grind
      have h2 : e2 * e3 * (g23 * (z2 * z3) * (g23 * (z2 * z3))) = N2 * N3 := by
        rw [hN2, hN3, he2, he3]; grind
      rw [h1, h2, hprod]
    rcases hqany with hq1 | hq2 | hq3
    · rw [hd1_eq] at hq1
      rcases prime_dvd_mul hq hq1 with hqe2 | hqe3
      · exact Or.inl ⟨by rw [hd1_eq]; exact Nat.dvd_mul_right_of_dvd hqe2 e3,
          by rw [he2]; exact Nat.dvd_mul_left_of_dvd hqe2 g23⟩
      · exact Or.inr (Or.inl ⟨by rw [hd1_eq]; exact Nat.dvd_mul_left_of_dvd hqe3 e2,
          by rw [he3]; exact Nat.dvd_mul_left_of_dvd hqe3 g23⟩)
    · rw [he2] at hq2
      rcases prime_dvd_mul hq hq2 with hqg | hqe2
      · exact Or.inr (Or.inr ⟨by rw [he2]; exact Nat.dvd_mul_right_of_dvd hqg e2,
          by rw [he3]; exact Nat.dvd_mul_right_of_dvd hqg e3⟩)
      · exact Or.inl ⟨by rw [hd1_eq]; exact Nat.dvd_mul_right_of_dvd hqe2 e3,
          by rw [he2]; exact Nat.dvd_mul_left_of_dvd hqe2 g23⟩
    · rw [he3] at hq3
      rcases prime_dvd_mul hq hq3 with hqg | hqe3
      · exact Or.inr (Or.inr ⟨by rw [he2]; exact Nat.dvd_mul_right_of_dvd hqg e2,
          by rw [he3]; exact Nat.dvd_mul_right_of_dvd hqg e3⟩)
      · exact Or.inr (Or.inl ⟨by rw [hd1_eq]; exact Nat.dvd_mul_left_of_dvd hqe3 e2,
          by rw [he3]; exact Nat.dvd_mul_left_of_dvd hqe3 g23⟩)
  -- Helper: if p divides d_i, then for any exact decomposition N_i = p^(2m) * r with ¬ p ∣ r, contradiction!
  have no_dvd_of_even_pow : ∀ (N d z m r : Nat), Squarefree d → z > 0 → r > 0 → ¬ (p ∣ r) →
      N = d * (z * z) → N = p ^ (2 * m) * r → ¬ (p ∣ d) := by
    intro N d z m r hdsf hz hr hpr hNdz hNpr hpd
    -- Write d = p * d', then N = p * (d' * z^2) has odd p-valuation, contradicting p^(2m) * r with ¬ p ∣ r
    rcases exact_prime_pow p hp z hz with ⟨a, z0, hz0, hpz0, hzeq⟩
    obtain ⟨d0, hd0⟩ := hpd
    have hpd0 : ¬ (p ∣ d0) := by
      intro h
      obtain ⟨t, ht⟩ := h
      exact hdsf.2 p (by have := hp.1; omega) ⟨t, by rw [hd0, ht]; grind⟩
    have hN_odd : N = p ^ (2 * a + 1) * (d0 * (z0 * z0)) := by
      rw [hNdz, hd0, hzeq]
      have hpow : (p ^ a * z0) * (p ^ a * z0) = p ^ (2 * a) * (z0 * z0) := by
        rw [Nat.two_mul, Nat.pow_add]; grind
      rw [hpow, Nat.pow_succ]; grind
    have hp_not_rhs : ¬ (p ∣ d0 * (z0 * z0)) := by
      intro h
      rcases prime_dvd_mul hp h with h1 | h2
      · exact hpd0 h1
      · exact hpz0 (prime_dvd_of_dvd_sq hp h2)
    have hEq : p ^ (2 * m) * r = p ^ (2 * a + 1) * (d0 * (z0 * z0)) := by rw [← hNpr, hN_odd]
    by_cases hlt : 2 * m < 2 * a + 1
    · obtain ⟨t, ht⟩ : ∃ t, 2 * a + 1 = 2 * m + (t + 1) := ⟨2 * a - 2 * m, by omega⟩
      rw [ht, Nat.pow_add] at hEq
      have hppos : p ^ (2 * m) > 0 := Nat.pow_pos (by have := hp.1; omega)
      have hcancel : r = p ^ (t + 1) * (d0 * (z0 * z0)) := by
        apply Nat.mul_left_cancel hppos
        rw [hEq]; grind
      apply hpr
      rw [hcancel, Nat.pow_succ]
      exact ⟨p ^ t * (d0 * (z0 * z0)), by grind⟩
    · obtain ⟨t, ht⟩ : ∃ t, 2 * m = (2 * a + 1) + (t + 1) := ⟨2 * m - (2 * a + 2), by omega⟩
      rw [ht, Nat.pow_add] at hEq
      have hppos : p ^ (2 * a + 1) > 0 := Nat.pow_pos (by have := hp.1; omega)
      have hcancel : p ^ (t + 1) * r = d0 * (z0 * z0) := by
        apply Nat.mul_left_cancel hppos
        rw [← hEq]; grind
      apply hp_not_rhs
      rw [← hcancel, Nat.pow_succ]
      exact ⟨p ^ t * r, by grind⟩
  -- Split on whether p ∣ v
  by_cases hpv : p ∣ v
  · -- Case 2: p ∣ v, hence ¬ p ∣ u
    have hpu : ¬ (p ∣ u) := by
      intro hpu'
      have hpg : p ∣ Nat.gcd u v := Nat.dvd_gcd hpu' hpv
      rw [hcop] at hpg
      have := Nat.le_of_dvd (by omega) hpg
      have := hp.1; omega
    have hpu2 : ¬ (p ∣ u * u) := fun h => hpu (prime_dvd_of_dvd_sq hp h)
    -- Subcase 2a: ¬ p ∣ N2
    by_cases hpN2 : p ∣ N2
    · -- Subcase 2b: p ∣ N2. Let v = p^k * v0 with k ≥ 1, ¬ p ∣ v0.
      rcases exact_prime_pow p hp v hv with ⟨k, v0, hv0pos, hpv0, hveq⟩
      have hk1 : k ≥ 1 := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp at hveq; subst hveq; exact False.elim (hpv0 hpv)
        · exact hkpos
      have hv2eq : v * v = p ^ (2 * k) * (v0 * v0) := by
        rw [hveq, Nat.two_mul, Nat.pow_add]; grind
      -- First prove p^(2*k) ∣ N2
      have hp2k_N2 : p ^ (2 * k) ∣ N2 := by
        rcases exact_prime_pow p hp N2 hN2pos with ⟨j, r2, hr2pos, hpr2, hN2eq⟩
        have hj1 : j ≥ 1 := by
          rcases Nat.eq_zero_or_pos j with rfl | hjp
          · simp at hN2eq; rw [hN2eq] at hpN2; exact False.elim (hpr2 hpN2)
          · exact hjp
        by_cases hge : j ≥ 2 * k
        · obtain ⟨t, ht⟩ : ∃ t, j = 2 * k + t := ⟨j - 2 * k, by omega⟩
          rw [hN2eq, ht, Nat.pow_add]
          exact ⟨p ^ t * r2, by grind⟩
        · exfalso
          -- j < 2*k, so p^(j+1) ∣ v*v, hence N1 and N3 also have exact p-val j
          have hpj1_v2 : p ^ (j + 1) ∣ v * v := by
            obtain ⟨t, ht⟩ : ∃ t, 2 * k = (j + 1) + t := ⟨2 * k - (j + 1), by omega⟩
            rw [hv2eq, ht, Nat.pow_add]
            exact ⟨p ^ t * (v0 * v0), by grind⟩
          have hpj_v2 : p ^ j ∣ v * v :=
            Nat.dvd_trans ⟨p, by rw [Nat.pow_succ]⟩ hpj1_v2
          have hpj_N2 : p ^ j ∣ N2 := ⟨r2, hN2eq⟩
          have hpj_N3 : p ^ j ∣ N3 := by
            obtain ⟨q2, hq2⟩ := hpj_N2
            obtain ⟨qv, hqv⟩ := hpj_v2
            have hle : qv ≤ q2 := by
              have hppos : p ^ j > 0 := Nat.pow_pos (by have := hp.1; omega)
              have : p ^ j * qv ≤ p ^ j * q2 := by rw [← hqv, ← hq2, h23]; omega
              exact Nat.le_of_mul_le_mul_left this hppos
            exact ⟨q2 - qv, by
              have : p ^ j * (q2 - qv) + p ^ j * qv = p ^ j * q2 := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hle]
              rw [← hq2, ← hqv] at this; omega⟩
          have hp2j_N2N3 : p ^ (2 * j) ∣ N2 * N3 := by
            rw [Nat.two_mul, Nat.pow_add]
            exact Nat.mul_dvd_mul hpj_N2 hpj_N3
          rw [hprod] at hp2j_N2N3
          have hp2j_N1 : p ^ (2 * j) ∣ N1 := prime_pow_dvd_of_coprime_mul hp hpu2 hp2j_N2N3
          have hpj1_N1 : p ^ (j + 1) ∣ N1 := by
            obtain ⟨t, ht⟩ : ∃ t, 2 * j = (j + 1) + t := ⟨j - 1, by omega⟩
            rw [ht, Nat.pow_add] at hp2j_N1
            exact Nat.dvd_trans (Nat.dvd_mul_right (p ^ (j + 1)) (p ^ t)) hp2j_N1
          have hpj1_N2 : p ^ (j + 1) ∣ N2 := by
            obtain ⟨q1, hq1⟩ := hpj1_N1
            obtain ⟨qv, hqv⟩ := hpj1_v2
            have hle : 4 * qv ≤ q1 := by
              have hppos : p ^ (j + 1) > 0 := Nat.pow_pos (by have := hp.1; omega)
              have : p ^ (j + 1) * (4 * qv) ≤ p ^ (j + 1) * q1 := by
                have h4v : 4 * (v * v) = p ^ (j + 1) * (4 * qv) := by rw [hqv]; grind
                rw [← h4v, ← hq1, h12]; omega
              exact Nat.le_of_mul_le_mul_left this hppos
            exact ⟨q1 - 4 * qv, by
              have h4v : 4 * (v * v) = p ^ (j + 1) * (4 * qv) := by rw [hqv]; grind
              have : p ^ (j + 1) * (q1 - 4 * qv) + p ^ (j + 1) * (4 * qv) = p ^ (j + 1) * q1 := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hle]
              rw [← hq1, ← h4v] at this; omega⟩
          rw [hN2eq, Nat.pow_succ] at hpj1_N2
          obtain ⟨q, hq⟩ := hpj1_N2
          have hppos : p ^ j > 0 := Nat.pow_pos (by have := hp.1; omega)
          have hr2_dvd : r2 = p * q := by
            apply Nat.mul_left_cancel hppos
            rw [hq]; grind
          exact hpr2 ⟨q, hr2_dvd⟩
      -- Now p^(2*k) ∣ N2, hence p^(2*k) ∣ N3 and p^(2*k) ∣ N1, and p^(4*k) ∣ N1!
      obtain ⟨n2, hn2⟩ := hp2k_N2
      have hppos2k : p ^ (2 * k) > 0 := Nat.pow_pos (by have := hp.1; omega)
      have hn3_ex : ∃ n3, N3 = p ^ (2 * k) * n3 := by
        have hle : v0 * v0 ≤ n2 := by
          have : p ^ (2 * k) * (v0 * v0) ≤ p ^ (2 * k) * n2 := by rw [← hv2eq, ← hn2, h23]; omega
          exact Nat.le_of_mul_le_mul_left this hppos2k
        exact ⟨n2 - v0 * v0, by
          have : p ^ (2 * k) * (n2 - v0 * v0) + p ^ (2 * k) * (v0 * v0) = p ^ (2 * k) * n2 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          rw [← hn2, ← hv2eq] at this; omega⟩
      obtain ⟨n3, hn3⟩ := hn3_ex
      have hp4k_N1 : p ^ (4 * k) ∣ N1 := by
        have h4 : p ^ (4 * k) ∣ N2 * N3 := by
          have : 4 * k = 2 * k + 2 * k := by omega
          rw [this, Nat.pow_add, hn2, hn3]
          exact ⟨n2 * n3, by grind⟩
        rw [hprod] at h4
        exact prime_pow_dvd_of_coprime_mul hp hpu2 h4
      obtain ⟨n1, hn1⟩ := hp4k_N1
      -- Show n1, n2, n3 > 0 and ¬ p ∣ n2, ¬ p ∣ n3, ¬ p ∣ n1!
      have hn1pos : n1 > 0 := by rcases Nat.eq_zero_or_pos n1 with rfl | h; simp at hn1; omega; exact h
      have hn2pos : n2 > 0 := by rcases Nat.eq_zero_or_pos n2 with rfl | h; simp at hn2; omega; exact h
      have hn3pos : n3 > 0 := by rcases Nat.eq_zero_or_pos n3 with rfl | h; simp at hn3; omega; exact h
      have hrel12 : p ^ (2 * k) * n1 = n2 + 4 * (v0 * v0) := by
        apply Nat.mul_left_cancel hppos2k
        have hL : p ^ (2 * k) * (p ^ (2 * k) * n1) = N1 := by
          rw [hn1]; have : 4 * k = 2 * k + 2 * k := by omega
          rw [this, Nat.pow_add]; grind
        have hR : p ^ (2 * k) * (n2 + 4 * (v0 * v0)) = N2 + 4 * (v * v) := by
          rw [Nat.mul_add, ← hn2, hv2eq]; grind
        rw [hL, hR, h12]
      have hrel23 : n2 = n3 + v0 * v0 := by
        apply Nat.mul_left_cancel hppos2k
        rw [← hn2, Nat.mul_add, ← hn3, ← hv2eq, h23]
      have hrel13 : p ^ (2 * k) * n1 = n3 + 5 * (v0 * v0) := by omega
      have hrelprod : n2 * n3 = u * u * n1 := by
        have hppos4k : p ^ (4 * k) > 0 := Nat.pow_pos (by have := hp.1; omega)
        apply Nat.mul_left_cancel hppos4k
        have hL : p ^ (4 * k) * (n2 * n3) = N2 * N3 := by
          have : 4 * k = 2 * k + 2 * k := by omega
          rw [this, Nat.pow_add, hn2, hn3]; grind
        have hR : p ^ (4 * k) * (u * u * n1) = u * u * N1 := by rw [hn1]; grind
        rw [hL, hR, hprod]
      have hp_div_p2k : p ∣ p ^ (2 * k) := by
        obtain ⟨t, ht⟩ : ∃ t, 2 * k = t + 1 := ⟨2 * k - 1, by omega⟩
        rw [ht, Nat.pow_succ]; exact ⟨p ^ t, by grind⟩
      have hpn2 : ¬ (p ∣ n2) := by
        intro h
        have h4v : p ∣ 4 * (v0 * v0) := by
          obtain ⟨q1, hq1⟩ := Nat.dvd_mul_right_of_dvd hp_div_p2k n1
          obtain ⟨q2, hq2⟩ := h
          have hle : q2 ≤ q1 := by
            have : p * q2 ≤ p * q1 := by rw [← hq1, ← hq2]; omega
            exact Nat.le_of_mul_le_mul_left this (by have := hp.1; omega)
          exact ⟨q1 - q2, by
            have : p * (q1 - q2) + p * q2 = p * q1 := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
            rw [← hq1, ← hq2] at this; omega⟩
        rcases prime_dvd_mul hp h4v with h4 | hv0sq
        · have hp_dvd_2 : p ∣ 2 := prime_dvd_of_dvd_sq hp h4
          have hple2 : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd_2
          have := hp.1; omega
        · exact hpv0 (prime_dvd_of_dvd_sq hp hv0sq)
      have hpn3 : ¬ (p ∣ n3) := by
        intro h
        have h5v : p ∣ 5 * (v0 * v0) := by
          obtain ⟨q1, hq1⟩ := Nat.dvd_mul_right_of_dvd hp_div_p2k n1
          obtain ⟨q3, hq3⟩ := h
          have hle : q3 ≤ q1 := by
            have : p * q3 ≤ p * q1 := by rw [← hq1, ← hq3]; omega
            exact Nat.le_of_mul_le_mul_left this (by have := hp.1; omega)
          exact ⟨q1 - q3, by
            have : p * (q1 - q3) + p * q3 = p * q1 := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
            rw [← hq1, ← hq3] at this; omega⟩
        rcases prime_dvd_mul hp h5v with h5 | hv0sq
        · have hp5' : p = 5 := by
            have hle : p ≤ 5 := Nat.le_of_dvd (by omega) h5
            have hge2 : p ≥ 2 := hp.1
            obtain ⟨q, hq⟩ := h5
            have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> omega
          exact hp5 hp5'
        · exact hpv0 (prime_dvd_of_dvd_sq hp hv0sq)
      have hpn1 : ¬ (p ∣ n1) := by
        intro h
        have hmul : p ∣ n2 * n3 := by rw [hrelprod]; exact Nat.dvd_mul_left_of_dvd h (u * u)
        rcases prime_dvd_mul hp hmul with h2 | h3
        · exact hpn2 h2
        · exact hpn3 h3
      have hn1_even : N1 = p ^ (2 * (2 * k)) * n1 := by
        have hk4 : 4 * k = 2 * (2 * k) := by omega
        rw [hn1, hk4]
      exact ⟨no_dvd_of_even_pow N1 d1 z1 (2 * k) n1 hd1 hz1 hn1pos hpn1 hN1 hn1_even,
             no_dvd_of_even_pow N2 d2 z2 k n2 hd2 hz2 hn2pos hpn2 hN2 hn2,
             no_dvd_of_even_pow N3 d3 z3 k n3 hd3 hz3 hn3pos hpn3 hN3 hn3⟩
    · -- Subcase 2a: ¬ p ∣ N2, so ¬ p ∣ N1 and ¬ p ∣ N3 (since p ∣ v)
      have hpv2 : p ∣ v * v := Nat.dvd_mul_right_of_dvd hpv v
      have hpN1 : ¬ (p ∣ N1) := by
        intro h
        apply hpN2
        obtain ⟨q1, hq1⟩ := h
        obtain ⟨qv, hqv⟩ := hpv2
        have hle : 4 * qv ≤ q1 := by
          have : p * (4 * qv) ≤ p * q1 := by
            have : 4 * (v * v) = p * (4 * qv) := by rw [hqv]; grind
            rw [← this, ← hq1, h12]; omega
          exact Nat.le_of_mul_le_mul_left this (by have := hp.1; omega)
        exact ⟨q1 - 4 * qv, by
          have h4v : 4 * (v * v) = p * (4 * qv) := by rw [hqv]; grind
          have : p * (q1 - 4 * qv) + p * (4 * qv) = p * q1 := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          rw [← hq1, ← h4v] at this; omega⟩
      have hpN3 : ¬ (p ∣ N3) := by
        intro h
        apply hpN2
        rw [h23]
        exact Nat.dvd_add h hpv2
      exact ⟨fun h => hpN1 (Nat.dvd_trans h ⟨z1 * z1, hN1⟩),
             fun h => hpN2 (Nat.dvd_trans h ⟨z2 * z2, hN2⟩),
             fun h => hpN3 (Nat.dvd_trans h ⟨z3 * z3, hN3⟩)⟩
  · -- Case 1: ¬ p ∣ v. Then p cannot divide any two of (N1, N2, N3)!
    have not_any : ¬ (p ∣ d1 ∨ p ∣ d2 ∨ p ∣ d3) := by
      intro hany
      rcases hd_pair p hp hany with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
      · have hN1p : p ∣ N1 := Nat.dvd_trans h1 ⟨z1 * z1, hN1⟩
        have hN2p : p ∣ N2 := Nat.dvd_trans h2 ⟨z2 * z2, hN2⟩
        obtain ⟨q1, hq1⟩ := hN1p
        obtain ⟨q2, hq2⟩ := hN2p
        have hle : q2 ≤ q1 := by
          have : p * q2 ≤ p * q1 := by rw [← hq1, ← hq2, h12]; omega
          exact Nat.le_of_mul_le_mul_left this (by have := hp.1; omega)
        have h4v : p ∣ 4 * (v * v) := ⟨q1 - q2, by
          have : p * (q1 - q2) + p * q2 = p * q1 := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          rw [← hq1, ← hq2] at this; omega⟩
        rcases prime_dvd_mul hp h4v with h4 | hv2
        · have hle2 : p ≤ 2 := Nat.le_of_dvd (by omega) (prime_dvd_of_dvd_sq hp h4)
          have := hp.1; omega
        · exact hpv (prime_dvd_of_dvd_sq hp hv2)
      · have hN1p : p ∣ N1 := Nat.dvd_trans h1 ⟨z1 * z1, hN1⟩
        have hN3p : p ∣ N3 := Nat.dvd_trans h3 ⟨z3 * z3, hN3⟩
        have h13 : N1 = N3 + 5 * (v * v) := by omega
        obtain ⟨q1, hq1⟩ := hN1p
        obtain ⟨q3, hq3⟩ := hN3p
        have hle : q3 ≤ q1 := by
          have : p * q3 ≤ p * q1 := by rw [← hq1, ← hq3, h13]; omega
          exact Nat.le_of_mul_le_mul_left this (by have := hp.1; omega)
        have h5v : p ∣ 5 * (v * v) := ⟨q1 - q3, by
          have : p * (q1 - q3) + p * q3 = p * q1 := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          rw [← hq1, ← hq3] at this; omega⟩
        rcases prime_dvd_mul hp h5v with h5 | hv2
        · have : p = 5 := by
            have hle : p ≤ 5 := Nat.le_of_dvd (by omega) h5
            have hge2 : p ≥ 2 := hp.1
            obtain ⟨q, hq⟩ := h5
            have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> omega
          exact hp5 this
        · exact hpv (prime_dvd_of_dvd_sq hp hv2)
      · have hN2p : p ∣ N2 := Nat.dvd_trans h2 ⟨z2 * z2, hN2⟩
        have hN3p : p ∣ N3 := Nat.dvd_trans h3 ⟨z3 * z3, hN3⟩
        obtain ⟨q2, hq2⟩ := hN2p
        obtain ⟨q3, hq3⟩ := hN3p
        have hle : q3 ≤ q2 := by
          have : p * q3 ≤ p * q2 := by rw [← hq2, ← hq3, h23]; omega
          exact Nat.le_of_mul_le_mul_left this (by have := hp.1; omega)
        have hv2 : p ∣ v * v := ⟨q2 - q3, by
          have : p * (q2 - q3) + p * q3 = p * q2 := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          rw [← hq2, ← hq3] at this; omega⟩
        exact hpv (prime_dvd_of_dvd_sq hp hv2)
    exact ⟨fun h => not_any (Or.inl h),
           fun h => not_any (Or.inr (Or.inl h)),
           fun h => not_any (Or.inr (Or.inr h))⟩

/-! ### Local Primitivity Reduction and Elimination of the 14 Forbidden Triples -/

theorem reduce_prim (p d1 d2 d3 : Nat) (hp : p ≥ 2) :
    ∀ s z1 z2 z3 v : Nat, z1 + z2 + z3 + v = s → s > 0 →
      d1 * (z1 * z1) = d2 * (z2 * z2) + 4 * (v * v) →
      d2 * (z2 * z2) = d3 * (z3 * z3) + v * v →
      ∃ a1 a2 a3 w : Nat,
        (a1 % p ≠ 0 ∨ a2 % p ≠ 0 ∨ a3 % p ≠ 0 ∨ w % p ≠ 0) ∧
        d1 * (a1 * a1) = d2 * (a2 * a2) + 4 * (w * w) ∧
        d2 * (a2 * a2) = d3 * (a3 * a3) + w * w := by
  intro s
  refine Nat.strongRecOn s ?_
  intro s ih z1 z2 z3 v hsum hspos he1 he2
  by_cases hall : z1 % p = 0 ∧ z2 % p = 0 ∧ z3 % p = 0 ∧ v % p = 0
  · rcases hall with ⟨h1, h2, h3, hv⟩
    have hz1 : z1 = p * (z1 / p) := by have := Nat.div_add_mod z1 p; omega
    have hz2 : z2 = p * (z2 / p) := by have := Nat.div_add_mod z2 p; omega
    have hz3 : z3 = p * (z3 / p) := by have := Nat.div_add_mod z3 p; omega
    have hvv : v = p * (v / p) := by have := Nat.div_add_mod v p; omega
    let s' := z1 / p + z2 / p + z3 / p + v / p
    have hs'_eq : s = p * s' := by
      rw [← hsum, hz1, hz2, hz3, hvv]
      grind
    have hs'pos : s' > 0 := by
      rcases Nat.eq_zero_or_pos s' with h0 | hpos
      · rw [h0, Nat.mul_zero] at hs'_eq; omega
      · exact hpos
    have hs'lt : s' < s := by
      have : 2 * s' ≤ p * s' := Nat.mul_le_mul_right s' hp
      omega
    have hpp : p * p > 0 := Nat.mul_pos (by omega) (by omega)
    have he1' : d1 * ((z1 / p) * (z1 / p)) = d2 * ((z2 / p) * (z2 / p)) + 4 * ((v / p) * (v / p)) := by
      apply Nat.mul_left_cancel hpp
      have hL : p * p * (d1 * ((z1 / p) * (z1 / p))) = d1 * (z1 * z1) := by
        calc p * p * (d1 * ((z1 / p) * (z1 / p)))
            = d1 * ((p * (z1 / p)) * (p * (z1 / p))) := by grind
          _ = d1 * (z1 * z1) := by rw [← hz1]
      have hR : p * p * (d2 * ((z2 / p) * (z2 / p)) + 4 * ((v / p) * (v / p))) =
          d2 * (z2 * z2) + 4 * (v * v) := by
        calc p * p * (d2 * ((z2 / p) * (z2 / p)) + 4 * ((v / p) * (v / p)))
            = d2 * ((p * (z2 / p)) * (p * (z2 / p))) + 4 * ((p * (v / p)) * (p * (v / p))) := by grind
          _ = d2 * (z2 * z2) + 4 * (v * v) := by rw [← hz2, ← hvv]
      rw [hL, hR, he1]
    have he2' : d2 * ((z2 / p) * (z2 / p)) = d3 * ((z3 / p) * (z3 / p)) + (v / p) * (v / p) := by
      apply Nat.mul_left_cancel hpp
      have hL : p * p * (d2 * ((z2 / p) * (z2 / p))) = d2 * (z2 * z2) := by
        calc p * p * (d2 * ((z2 / p) * (z2 / p)))
            = d2 * ((p * (z2 / p)) * (p * (z2 / p))) := by grind
          _ = d2 * (z2 * z2) := by rw [← hz2]
      have hR : p * p * (d3 * ((z3 / p) * (z3 / p)) + (v / p) * (v / p)) =
          d3 * (z3 * z3) + v * v := by
        calc p * p * (d3 * ((z3 / p) * (z3 / p)) + (v / p) * (v / p))
            = d3 * ((p * (z3 / p)) * (p * (z3 / p))) + (p * (v / p)) * (p * (v / p)) := by grind
          _ = d3 * (z3 * z3) + v * v := by rw [← hz3, ← hvv]
      rw [hL, hR, he2]
    exact ih s' hs'lt (z1 / p) (z2 / p) (z3 / p) (v / p) rfl hs'pos he1' he2'
  · refine ⟨z1, z2, z3, v, ?_, he1, he2⟩
    by_cases h1 : z1 % p = 0
    · by_cases h2 : z2 % p = 0
      · by_cases h3 : z3 % p = 0
        · right; right; right; intro hv; exact hall ⟨h1, h2, h3, hv⟩
        · right; right; left; exact h3
      · right; left; exact h2
    · left; exact h1

-- Fast kernel-verified mod 8 checker over Fin 8 (only 8^4 = 4096 checks total per triple)
def mod8Check (d1 d2 d3 : Nat) : Bool :=
  (List.range 8).all fun a1 =>
  (List.range 8).all fun a2 =>
  (List.range 8).all fun a3 =>
  (List.range 8).all fun w =>
    !((a1 % 2 != 0 || a2 % 2 != 0 || a3 % 2 != 0 || w % 2 != 0) &&
      ((d1 * a1 * a1) % 8 == (d2 * a2 * a2 + 4 * w * w) % 8) &&
      ((d2 * a2 * a2) % 8 == (d3 * a3 * a3 + w * w) % 8))

theorem mod8_mul_sq (d a : Nat) : (d * (a % 8) * (a % 8)) % 8 = (d * (a * a)) % 8 := by
  have h1 : d * (a % 8) * (a % 8) = d * ((a % 8) * (a % 8)) := by grind
  rw [h1, Nat.mul_mod, Nat.mul_mod (a % 8) (a % 8), Nat.mod_mod, ← Nat.mul_mod a a, ← Nat.mul_mod]

theorem mod8_sound {d1 d2 d3 a1 a2 a3 w : Nat}
    (hchk : mod8Check d1 d2 d3 = true)
    (hprim : a1 % 2 ≠ 0 ∨ a2 % 2 ≠ 0 ∨ a3 % 2 ≠ 0 ∨ w % 2 ≠ 0)
    (he1 : d1 * (a1 * a1) = d2 * (a2 * a2) + 4 * (w * w))
    (he2 : d2 * (a2 * a2) = d3 * (a3 * a3) + w * w) : False := by
  have hmem : ∀ x, x < 8 → x ∈ List.range 8 := fun x hx => List.mem_range.mpr hx
  have hstep := List.all_eq_true.mp hchk (a1 % 8) (hmem _ (Nat.mod_lt _ (by omega)))
  have hstep := List.all_eq_true.mp hstep (a2 % 8) (hmem _ (Nat.mod_lt _ (by omega)))
  have hstep := List.all_eq_true.mp hstep (a3 % 8) (hmem _ (Nat.mod_lt _ (by omega)))
  have hstep := List.all_eq_true.mp hstep (w % 8) (hmem _ (Nat.mod_lt _ (by omega)))
  have hprim_b : ((a1 % 8) % 2 != 0 || (a2 % 8) % 2 != 0 || (a3 % 8) % 2 != 0 || (w % 8) % 2 != 0) = true := by
    have m1 : (a1 % 8) % 2 = a1 % 2 := by omega
    have m2 : (a2 % 8) % 2 = a2 % 2 := by omega
    have m3 : (a3 % 8) % 2 = a3 % 2 := by omega
    have m4 : (w % 8) % 2 = w % 2 := by omega
    rw [m1, m2, m3, m4]
    rcases hprim with h | h | h | h <;> simp <;> omega
  have he1_m : (d1 * (a1 % 8) * (a1 % 8)) % 8 = (d2 * (a2 % 8) * (a2 % 8) + 4 * (w % 8) * (w % 8)) % 8 := by
    rw [mod8_mul_sq, Nat.add_mod, mod8_mul_sq, mod8_mul_sq, ← Nat.add_mod, he1]
  have he2_m : (d2 * (a2 % 8) * (a2 % 8)) % 8 = (d3 * (a3 % 8) * (a3 % 8) + (w % 8) * (w % 8)) % 8 := by
    rw [mod8_mul_sq, Nat.add_mod, mod8_mul_sq]
    have tw : ((w % 8) * (w % 8)) % 8 = (w * w) % 8 := by
      rw [Nat.mul_mod (w % 8), Nat.mod_mod, ← Nat.mul_mod]
    rw [tw, ← Nat.add_mod, he2]
  simp [he1_m, he2_m] at hstep
  rcases hprim with h | h | h | h <;> omega

-- Pure kernel `decide` for all 12 even-d triples:
theorem chk_1_2_2   : mod8Check 1 2 2 = true   := by decide
theorem chk_1_10_10 : mod8Check 1 10 10 = true := by decide
theorem chk_2_1_2   : mod8Check 2 1 2 = true   := by decide
theorem chk_2_2_1   : mod8Check 2 2 1 = true   := by decide
theorem chk_2_5_10  : mod8Check 2 5 10 = true  := by decide
theorem chk_2_10_5  : mod8Check 2 10 5 = true  := by decide
theorem chk_5_2_10  : mod8Check 5 2 10 = true  := by decide
theorem chk_5_10_2  : mod8Check 5 10 2 = true  := by decide
theorem chk_10_1_10 : mod8Check 10 1 10 = true := by decide
theorem chk_10_2_5  : mod8Check 10 2 5 = true  := by decide
theorem chk_10_5_2  : mod8Check 10 5 2 = true  := by decide
theorem chk_10_10_1 : mod8Check 10 10 1 = true := by decide

-- Elementary 5-adic elimination of (1, 5, 5) and (5, 5, 1) (no Fin 25 brute force needed!):
theorem mod5_sq_zero {x : Nat} (h : (x * x) % 5 = 0) : x % 5 = 0 := by
  have hx : x % 5 < 5 := Nat.mod_lt x (by omega)
  have hsq : ((x % 5) * (x % 5)) % 5 = 0 := by
    rw [← Nat.mul_mod]; exact h
  have : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases this with hm | hm | hm | hm | hm <;> rw [hm] at hsq <;> omega

theorem elim_1_5_5 {a1 a2 a3 w : Nat}
    (hprim : a1 % 5 ≠ 0 ∨ a2 % 5 ≠ 0 ∨ a3 % 5 ≠ 0 ∨ w % 5 ≠ 0)
    (he1 : 1 * (a1 * a1) = 5 * (a2 * a2) + 4 * (w * w))
    (he2 : 5 * (a2 * a2) = 5 * (a3 * a3) + w * w) : False := by
  have hw0 : w % 5 = 0 := mod5_sq_zero (by omega)
  obtain ⟨w0, hw0eq⟩ : ∃ w0, w = 5 * w0 := ⟨w / 5, by omega⟩
  have hw2 : w * w = 25 * (w0 * w0) := by rw [hw0eq]; grind
  have ha10 : a1 % 5 = 0 := mod5_sq_zero (by rw [hw2] at he1; omega)
  obtain ⟨a10, ha1eq⟩ : ∃ a10, a1 = 5 * a10 := ⟨a1 / 5, by omega⟩
  have ha12 : a1 * a1 = 25 * (a10 * a10) := by rw [ha1eq]; grind
  have h25_a2 : 5 * (a2 * a2) = 25 * (a10 * a10) - 100 * (w0 * w0) := by
    rw [ha12, hw2] at he1; omega
  have ha20 : a2 % 5 = 0 := mod5_sq_zero (by omega)
  obtain ⟨a20, ha2eq⟩ : ∃ a20, a2 = 5 * a20 := ⟨a2 / 5, by omega⟩
  have ha22 : a2 * a2 = 25 * (a20 * a20) := by rw [ha2eq]; grind
  have h25_a3 : 5 * (a3 * a3) = 125 * (a20 * a20) - 25 * (w0 * w0) := by
    rw [ha22, hw2] at he2; omega
  have ha30 : a3 % 5 = 0 := mod5_sq_zero (by omega)
  rcases hprim with h | h | h | h
  · exact h ha10
  · exact h ha20
  · exact h ha30
  · exact h hw0

theorem elim_5_5_1 {a1 a2 a3 w : Nat}
    (hprim : a1 % 5 ≠ 0 ∨ a2 % 5 ≠ 0 ∨ a3 % 5 ≠ 0 ∨ w % 5 ≠ 0)
    (he1 : 5 * (a1 * a1) = 5 * (a2 * a2) + 4 * (w * w))
    (he2 : 5 * (a2 * a2) = 1 * (a3 * a3) + w * w) : False := by
  have h4w : (4 * (w * w)) % 5 = 0 := by omega
  have hwsq : (w * w) % 5 = 0 := by omega
  have hw0 : w % 5 = 0 := mod5_sq_zero hwsq
  obtain ⟨w0, hw0eq⟩ : ∃ w0, w = 5 * w0 := ⟨w / 5, by omega⟩
  have hw2 : w * w = 25 * (w0 * w0) := by rw [hw0eq]; grind
  have ha30 : a3 % 5 = 0 := mod5_sq_zero (by rw [hw2] at he2; omega)
  obtain ⟨a30, ha3eq⟩ : ∃ a30, a3 = 5 * a30 := ⟨a3 / 5, by omega⟩
  have ha32 : a3 * a3 = 25 * (a30 * a30) := by rw [ha3eq]; grind
  have h25_a2 : 5 * (a2 * a2) = 25 * (a30 * a30) + 25 * (w0 * w0) := by
    rw [ha32, hw2] at he2; omega
  have ha20 : a2 % 5 = 0 := mod5_sq_zero (by omega)
  obtain ⟨a20, ha2eq⟩ : ∃ a20, a2 = 5 * a20 := ⟨a2 / 5, by omega⟩
  have ha22 : a2 * a2 = 25 * (a20 * a20) := by rw [ha2eq]; grind
  have h25_a1 : 5 * (a1 * a1) = 125 * (a20 * a20) + 100 * (w0 * w0) := by
    rw [ha22, hw2] at he1; omega
  have ha10 : a1 % 5 = 0 := mod5_sq_zero (by omega)
  rcases hprim with h | h | h | h
  · exact h ha10
  · exact h ha20
  · exact h ha30
  · exact h hw0

theorem sq_product_16_classes {d1 d2 d3 K : Nat}
    (h1 : d1 = 1 ∨ d1 = 2 ∨ d1 = 5 ∨ d1 = 10)
    (h2 : d2 = 1 ∨ d2 = 2 ∨ d2 = 5 ∨ d2 = 10)
    (h3 : d3 = 1 ∨ d3 = 2 ∨ d3 = 5 ∨ d3 = 10)
    (hsq : d1 * d2 * d3 = K * K) :
    (d1 = 1 ∧ d2 = 1 ∧ d3 = 1) ∨ (d1 = 1 ∧ d2 = 2 ∧ d3 = 2) ∨
    (d1 = 1 ∧ d2 = 5 ∧ d3 = 5) ∨ (d1 = 1 ∧ d2 = 10 ∧ d3 = 10) ∨
    (d1 = 2 ∧ d2 = 1 ∧ d3 = 2) ∨ (d1 = 2 ∧ d2 = 2 ∧ d3 = 1) ∨
    (d1 = 2 ∧ d2 = 5 ∧ d3 = 10) ∨ (d1 = 2 ∧ d2 = 10 ∧ d3 = 5) ∨
    (d1 = 5 ∧ d2 = 1 ∧ d3 = 5) ∨ (d1 = 5 ∧ d2 = 2 ∧ d3 = 10) ∨
    (d1 = 5 ∧ d2 = 5 ∧ d3 = 1) ∨ (d1 = 5 ∧ d2 = 10 ∧ d3 = 2) ∨
    (d1 = 10 ∧ d2 = 1 ∧ d3 = 10) ∨ (d1 = 10 ∧ d2 = 2 ∧ d3 = 5) ∨
    (d1 = 10 ∧ d2 = 5 ∧ d3 = 2) ∨ (d1 = 10 ∧ d2 = 10 ∧ d3 = 1) := by
  have no_sq : ∀ n : Nat,
      (n = 2 ∨ n = 5 ∨ n = 10 ∨ n = 20 ∨ n = 50 ∨ n = 8 ∨ n = 40 ∨ n = 125 ∨ n = 200 ∨ n = 250 ∨ n = 500 ∨ n = 1000) →
      ∀ k, k * k ≠ n := by
    intro n hn k hkk
    have hklt : k < 33 := by
      apply Classical.byContradiction; intro hgt
      have h33 : 33 * 33 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hchk : ((List.range 33).all fun m =>
        (m * m != 2) && (m * m != 5) && (m * m != 10) && (m * m != 20) &&
        (m * m != 50) && (m * m != 8) && (m * m != 40) && (m * m != 125) &&
        (m * m != 200) && (m * m != 250) && (m * m != 500) && (m * m != 1000)) = true := by decide
    have hk := List.all_eq_true.mp hchk k (List.mem_range.mpr hklt)
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hkk] at hk
  rcases h1 with rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl <;>
  rcases h3 with rfl | rfl | rfl | rfl <;>
  first
  | (exfalso; exact no_sq _ (by omega) K hsq.symm)
  | simp

/-! ## Section 3: Primitive Pythagorean Parametrization & Complete Fermat Descent -/

theorem pyth_even_leg_param {A B C : Nat}
    (hpyth : A * A = B * B + C * C)
    (hcop : Nat.gcd A B = 1)
    (hB : B > 0) (hC : C > 0) (hBeven : B % 2 = 0) :
    ∃ m n : Nat, m > 0 ∧ n > 0 ∧ A = m * m + n * n ∧ B = 2 * m * n := by
  have hAodd : A % 2 = 1 := by
    apply Classical.byContradiction; intro hne
    have h2A : 2 ∣ A := ⟨A / 2, by omega⟩
    have h2B : 2 ∣ B := ⟨B / 2, by omega⟩
    have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd h2A h2B
    rw [hcop] at h2g
    have := Nat.le_of_dvd (by omega) h2g; omega
  have hCodd : C % 2 = 1 := by
    have hA2 : (A * A) % 2 = 1 := by
      have : A = 2 * (A / 2) + 1 := by omega
      rw [this]; grind
    have hB2 : (B * B) % 2 = 0 := by
      have : B = 2 * (B / 2) := by omega
      rw [this]; grind
    have hC2 : (C * C) % 2 = 1 := by omega
    apply Classical.byContradiction; intro hne
    have hCe : C = 2 * (C / 2) := by omega
    have hC2e : (C * C) % 2 = 0 := by rw [hCe]; grind
    omega
  have hCA : C < A := by
    apply Classical.byContradiction; intro hge
    have hle : A * A ≤ C * C := Nat.mul_le_mul (by omega) (by omega)
    have hB2pos : B * B > 0 := Nat.mul_pos hB hB
    omega
  let r := (A + C) / 2
  let s := (A - C) / 2
  let b := B / 2
  have hr2 : 2 * r = A + C := by omega
  have hs2 : 2 * s = A - C := by omega
  have hb2 : 2 * b = B := by omega
  have hrpos : r > 0 := by omega
  have hspos : s > 0 := by omega
  have hbpos : b > 0 := by omega
  have hAeq : A = r + s := by omega
  have hCeq : C = r - s := by omega
  have hrs_eq : r * s = b * b := by
    apply Nat.mul_left_cancel (show 4 > 0 by omega)
    have hL : 4 * (r * s) = (A + C) * (A - C) := by
      have : 4 * (r * s) = (2 * r) * (2 * s) := by grind
      rw [this, hr2, hs2]
    have hR : 4 * (b * b) = B * B := by
      have : 4 * (b * b) = (2 * b) * (2 * b) := by grind
      rw [this, hb2]
    have hdiff : (A + C) * (A - C) + C * C = A * A := by
      have hCle : C ≤ A := by omega
      have : (A + C) * (A - C) = A * (A - C) + C * (A - C) := Nat.add_mul A C (A - C)
      rw [this, Nat.mul_sub, Nat.mul_sub]
      have h1 : C * C ≤ C * A := Nat.mul_le_mul_left C hCle
      have h2 : A * C ≤ A * A := Nat.mul_le_mul_left A hCle
      have h3 : A * C = C * A := Nat.mul_comm A C
      omega
    rw [hL, hR]; omega
  have hcop_rs : Nat.gcd r s = 1 := by
    apply Classical.byContradiction; intro hne
    have hgpos : Nat.gcd r s > 0 := Nat.gcd_pos_of_pos_left s hrpos
    rcases exists_prime_dvd (Nat.gcd r s) (by omega) with ⟨p, hp, hpg⟩
    have hpr : p ∣ r := Nat.dvd_trans hpg (Nat.gcd_dvd_left r s)
    have hps : p ∣ s := Nat.dvd_trans hpg (Nat.gcd_dvd_right r s)
    have hpA : p ∣ A := by rw [hAeq]; exact Nat.dvd_add hpr hps
    have hpb2 : p ∣ b * b := by rw [← hrs_eq]; exact Nat.dvd_mul_right_of_dvd hpr s
    have hpb : p ∣ b := prime_dvd_of_dvd_sq hp hpb2
    have hpB : p ∣ B := by rw [← hb2]; exact Nat.dvd_mul_left_of_dvd hpb 2
    have hpgAB : p ∣ Nat.gcd A B := Nat.dvd_gcd hpA hpB
    rw [hcop] at hpgAB
    have := Nat.le_of_dvd (by omega) hpgAB
    have := hp.1; omega
  rcases coprime_mul_eq_sq hcop_rs hrs_eq with ⟨m, n, hrm, hsn⟩
  have hmpos : m > 0 := by rcases Nat.eq_zero_or_pos m with rfl | h; simp at hrm; omega; exact h
  have hnpos : n > 0 := by rcases Nat.eq_zero_or_pos n with rfl | h; simp at hsn; omega; exact h
  have hbm : b = m * n := by
    have hsq : b * b = (m * n) * (m * n) := by rw [← hrs_eq, hrm, hsn]; grind
    apply Classical.byContradiction; intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : b * b < (m * n) * (m * n) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
    · have : (m * n) * (m * n) < b * b := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega
  refine ⟨m, n, hmpos, hnpos, ?_, ?_⟩
  · rw [hAeq, hrm, hsn]
  · rw [← hb2, hbm]; grind

theorem pair_to_quartic {A B C D : Nat}
    (hA : A > 0) (hB : B > 0) (hC : C > 0) (_hD : D > 0)
    (h1 : A * A = B * B + C * C)
    (h2 : D * D = A * A + 4 * (B * B)) :
    ∃ m n D' : Nat, m > 0 ∧ n > 0 ∧ D' ≤ D ∧
      m ^ 4 + 18 * m ^ 2 * n ^ 2 + n ^ 4 = D' ^ 2 := by
  let g := Nat.gcd A B
  have hgpos : g > 0 := Nat.gcd_pos_of_pos_left B hA
  obtain ⟨A1, hA1⟩ := Nat.gcd_dvd_left A B
  obtain ⟨B1, hB1⟩ := Nat.gcd_dvd_right A B
  have hcop : Nat.gcd A1 B1 = 1 := by
    have hm := Nat.gcd_mul_left g A1 B1
    rw [← hA1, ← hB1] at hm
    exact (Nat.mul_left_cancel hgpos (by simpa [g] using hm)).symm
  have hA1pos : A1 > 0 := by rcases Nat.eq_zero_or_pos A1 with rfl | h; simp at hA1; omega; exact h
  have hB1pos : B1 > 0 := by rcases Nat.eq_zero_or_pos B1 with rfl | h; simp at hB1; omega; exact h
  -- g divides C and D as well (via g^2 ∣ C^2 and g^2 ∣ D^2)
  have hdvd_of_sq : ∀ x y : Nat, y > 0 → y * y ∣ x * x → y ∣ x := by
    intro x y hy hdvd
    -- gcd(x, y)^2 = gcd(x^2, y^2) = y^2, hence gcd(x, y) = y, so y ∣ x!
    have hgc : Nat.gcd (x * x) (y * y) = y * y := by
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, Nat.mul_comm (y * y) k]
      have h1 : Nat.gcd (k * (y * y)) (y * y) = Nat.gcd k 1 * (y * y) := by
        simp [Nat.one_mul]
      rw [h1, Nat.gcd_one_right, Nat.one_mul]
    rw [gcd_sq] at hgc
    have heq : Nat.gcd x y = y := by
      apply Classical.byContradiction; intro hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
      · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
    rw [← heq]
    exact Nat.gcd_dvd_left x y
  have hgC : g ∣ C := by
    apply hdvd_of_sq C g hgpos
    have hle : B1 * B1 ≤ A1 * A1 := by
      have : g * g * (B1 * B1) ≤ g * g * (A1 * A1) := by
        have hL : g * g * (B1 * B1) = B * B := by rw [hB1]; grind
        have hR : g * g * (A1 * A1) = A * A := by rw [hA1]; grind
        rw [hL, hR]; omega
      exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos hgpos hgpos)
    exact ⟨A1 * A1 - B1 * B1, by
      have hL : g * g * (B1 * B1) = B * B := by rw [hB1]; grind
      have hR : g * g * (A1 * A1) = A * A := by rw [hA1]; grind
      have : g * g * (A1 * A1 - B1 * B1) + g * g * (B1 * B1) = g * g * (A1 * A1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      rw [hL, hR] at this; omega⟩
  have hgD : g ∣ D := by
    apply hdvd_of_sq D g hgpos
    exact ⟨A1 * A1 + 4 * (B1 * B1), by
      have hL : g * g * (B1 * B1) = B * B := by rw [hB1]; grind
      have hR : g * g * (A1 * A1) = A * A := by rw [hA1]; grind
      rw [h2, ← hL, ← hR]; grind⟩
  obtain ⟨C1, hC1⟩ := hgC
  obtain ⟨D1, hD1⟩ := hgD
  have hC1pos : C1 > 0 := by rcases Nat.eq_zero_or_pos C1 with rfl | h; simp at hC1; omega; exact h
  have hD1le : D1 ≤ D := by
    have : 1 * D1 ≤ g * D1 := Nat.mul_le_mul_right D1 hgpos
    omega
  have hgg : g * g > 0 := Nat.mul_pos hgpos hgpos
  have h1' : A1 * A1 = B1 * B1 + C1 * C1 := by
    apply Nat.mul_left_cancel hgg
    have : g * g * (A1 * A1) = A * A := by rw [hA1]; grind
    have hR : g * g * (B1 * B1 + C1 * C1) = B * B + C * C := by rw [hB1, hC1]; grind
    rw [this, hR, h1]
  have h2' : D1 * D1 = A1 * A1 + 4 * (B1 * B1) := by
    apply Nat.mul_left_cancel hgg
    have hL : g * g * (D1 * D1) = D * D := by rw [hD1]; grind
    have hR : g * g * (A1 * A1 + 4 * (B1 * B1)) = A * A + 4 * (B * B) := by rw [hA1, hB1]; grind
    rw [hL, hR, h2]
  -- Prove B1 must be even (otherwise A1 odd & B1 odd => D1^2 ≡ 1 + 4 = 5 (mod 8), impossible!)
  have hB1even : B1 % 2 = 0 := by
    apply Classical.byContradiction; intro hodd
    have hB1o : B1 % 2 = 1 := by omega
    have hA1o : A1 % 2 = 1 := by
      apply Classical.byContradiction; intro hA1e
      have hA1_0 : A1 % 2 = 0 := by omega
      -- Then A1^2 ≡ 0 (mod 4), B1^2 ≡ 1 (mod 4) => C1^2 ≡ 3 (mod 4), impossible!
      have hA4 : (A1 * A1) % 4 = 0 := by
        have : A1 = 2 * (A1 / 2) := by omega
        rw [this]; grind
      have hB4 : (B1 * B1) % 4 = 1 := by
        have : B1 = 2 * (B1 / 2) + 1 := by omega
        rw [this]; grind
      have hC4 : (C1 * C1) % 4 = 3 := by omega
      have hCm : (C1 % 4) * (C1 % 4) % 4 = 3 := by rw [← Nat.mul_mod]; exact hC4
      have : C1 % 4 = 0 ∨ C1 % 4 = 1 ∨ C1 % 4 = 2 ∨ C1 % 4 = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] at hCm <;> omega
    -- Now A1 odd => A1^2 ≡ 1 (mod 8), B1 odd => 4*B1^2 ≡ 4 (mod 8) => D1^2 ≡ 5 (mod 8), impossible!
    have hA8 : (A1 * A1) % 8 = 1 := by
      have hm : A1 % 8 = 1 ∨ A1 % 8 = 3 ∨ A1 % 8 = 5 ∨ A1 % 8 = 7 := by omega
      have hsq : (A1 * A1) % 8 = ((A1 % 8) * (A1 % 8)) % 8 := Nat.mul_mod A1 A1 8
      rcases hm with h | h | h | h <;> rw [h] at hsq <;> omega
    have h4B8 : (4 * (B1 * B1)) % 8 = 4 := by
      have : B1 = 2 * (B1 / 2) + 1 := by omega
      rw [this]; grind
    have hD8 : (D1 * D1) % 8 = 5 := by omega
    have hDm : ((D1 % 8) * (D1 % 8)) % 8 = 5 := by rw [← Nat.mul_mod]; exact hD8
    have : D1 % 8 = 0 ∨ D1 % 8 = 1 ∨ D1 % 8 = 2 ∨ D1 % 8 = 3 ∨
           D1 % 8 = 4 ∨ D1 % 8 = 5 ∨ D1 % 8 = 6 ∨ D1 % 8 = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> rw [h] at hDm <;> omega
  rcases pyth_even_leg_param h1' hcop hB1pos hC1pos hB1even with ⟨m, n, hm, hn, hA1eq, hB1eq⟩
  refine ⟨m, n, D1, hm, hn, hD1le, ?_⟩
  have hpow : m ^ 4 + 18 * m ^ 2 * n ^ 2 + n ^ 4 = A1 * A1 + 4 * (B1 * B1) := by
    rw [hA1eq, hB1eq]
    simp [Nat.pow_succ]
    grind
  rw [hpow, ← h2', Nat.pow_two]

/-- **Main Descent Theorem (Module 21):**
    The quartic equation `u^4 + 18*u^2*v^2 + v^4 = Y^2` has NO solutions
    in positive natural numbers `u > 0, v > 0`.
    Proved completely in pure-core Lean 4 via `Nat.strongRecOn`. -/
theorem quartic_18_no_nontrivial_solution :
    ∀ Y u v : Nat, u > 0 → v > 0 → u ^ 4 + 18 * u ^ 2 * v ^ 2 + v ^ 4 ≠ Y ^ 2 := by
  intro Y
  refine Nat.strongRecOn Y ?_
  intro Y ih u v hu hv heq
  -- Basic lower bound on Y
  have hY2_ge : Y * Y ≥ 20 := by
    have h1 : u ^ 4 ≥ 1 := Nat.one_le_pow 4 u hu
    have h2 : v ^ 4 ≥ 1 := Nat.one_le_pow 4 v hv
    have h3 : u ^ 2 ≥ 1 := Nat.one_le_pow 2 u hu
    have h4 : v ^ 2 ≥ 1 := Nat.one_le_pow 2 v hv
    have h5 : 18 * u ^ 2 * v ^ 2 ≥ 18 := by
      have : u ^ 2 * v ^ 2 ≥ 1 := Nat.mul_le_mul h3 h4
      rw [Nat.mul_assoc]; omega
    have hYsq : Y ^ 2 = Y * Y := Nat.pow_two Y
    omega
  have hY_ge5 : Y ≥ 5 := by
    apply Classical.byContradiction; intro hlt
    have hYle4 : Y ≤ 4 := by omega
    have : Y * Y ≤ 16 := Nat.mul_le_mul hYle4 hYle4
    omega
  -- Step 1: Reduce to gcd(u, v) = 1
  by_cases hcop : Nat.gcd u v = 1
  · -- Step 2: Construct M1, M2, M3 and N1, N2, N3
    have hY2 : Y * Y = u * u * (u * u) + 18 * (u * u) * (v * v) + v * v * (v * v) := by
      have hYsq : Y ^ 2 = Y * Y := Nat.pow_two Y
      have hu4 : u ^ 4 = u * u * (u * u) := by simp [Nat.pow_succ]; grind
      have hv4 : v ^ 4 = v * v * (v * v) := by simp [Nat.pow_succ]; grind
      have hu2 : u ^ 2 = u * u := Nat.pow_two u
      have hv2 : v ^ 2 = v * v := Nat.pow_two v
      rw [hYsq, hu4, hv4, hu2, hv2] at heq
      exact heq.symm
    have hM3_pos : Y + u * u > v * v := by
      apply Classical.byContradiction; intro hle
      have h1 : Y + u * u ≤ v * v := by omega
      have h2 : Y ≤ v * v - u * u := by omega
      have h3 : Y * Y ≤ (v * v - u * u) * (v * v - u * u) := Nat.mul_le_mul h2 h2
      have huv_le : u * u ≤ v * v := by omega
      have hsub : v * v - u * u + u * u = v * v := Nat.sub_add_cancel huv_le
      have h4 : (v * v - u * u) * (v * v - u * u) + 2 * (u * u) * (v * v) =
          u * u * (u * u) + v * v * (v * v) := by grind
      have huv_pos : u * u * (v * v) > 0 := Nat.mul_pos (Nat.mul_pos hu hu) (Nat.mul_pos hv hv)
      have h20 : 20 * (u * u * (v * v)) = 18 * (u * u) * (v * v) + 2 * (u * u) * (v * v) := by grind
      omega
    have hparity : (Y + u * u + v * v) % 2 = 0 := by
      have hsq_mod : (Y * Y) % 2 = (u * u + v * v) % 2 := by
        have hm1 : (u * u * (u * u)) % 2 = (u * u) % 2 := by
          have : (u * u) % 2 = 0 ∨ (u * u) % 2 = 1 := by omega
          rcases this with h | h <;> rw [Nat.mul_mod, h] <;> omega
        have hm2 : (v * v * (v * v)) % 2 = (v * v) % 2 := by
          have : (v * v) % 2 = 0 ∨ (v * v) % 2 = 1 := by omega
          rcases this with h | h <;> rw [Nat.mul_mod, h] <;> omega
        have hm3 : (18 * (u * u) * (v * v)) % 2 = 0 := by
          have : 18 * (u * u) * (v * v) = 2 * (9 * (u * u) * (v * v)) := by grind
          omega
        rw [hY2]
        omega
      have hY_mod : Y % 2 = (Y * Y) % 2 := by
        have : Y % 2 = 0 ∨ Y % 2 = 1 := by omega
        rcases this with h | h <;> rw [Nat.mul_mod, h] <;> omega
      omega
    let N1 := (Y + u * u + 9 * (v * v)) / 2
    let N2 := (Y + u * u + v * v) / 2
    let N3 := (Y + u * u - v * v) / 2
    have h2N1 : 2 * N1 = Y + u * u + 9 * (v * v) := by omega
    have h2N2 : 2 * N2 = Y + u * u + v * v := by omega
    have h2N3 : 2 * N3 = Y + u * u - v * v := by omega
    have h12 : N1 = N2 + 4 * (v * v) := by omega
    have h23 : N2 = N3 + v * v := by omega
    have hN3pos : N3 > 0 := by omega
    have hN2pos : N2 > 0 := by omega
    have hN1pos : N1 > 0 := by omega
    have hprod : N2 * N3 = u * u * N1 := by
      apply Nat.mul_left_cancel (show 4 > 0 by omega)
      have hL : 4 * (N2 * N3) = (2 * N2) * (2 * N3) := by grind
      have hR : 4 * (u * u * N1) = 2 * (u * u) * (2 * N1) := by grind
      rw [hL, hR, h2N1, h2N2, h2N3]
      let S := Y + u * u
      have hSv : v * v ≤ S := by omega
      have hsubS : S - v * v + v * v = S := Nat.sub_add_cancel hSv
      have hdiff : (S + v * v) * (S - v * v) + v * v * (v * v) = S * S := by grind
      have hSS : S * S = Y * Y + 2 * (u * u) * Y + u * u * (u * u) := by grind
      have hcalc : (Y * Y + 2 * (u * u) * Y + u * u * (u * u)) =
          2 * (u * u) * (S + 9 * (v * v)) + v * v * (v * v) := by
        rw [hY2]; grind
      dsimp [S] at hdiff hSS hcalc
      omega
    -- Step 3: Squarefree decompositions of N1, N2, N3
    rcases squarefree_decomp N1 hN1pos with ⟨d1, z1, hd1, hz1, hN1eq⟩
    rcases squarefree_decomp N2 hN2pos with ⟨d2, z2, hd2, hz2, hN2eq⟩
    rcases squarefree_decomp N3 hN3pos with ⟨d3, z3, hd3, hz3, hN3eq⟩
    have hd1_25 : d1 = 1 ∨ d1 = 2 ∨ d1 = 5 ∨ d1 = 10 := by
      apply squarefree_only_2_5 hd1
      intro p hp hpd1
      apply Classical.byContradiction; intro hnot
      have hp2 : p ≠ 2 := fun h => hnot (Or.inl h)
      have hp5 : p ≠ 5 := fun h => hnot (Or.inr h)
      have := prime_not_dvd_d_triple hv hu hcop h12 h23 hprod hN1eq hN2eq hN3eq hd1 hd2 hd3 hz1 hz2 hz3 hp hp2 hp5
      exact this.1 hpd1
    have hd2_25 : d2 = 1 ∨ d2 = 2 ∨ d2 = 5 ∨ d2 = 10 := by
      apply squarefree_only_2_5 hd2
      intro p hp hpd2
      apply Classical.byContradiction; intro hnot
      have hp2 : p ≠ 2 := fun h => hnot (Or.inl h)
      have hp5 : p ≠ 5 := fun h => hnot (Or.inr h)
      have := prime_not_dvd_d_triple hv hu hcop h12 h23 hprod hN1eq hN2eq hN3eq hd1 hd2 hd3 hz1 hz2 hz3 hp hp2 hp5
      exact this.2.1 hpd2
    have hd3_25 : d3 = 1 ∨ d3 = 2 ∨ d3 = 5 ∨ d3 = 10 := by
      apply squarefree_only_2_5 hd3
      intro p hp hpd3
      apply Classical.byContradiction; intro hnot
      have hp2 : p ≠ 2 := fun h => hnot (Or.inl h)
      have hp5 : p ≠ 5 := fun h => hnot (Or.inr h)
      have := prime_not_dvd_d_triple hv hu hcop h12 h23 hprod hN1eq hN2eq hN3eq hd1 hd2 hd3 hz1 hz2 hz3 hp hp2 hp5
      exact this.2.2 hpd3
    -- Product d1*d2*d3 is a square: (d1*d2*d3)*(z1*z2*z3)^2 = N1*N2*N3 = (u*N1)^2
    have hprod_sq : ∃ K : Nat, d1 * d2 * d3 = K * K := by
      have hN123 : (d1 * d2 * d3) * ((z1 * z2 * z3) * (z1 * z2 * z3)) = (u * N1) * (u * N1) := by
        have h1 : N1 * (N2 * N3) = (u * N1) * (u * N1) := by rw [hprod]; grind
        rw [← h1, hN1eq, hN2eq, hN3eq]; grind
      have hzz : z1 * z2 * z3 > 0 := Nat.mul_pos (Nat.mul_pos hz1 hz2) hz3
      have hdvd : (z1 * z2 * z3) * (z1 * z2 * z3) ∣ (u * N1) * (u * N1) :=
        ⟨d1 * d2 * d3, by rw [← hN123, Nat.mul_comm]⟩
      -- Hence z1*z2*z3 ∣ u*N1
      have hdiv : z1 * z2 * z3 ∣ u * N1 := by
        have hgc : Nat.gcd ((u * N1) * (u * N1)) ((z1 * z2 * z3) * (z1 * z2 * z3)) =
            (z1 * z2 * z3) * (z1 * z2 * z3) := by
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, Nat.mul_comm _ q]
          have := Nat.gcd_mul_right q 1 ((z1 * z2 * z3) * (z1 * z2 * z3))
          simp
        rw [gcd_sq] at hgc
        have heqg : Nat.gcd (u * N1) (z1 * z2 * z3) = z1 * z2 * z3 := by
          apply Classical.byContradiction; intro hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
          · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
        rw [← heqg]; exact Nat.gcd_dvd_left _ _
      obtain ⟨K, hK⟩ := hdiv
      refine ⟨K, ?_⟩
      apply Nat.mul_right_cancel (Nat.mul_pos hzz hzz)
      rw [hN123, hK]; grind
    obtain ⟨K, hK⟩ := hprod_sq
    have he1 : d1 * (z1 * z1) = d2 * (z2 * z2) + 4 * (v * v) := by rw [← hN1eq, ← hN2eq, h12]
    have he2 : d2 * (z2 * z2) = d3 * (z3 * z3) + v * v := by rw [← hN2eq, ← hN3eq, h23]
    have hsumpos : z1 + z2 + z3 + v > 0 := by omega
    -- Step 4: Eliminate 14 forbidden classes, leaving only (1,1,1) and (5,1,5)
    have htwo : (d1 = 1 ∧ d2 = 1 ∧ d3 = 1) ∨ (d1 = 5 ∧ d2 = 1 ∧ d3 = 5) := by
      have kill_mod8 : mod8Check d1 d2 d3 = true → False := by
        intro hchk
        rcases reduce_prim 2 d1 d2 d3 (by omega) _ z1 z2 z3 v rfl hsumpos he1 he2 with
          ⟨a1, a2, a3, w, hprim, ha1, ha2⟩
        exact mod8_sound hchk hprim ha1 ha2
      rcases sq_product_16_classes hd1_25 hd2_25 hd3_25 hK with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact False.elim (kill_mod8 chk_1_2_2)
      · exfalso
        rcases reduce_prim 5 1 5 5 (by omega) _ z1 z2 z3 v rfl hsumpos he1 he2 with
          ⟨a1, a2, a3, w, hprim, ha1, ha2⟩
        exact elim_1_5_5 hprim ha1 ha2
      · exact False.elim (kill_mod8 chk_1_10_10)
      · exact False.elim (kill_mod8 chk_2_1_2)
      · exact False.elim (kill_mod8 chk_2_2_1)
      · exact False.elim (kill_mod8 chk_2_5_10)
      · exact False.elim (kill_mod8 chk_2_10_5)
      · exact Or.inr ⟨rfl, rfl, rfl⟩
      · exact False.elim (kill_mod8 chk_5_2_10)
      · exfalso
        rcases reduce_prim 5 5 5 1 (by omega) _ z1 z2 z3 v rfl hsumpos he1 he2 with
          ⟨a1, a2, a3, w, hprim, ha1, ha2⟩
        exact elim_5_5_1 hprim ha1 ha2
      · exact False.elim (kill_mod8 chk_5_10_2)
      · exact False.elim (kill_mod8 chk_10_1_10)
      · exact False.elim (kill_mod8 chk_10_2_5)
      · exact False.elim (kill_mod8 chk_10_5_2)
      · exact False.elim (kill_mod8 chk_10_10_1)
    -- Step 5: In BOTH surviving cases, descend strictly on Y!
    have h_uu : u * u ≤ u * u * (u * u) := by
      have : 1 ≤ u * u := Nat.mul_pos hu hu
      have := Nat.mul_le_mul_left (u * u) this
      simpa using this
    have h_vv : 9 * (v * v) < 18 * (u * u) * (v * v) := by
      have : 1 ≤ u * u := Nat.mul_pos hu hu
      have hv2pos : v * v > 0 := Nat.mul_pos hv hv
      have h1 : 18 * (v * v) ≤ 18 * (u * u) * (v * v) := by
        have := Nat.mul_le_mul_right (v * v) (Nat.mul_le_mul_left 18 this)
        simpa using this
      omega
    have h_YltY2 : Y < Y * Y := by
      have : Y * 1 < Y * Y := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      simpa using this
    rcases htwo with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · -- Case (1, 1, 1): z2^2 = v^2 + z3^2 and z1^2 = z2^2 + 4*v^2, with z1 < Y!
      have hz1_lt_Y : z1 < Y := by
        have hsq : z1 * z1 < Y * Y := by
          have : 2 * (z1 * z1) = Y + u * u + 9 * (v * v) := by rw [← h2N1, hN1eq]; omega
          have : 2 * (Y * Y) = Y * Y + u * u * (u * u) + 18 * (u * u) * (v * v) + v * v * (v * v) := by omega
          omega
        apply Classical.byContradiction; intro hge
        have : Y * Y ≤ z1 * z1 := Nat.mul_le_mul (by omega) (by omega)
        omega
      rcases pair_to_quartic hz2 hv hz3 hz1 (by omega) (by omega) with
        ⟨m, n, D', hm, hn, hD'le, hnew⟩
      exact ih D' (by omega) m n hm hn hnew
    · -- Case (5, 1, 5): z1^2 = z3^2 + v^2 and z2^2 = z1^2 + 4*z3^2, with z2 < Y!
      have h1_5 : z1 * z1 = z3 * z3 + v * v := by omega
      have h2_5 : z2 * z2 = z1 * z1 + 4 * (z3 * z3) := by omega
      have hz2_lt_Y : z2 < Y := by
        have hsq : z2 * z2 < Y * Y := by
          have : 2 * (z2 * z2) = Y + u * u + v * v := by rw [← h2N2, hN2eq]; omega
          have : 2 * (Y * Y) = Y * Y + u * u * (u * u) + 18 * (u * u) * (v * v) + v * v * (v * v) := by omega
          omega
        apply Classical.byContradiction; intro hge
        have : Y * Y ≤ z2 * z2 := Nat.mul_le_mul (by omega) (by omega)
        omega
      rcases pair_to_quartic hz1 hz3 hv hz2 h1_5 h2_5 with
        ⟨m, n, D', hm, hn, hD'le, hnew⟩
      exact ih D' (by omega) m n hm hn hnew
  · -- Non-coprime case: divide (u, v) by g = gcd(u, v) > 1 and Y by g^2!
    let g := Nat.gcd u v
    have hgpos : g > 0 := Nat.gcd_pos_of_pos_left v hu
    have hgge2 : g ≥ 2 := by omega
    obtain ⟨u1, hu1⟩ := Nat.gcd_dvd_left u v
    obtain ⟨v1, hv1⟩ := Nat.gcd_dvd_right u v
    have hu1pos : u1 > 0 := by rcases Nat.eq_zero_or_pos u1 with rfl | h; simp at hu1; omega; exact h
    have hv1pos : v1 > 0 := by rcases Nat.eq_zero_or_pos v1 with rfl | h; simp at hv1; omega; exact h
    have hg4_dvd : (g * g) * (g * g) ∣ Y * Y := by
      refine ⟨u1 ^ 4 + 18 * u1 ^ 2 * v1 ^ 2 + v1 ^ 4, ?_⟩
      rw [← Nat.pow_two, ← heq, hu1, hv1]
      simp [Nat.pow_succ]; grind
    have hg2_dvd_Y : g * g ∣ Y := by
      have hgc : Nat.gcd (Y * Y) ((g * g) * (g * g)) = (g * g) * (g * g) := by
        obtain ⟨q, hq⟩ := hg4_dvd
        rw [hq, Nat.mul_comm _ q]
        simp
      rw [gcd_sq] at hgc
      have heqg : Nat.gcd Y (g * g) = g * g := by
        apply Classical.byContradiction; intro hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
        · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
      rw [← heqg]; exact Nat.gcd_dvd_left _ _
    obtain ⟨Y1, hY1⟩ := hg2_dvd_Y
    have hY1pos : Y1 > 0 := by rcases Nat.eq_zero_or_pos Y1 with rfl | h; simp at hY1; omega; exact h
    have hgg : g * g ≥ 4 := Nat.mul_le_mul hgge2 hgge2
    have hY1lt : Y1 < Y := by
      have : 4 * Y1 ≤ (g * g) * Y1 := Nat.mul_le_mul_right Y1 hgg
      omega
    have hnew : u1 ^ 4 + 18 * u1 ^ 2 * v1 ^ 2 + v1 ^ 4 = Y1 ^ 2 := by
      have hg4pos : (g * g) * (g * g) > 0 := Nat.mul_pos (Nat.mul_pos hgpos hgpos) (Nat.mul_pos hgpos hgpos)
      apply Nat.mul_left_cancel hg4pos
      have hL : (g * g) * (g * g) * (u1 ^ 4 + 18 * u1 ^ 2 * v1 ^ 2 + v1 ^ 4) =
          u ^ 4 + 18 * u ^ 2 * v ^ 2 + v ^ 4 := by
        rw [hu1, hv1]; simp [Nat.pow_succ]; grind
      have hR : (g * g) * (g * g) * Y1 ^ 2 = Y ^ 2 := by
        rw [hY1]; simp [Nat.pow_succ]; grind
      rw [hL, hR, heq]
    exact ih Y1 hY1lt u1 v1 hu1pos hv1pos hnew

/-! ## Section 4: Saunderson Parametrization, d=1 Counterexample & Spohn's Theorem -/

/-- Exact polynomial reduction for the (u, v, w) parametrization over Int. -/
theorem saunderson_sum_sq_factorization (u v w : Int) :
    (u * (4 * v ^ 2 - w ^ 2)) ^ 2 + (v * (4 * u ^ 2 - w ^ 2)) ^ 2 + (4 * u * v * w) ^ 2
      = (u ^ 2 + v ^ 2) * (16 * u ^ 2 * v ^ 2 + w ^ 4) := by
  grind

/-- Exact face-diagonal square identities for the (u, v, w) parametrization over Int. -/
theorem saunderson_face_diagonals (u v w : Int) :
    (u * (4 * v ^ 2 - w ^ 2)) ^ 2 + (4 * u * v * w) ^ 2 = (u * (4 * v ^ 2 + w ^ 2)) ^ 2 ∧
    (v * (4 * u ^ 2 - w ^ 2)) ^ 2 + (4 * u * v * w) ^ 2 = (v * (4 * u ^ 2 + w ^ 2)) ^ 2 := by
  constructor <;> grind

/-- Audit Theorem (Passport v5.0 Plan Item 1):
    Without imposing u^2 + v^2 = w^2 (or the third face diagonal a^2 + b^2 = d_ab^2),
    the standalone d=1 system {u^2+v^2 = X^2, w^4 + (4uv)^2 = Y^2, gcd = 1}
    DOES have nontrivial solutions (face cuboids), e.g. (u,v,w,X,Y) = (21,20,15,29,1695). -/
theorem exists_nontrivial_d1_without_saunderson :
    ∃ u v w X Y : Nat,
      u > 0 ∧ v > 0 ∧ w > 0 ∧
      u ^ 2 + v ^ 2 = X ^ 2 ∧
      (w ^ 2) ^ 2 + (4 * u * v) ^ 2 = Y ^ 2 ∧
      Nat.gcd (u ^ 2 + v ^ 2) (w ^ 4 + 16 * u ^ 2 * v ^ 2) = 1 ∧
      ∀ d_ab : Nat, d_ab ^ 2 ≠ (u * (4 * v ^ 2 - w ^ 2)) ^ 2 + (v * (4 * u ^ 2 - w ^ 2)) ^ 2 := by
  refine ⟨21, 20, 15, 29, 1695, by omega, by omega, by omega, by decide, by decide, by decide, ?_⟩
  intro d_ab h
  -- 28875^2 + 30780^2 = 1781174025, strictly between 42203^2 = 1781093209 and 42204^2 = 1781177616
  have hval : (21 * (4 * 20 ^ 2 - 15 ^ 2)) ^ 2 + (20 * (4 * 21 ^ 2 - 15 ^ 2)) ^ 2 = 1781174025 := by decide
  rw [hval, Nat.pow_two] at h
  by_cases hle : d_ab ≤ 42203
  · have : d_ab * d_ab ≤ 42203 * 42203 := Nat.mul_le_mul hle hle
    omega
  · have : 42204 * 42204 ≤ d_ab * d_ab := Nat.mul_le_mul (by omega) (by omega)
    omega

/-- **Spohn's Theorem (Saunderson Branch Closure, Module 21):**
    For any positive Pythagorean triple u^2 + v^2 = w^2,
    the second factor w^4 + (4*u*v)^2 is NEVER a square. -/
theorem saunderson_second_factor_not_sq {u v w Y : Nat}
    (hu : u > 0) (hv : v > 0) (hpyth : u ^ 2 + v ^ 2 = w ^ 2) :
    w ^ 4 + (4 * u * v) ^ 2 ≠ Y ^ 2 := by
  intro heq
  apply quartic_18_no_nontrivial_solution Y u v hu hv
  have hw4 : w ^ 4 = (u ^ 2 + v ^ 2) * (u ^ 2 + v ^ 2) := by
    have : w ^ 4 = w ^ 2 * w ^ 2 := by simp [Nat.pow_succ]; grind
    rw [this, ← hpyth]
  rw [hw4] at heq
  have : u ^ 4 + 18 * u ^ 2 * v ^ 2 + v ^ 4 = (u ^ 2 + v ^ 2) * (u ^ 2 + v ^ 2) + (4 * u * v) ^ 2 := by
    simp [Nat.pow_succ]; grind
  rw [this, heq]

/-- **Main Corollary (`saunderson_no_perfect_cuboid`):**
    No Saunderson Euler brick (u^2 + v^2 = w^2, u > 0, v > 0) can have an integer space diagonal g. -/
theorem saunderson_no_perfect_cuboid {u v w g : Nat}
    (hu : u > 0) (hv : v > 0) (hw : w > 0)
    (hpyth : u ^ 2 + v ^ 2 = w ^ 2) :
    (u ^ 2 + v ^ 2) * (16 * u ^ 2 * v ^ 2 + w ^ 4) ≠ g ^ 2 := by
  intro heq
  rw [hpyth] at heq
  -- w^2 ∣ g^2 => w ∣ g
  have hwdvd : w ∣ g := by
    have hsq : w * w ∣ g * g := ⟨16 * u ^ 2 * v ^ 2 + w ^ 4, by
      rw [← Nat.pow_two, ← Nat.pow_two, heq]⟩
    have hgc : Nat.gcd (g * g) (w * w) = w * w := by
      obtain ⟨q, hq⟩ := hsq
      rw [hq, Nat.mul_comm _ q]
      have := Nat.gcd_mul_right q 1 (w * w)
      simp
    rw [gcd_sq] at hgc
    have heqg : Nat.gcd g w = w := by
      apply Classical.byContradiction; intro hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
      · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
    rw [← heqg]; exact Nat.gcd_dvd_left g w
  obtain ⟨Y, hY⟩ := hwdvd
  have hYeq : w ^ 4 + (4 * u * v) ^ 2 = Y ^ 2 := by
    have hw2pos : w ^ 2 > 0 := Nat.pow_pos hw
    apply Nat.mul_left_cancel hw2pos
    have hL : w ^ 2 * (w ^ 4 + (4 * u * v) ^ 2) = w ^ 2 * (16 * u ^ 2 * v ^ 2 + w ^ 4) := by
      simp [Nat.pow_succ]; grind
    have hR : w ^ 2 * Y ^ 2 = g ^ 2 := by rw [hY]; simp [Nat.pow_succ]; grind
    rw [hL, hR, heq]
  exact saunderson_second_factor_not_sq hu hv hpyth hYeq

#print axioms saunderson_sum_sq_factorization
#print axioms exists_nontrivial_d1_without_saunderson
#print axioms quartic_18_no_nontrivial_solution
#print axioms saunderson_second_factor_not_sq
#print axioms saunderson_no_perfect_cuboid

end Module21
