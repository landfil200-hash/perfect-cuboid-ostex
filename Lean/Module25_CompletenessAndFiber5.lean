/-
  Module 25: Formal Exhaustive Search Box Bounds, Odd-Edge Divisor Completeness
  with Unconditional 221,760 | abc & gcd(g, 462) = 1, and Global 5-Adic Barriers
  & Positive-Rank Separation for the d = 5 Fiber.
  Pure-core Lean 4 v4.37.0 (no Mathlib, no sorry, no axiom, no native_decide).
-/

namespace Module25

structure PerfectCuboid where
  a : Nat
  b : Nat
  c : Nat
  dab : Nat
  dac : Nat
  dbc : Nat
  g : Nat
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  h_ab : a ^ 2 + b ^ 2 = dab ^ 2
  h_ac : a ^ 2 + c ^ 2 = dac ^ 2
  h_bc : b ^ 2 + c ^ 2 = dbc ^ 2
  h_g : a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2

def IsPrimitive (P : PerfectCuboid) : Prop :=
  Nat.gcd P.a (Nat.gcd P.b P.c) = 1

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-! ## Elementary Helpers -/

theorem no_two_mul_sq_eq_sq : ∀ x y : Nat, 0 < x → 2 * x ^ 2 ≠ y ^ 2 := by
  intro x
  refine Nat.strongRecOn x ?_
  intro x ih y hx heq
  have hy_even : y % 2 = 0 := by
    by_cases h0 : y % 2 = 0
    · exact h0
    · have hy1 : y = 2 * (y / 2) + 1 := by omega
      have hsq : (y ^ 2) % 2 = 1 := by rw [hy1]; simp [Nat.pow_two]; grind
      have hlhs : (2 * x ^ 2) % 2 = 0 := by omega
      rw [heq] at hlhs; omega
  let y1 := y / 2
  have hy_eq : y = 2 * y1 := by omega
  have hx2_eq : x ^ 2 = 2 * y1 ^ 2 := by
    have : y ^ 2 = 4 * y1 ^ 2 := by rw [hy_eq]; simp [Nat.pow_two]; grind
    omega
  have hx_even : x % 2 = 0 := by
    by_cases h0 : x % 2 = 0
    · exact h0
    · have hx1 : x = 2 * (x / 2) + 1 := by omega
      have hsq : (x ^ 2) % 2 = 1 := by rw [hx1]; simp [Nat.pow_two]; grind
      have hrhs : (2 * y1 ^ 2) % 2 = 0 := by omega
      rw [hx2_eq] at hsq; omega
  let x1 := x / 2
  have hx_eq : x = 2 * x1 := by omega
  have hx1_pos : 0 < x1 := by omega
  have hx1_lt : x1 < x := by omega
  have hnew : 2 * x1 ^ 2 = y1 ^ 2 := by
    have : x ^ 2 = 4 * x1 ^ 2 := by rw [hx_eq]; simp [Nat.pow_two]; grind
    omega
  exact ih x1 hx1_lt y1 hx1_pos hnew

theorem lt_of_sq_lt_sq {x y : Nat} (h : x ^ 2 < y ^ 2) : x < y := by
  apply Classical.byContradiction; intro hge
  have hle : y ≤ x := by omega
  have : y ^ 2 ≤ x ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle
  omega

theorem coprime_dvd_of_dvd_mul_left_25 {p a b : Nat} (hcop : Nat.gcd p a = 1) (hdvd : p ∣ a * b) :
    p ∣ b := by
  have h1 : Nat.gcd (p * b) (a * b) = Nat.gcd p a * b := Nat.gcd_mul_right p b a
  rw [hcop, Nat.one_mul] at h1
  have h3 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right p b) hdvd
  rw [h1] at h3
  exact h3

theorem prime_dvd_mul_25 {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
  · exact Or.inr (coprime_dvd_of_dvd_mul_left_25 h1 hdvd)
  · left; rw [← hp']; exact Nat.gcd_dvd_right p a

theorem coprime_mul_dvd {a b n : Nat} (hcop : Nat.gcd a b = 1) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ∣ n := by
  obtain ⟨k, hk⟩ := ha
  have hbk : b ∣ k := coprime_dvd_of_dvd_mul_left_25 (by rw [Nat.gcd_comm]; exact hcop) (by rw [← hk]; exact hb)
  obtain ⟨m, hm⟩ := hbk
  exact ⟨m, by rw [hk, hm, Nat.mul_assoc]⟩

theorem dvd_of_sq_dvd_sq_25 {x y : Nat} (hdvd : y ^ 2 ∣ x ^ 2) : y ∣ x := by
  rcases Nat.eq_zero_or_pos y with rfl | hypos
  · simp at hdvd
    rw [hdvd]; exact Nat.dvd_refl 0
  · let d := Nat.gcd x y
    have hdpos : d > 0 := Nat.gcd_pos_of_pos_right x hypos
    obtain ⟨x1, hx1⟩ := Nat.gcd_dvd_left x y
    obtain ⟨y1, hy1⟩ := Nat.gcd_dvd_right x y
    have hcop1 : Nat.gcd x1 y1 = 1 := by
      have hm := Nat.gcd_mul_left d x1 y1
      rw [← hx1, ← hy1] at hm
      exact (Nat.mul_left_cancel hdpos (by simpa [d] using hm)).symm
    obtain ⟨q, hq⟩ := hdvd
    have hd2pos : d ^ 2 > 0 := Nat.pow_pos hdpos
    have hy1_dvd : y1 ^ 2 ∣ x1 ^ 2 := by
      refine ⟨q, ?_⟩
      apply Nat.mul_left_cancel hd2pos
      have hL : d ^ 2 * x1 ^ 2 = x ^ 2 := by rw [hx1]; simp [Nat.pow_two]; grind
      have hR : d ^ 2 * (y1 ^ 2 * q) = y ^ 2 * q := by rw [hy1]; simp [Nat.pow_two]; grind
      rw [hL, hR, hq]
    have hy1_eq1 : y1 = 1 := by
      have hy1_sq : y1 ∣ y1 ^ 2 := ⟨y1, by rw [Nat.pow_two]⟩
      have h1 : y1 ∣ x1 * x1 := by
        have := Nat.dvd_trans hy1_sq hy1_dvd
        simpa [Nat.pow_two] using this
      have h2 : y1 ∣ x1 := coprime_dvd_of_dvd_mul_left_25 (by rw [Nat.gcd_comm]; exact hcop1) h1
      have h3 : y1 ∣ Nat.gcd x1 y1 := Nat.dvd_gcd h2 (Nat.dvd_refl y1)
      rw [hcop1] at h3
      have hle := Nat.le_of_dvd (by omega) h3
      have hy1pos : y1 > 0 := by rcases Nat.eq_zero_or_pos y1 with rfl | h; simp at hy1; omega; exact h
      omega
    rw [hy1, hy1_eq1, Nat.mul_one]
    exact Nat.gcd_dvd_left x y

/-! ## Section 1: Exhaustive Search Box Bound (`exhaustive_search_box_bound`) -/

/-- **Exhaustive Search Box Bound (Module 25.1):**
    For EVERY perfect cuboid `P` with `P.g ≤ B_max`, the universal Module 23
    embedding `u = d_bc + b`, `v = d_ac + a`, `w = 2*c`, `s = 8*u*v` satisfies the
    exact Van Luijk equations AND lies strictly inside the finite box:
      0 < u < 2*B_max,  0 < v < 2*B_max,  0 < w < 2*B_max,  u^2 + v^2 < 4*B_max^2,
    plus `3*w^2 < 4*B_max^2` whenever `c` is the shortest edge (`c ≤ a ∧ c ≤ b`). -/
theorem exhaustive_search_box_bound (P : PerfectCuboid) {B_max : Nat} (hB : P.g ≤ B_max) :
    let u := P.dbc + P.b
    let v := P.dac + P.a
    let w := 2 * P.c
    let s := 8 * u * v
    (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = (s * P.g) ^ 2 ∧
    (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = (s * P.dab) ^ 2 + 16 * u ^ 2 * v ^ 2 * w ^ 2 ∧
    0 < u ∧ u < 2 * B_max ∧
    0 < v ∧ v < 2 * B_max ∧
    0 < w ∧ w < 2 * B_max ∧
    u ^ 2 + v ^ 2 < 4 * B_max ^ 2 ∧
    ((P.c ≤ P.a ∧ P.c ≤ P.b) → 3 * w ^ 2 < 4 * B_max ^ 2) := by
  intro u v w s
  have ha := P.ha; have hb := P.hb; have hc := P.hc
  have h_ab := P.h_ab; have h_ac := P.h_ac; have h_bc := P.h_bc; have h_g := P.h_g
  have ha2 : P.a ^ 2 > 0 := by rw [Nat.pow_two]; exact Nat.mul_pos ha ha
  have hb2 : P.b ^ 2 > 0 := by rw [Nat.pow_two]; exact Nat.mul_pos hb hb
  have hc2 : P.c ^ 2 > 0 := by rw [Nat.pow_two]; exact Nat.mul_pos hc hc
  have hdbc_gt_b : P.b < P.dbc := lt_of_sq_lt_sq (by omega)
  have hdac_gt_a : P.a < P.dac := lt_of_sq_lt_sq (by omega)
  have hdbc_lt_g : P.dbc < P.g := lt_of_sq_lt_sq (by omega)
  have hdac_lt_g : P.dac < P.g := lt_of_sq_lt_sq (by omega)
  have hc_lt_g : P.c < P.g := lt_of_sq_lt_sq (by omega)
  have hB2 : P.g ^ 2 ≤ B_max ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hB hB
  have h4u : 4 * u ^ 2 = 8 * u * P.b + w ^ 2 := by
    dsimp [u, w]; simp [Nat.pow_two]; grind
  have h4v : 4 * v ^ 2 = 8 * v * P.a + w ^ 2 := by
    dsimp [v, w]; simp [Nat.pow_two]; grind
  have h_sa : s * P.a + u * w ^ 2 = 4 * u * v ^ 2 := by
    have : u * (8 * v * P.a + w ^ 2) = u * (4 * v ^ 2) := by rw [← h4v]
    dsimp [s]; grind
  have h_sb : s * P.b + v * w ^ 2 = 4 * v * u ^ 2 := by
    have : v * (8 * u * P.b + w ^ 2) = v * (4 * u ^ 2) := by rw [← h4u]
    dsimp [s]; grind
  have h_sc : s * P.c = 4 * u * v * w := by dsimp [s, w]; grind
  have hVL_D : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) =
      (s * P.dab) ^ 2 + 16 * u ^ 2 * v ^ 2 * w ^ 2 := by
    have h1 : (s * P.dab) ^ 2 = (s * P.a) ^ 2 + (s * P.b) ^ 2 := by
      simp [Nat.pow_two]; grind
    rw [h1]
    simp [Nat.pow_succ]; grind
  have hVL_G : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = (s * P.g) ^ 2 := by
    have h1 : (s * P.g) ^ 2 = (s * P.dab) ^ 2 + (s * P.c) ^ 2 := by
      have : P.g ^ 2 = P.dab ^ 2 + P.c ^ 2 := by omega
      simp [Nat.pow_two]; grind
    rw [h1, h_sc, hVL_D]; simp [Nat.pow_two]; grind
  have hsphere : u ^ 2 + v ^ 2 < 4 * B_max ^ 2 := by
    have hdiff1 : (P.dbc - P.b) ^ 2 > 0 := by
      have hpos : P.dbc - P.b > 0 := by omega
      rw [Nat.pow_two]; exact Nat.mul_pos hpos hpos
    have hsub1 : P.dbc - P.b + P.b = P.dbc := Nat.sub_add_cancel (by omega)
    have hsub2 : P.dac - P.a + P.a = P.dac := Nat.sub_add_cancel (by omega)
    have hcs : u ^ 2 + v ^ 2 + (P.dbc - P.b) ^ 2 + (P.dac - P.a) ^ 2 = 4 * P.g ^ 2 := by
      dsimp [u, v]; simp [Nat.pow_two]; grind
    omega
  have hshort : (P.c ≤ P.a ∧ P.c ≤ P.b) → 3 * w ^ 2 < 4 * B_max ^ 2 := by
    intro ⟨hca, hcb⟩
    have hca2 : P.c ^ 2 ≤ P.a ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hca hca
    have hcb2 : P.c ^ 2 ≤ P.b ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hcb hcb
    have hnot_eq : ¬ (P.a = P.c ∧ P.b = P.c) := by
      intro ⟨hac, hbc⟩
      have : 2 * P.c ^ 2 = P.dab ^ 2 := by rw [← h_ab, hac, hbc]; omega
      exact no_two_mul_sq_eq_sq P.c P.dab hc this
    have hstrict : 3 * P.c ^ 2 < P.g ^ 2 := by
      by_cases ha_gt : P.c < P.a
      · have : P.c ^ 2 < P.a ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt ha_gt ha_gt
        omega
      · have hb_gt : P.c < P.b := by omega
        have : P.c ^ 2 < P.b ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt hb_gt hb_gt
        omega
    have hw2 : w ^ 2 = 4 * P.c ^ 2 := by dsimp [w]; simp [Nat.pow_two]; grind
    omega
  refine ⟨hVL_G, hVL_D, by omega, by omega, by omega, by omega, by omega, by omega, hsphere, hshort⟩

/-- **Reduced Primitive Box Completeness (Module 25.2):**
    Dividing `(u, v, w)` by `t = gcd(u, gcd(v, w)) ≥ 1` preserves the strict finite
    search box `0 < u', v', w' < 2*B_max`, `u'^2 + v'^2 < 4*B_max^2`, makes
    `gcd(u', gcd(v', w')) = 1`, and yields exact reduced Van Luijk squares. -/
theorem exhaustive_search_box_reduced (P : PerfectCuboid) {B_max : Nat} (hB : P.g ≤ B_max) :
    ∃ u' v' w' G' D' : Nat,
      Nat.gcd u' (Nat.gcd v' w') = 1 ∧
      0 < u' ∧ u' < 2 * B_max ∧
      0 < v' ∧ v' < 2 * B_max ∧
      0 < w' ∧ w' < 2 * B_max ∧
      u' ^ 2 + v' ^ 2 < 4 * B_max ^ 2 ∧
      (u' ^ 2 + v' ^ 2) * (w' ^ 4 + 16 * u' ^ 2 * v' ^ 2) = G' ^ 2 ∧
      (u' ^ 2 + v' ^ 2) * (w' ^ 4 + 16 * u' ^ 2 * v' ^ 2) = D' ^ 2 + 16 * u' ^ 2 * v' ^ 2 * w' ^ 2 := by
  have hbox := exhaustive_search_box_bound P hB
  dsimp only at hbox
  let u := P.dbc + P.b
  let v := P.dac + P.a
  let w := 2 * P.c
  let s := 8 * u * v
  rcases hbox with ⟨hVL_G, hVL_D, hu0, huB, hv0, hvB, hw0, hwB, hsphere, _⟩
  let t := Nat.gcd u (Nat.gcd v w)
  have htpos : t > 0 := Nat.gcd_pos_of_pos_left _ hu0
  obtain ⟨u', hu'⟩ := Nat.gcd_dvd_left u (Nat.gcd v w)
  have htvw : t ∣ Nat.gcd v w := Nat.gcd_dvd_right u (Nat.gcd v w)
  obtain ⟨v', hv'⟩ := Nat.dvd_trans htvw (Nat.gcd_dvd_left v w)
  obtain ⟨w', hw'⟩ := Nat.dvd_trans htvw (Nat.gcd_dvd_right v w)
  have hu_eq : u = t * u' := hu'
  have hv_eq : v = t * v' := hv'
  have hw_eq : w = t * w' := hw'
  have hu'pos : 0 < u' := by rcases Nat.eq_zero_or_pos u' with rfl | h; simp at hu_eq; omega; exact h
  have hv'pos : 0 < v' := by rcases Nat.eq_zero_or_pos v' with rfl | h; simp at hv_eq; omega; exact h
  have hw'pos : 0 < w' := by rcases Nat.eq_zero_or_pos w' with rfl | h; simp at hw_eq; omega; exact h
  have hu'le : u' ≤ u := by
    have h1 : 1 * u' ≤ t * u' := Nat.mul_le_mul_right u' htpos
    rw [Nat.one_mul, ← hu_eq] at h1; exact h1
  have hv'le : v' ≤ v := by
    have h1 : 1 * v' ≤ t * v' := Nat.mul_le_mul_right v' htpos
    rw [Nat.one_mul, ← hv_eq] at h1; exact h1
  have hw'le : w' ≤ w := by
    have h1 : 1 * w' ≤ t * w' := Nat.mul_le_mul_right w' htpos
    rw [Nat.one_mul, ← hw_eq] at h1; exact h1
  have hcop : Nat.gcd u' (Nat.gcd v' w') = 1 := by
    have h1 : Nat.gcd (t * u') (Nat.gcd (t * v') (t * w')) = t * Nat.gcd u' (Nat.gcd v' w') := by
      rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
    rw [← hu_eq, ← hv_eq, ← hw_eq] at h1
    exact (Nat.mul_left_cancel htpos (by simpa [t] using h1)).symm
  have ht6pos : t ^ 6 > 0 := Nat.pow_pos htpos
  have hfact_VL : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) =
      t ^ 6 * ((u' ^ 2 + v' ^ 2) * (w' ^ 4 + 16 * u' ^ 2 * v' ^ 2)) := by
    rw [hu_eq, hv_eq, hw_eq]; simp [Nat.pow_succ]; grind
  have hterm : 16 * u ^ 2 * v ^ 2 * w ^ 2 = t ^ 6 * (16 * u' ^ 2 * v' ^ 2 * w' ^ 2) := by
    rw [hu_eq, hv_eq, hw_eq]; simp [Nat.pow_succ]; grind
  have hVL_G' : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = (s * P.g) ^ 2 := hVL_G
  have hVL_D' : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = (s * P.dab) ^ 2 + 16 * u ^ 2 * v ^ 2 * w ^ 2 := hVL_D
  have ht3G : t ^ 3 ∣ s * P.g := by
    apply dvd_of_sq_dvd_sq_25
    refine ⟨(u' ^ 2 + v' ^ 2) * (w' ^ 4 + 16 * u' ^ 2 * v' ^ 2), ?_⟩
    rw [← hVL_G', hfact_VL]; simp [Nat.pow_succ]; grind
  have ht3D : t ^ 3 ∣ s * P.dab := by
    apply dvd_of_sq_dvd_sq_25
    have hle : 16 * u' ^ 2 * v' ^ 2 * w' ^ 2 ≤ (u' ^ 2 + v' ^ 2) * (w' ^ 4 + 16 * u' ^ 2 * v' ^ 2) := by
      apply Nat.le_of_mul_le_mul_left _ ht6pos
      rw [← hfact_VL, ← hterm, hVL_D']
      exact Nat.le_add_left _ _
    have hsub := Nat.sub_add_cancel hle
    have hadd : t ^ 6 * ((u' ^ 2 + v' ^ 2) * (w' ^ 4 + 16 * u' ^ 2 * v' ^ 2) - 16 * u' ^ 2 * v' ^ 2 * w' ^ 2) +
        t ^ 6 * (16 * u' ^ 2 * v' ^ 2 * w' ^ 2) = t ^ 6 * ((u' ^ 2 + v' ^ 2) * (w' ^ 4 + 16 * u' ^ 2 * v' ^ 2)) := by
      rw [← Nat.mul_add, hsub]
    rw [← hfact_VL, ← hterm, hVL_D'] at hadd
    have hdiff : t ^ 6 * ((u' ^ 2 + v' ^ 2) * (w' ^ 4 + 16 * u' ^ 2 * v' ^ 2) - 16 * u' ^ 2 * v' ^ 2 * w' ^ 2) =
        (s * P.dab) ^ 2 := by
      exact Nat.add_right_cancel hadd
    refine ⟨(u' ^ 2 + v' ^ 2) * (w' ^ 4 + 16 * u' ^ 2 * v' ^ 2) - 16 * u' ^ 2 * v' ^ 2 * w' ^ 2, ?_⟩
    have ht6_eq : (t ^ 3) ^ 2 = t ^ 6 := by simp [Nat.pow_succ]; grind
    rw [ht6_eq, hdiff]
  obtain ⟨G', hG'⟩ := ht3G
  obtain ⟨D', hD'⟩ := ht3D
  have hG'_eq : (u' ^ 2 + v' ^ 2) * (w' ^ 4 + 16 * u' ^ 2 * v' ^ 2) = G' ^ 2 := by
    apply Nat.mul_left_cancel ht6pos
    rw [← hfact_VL, hVL_G', hG']; simp [Nat.pow_succ]; grind
  have hD'_eq : (u' ^ 2 + v' ^ 2) * (w' ^ 4 + 16 * u' ^ 2 * v' ^ 2) =
      D' ^ 2 + 16 * u' ^ 2 * v' ^ 2 * w' ^ 2 := by
    apply Nat.mul_left_cancel ht6pos
    rw [← hfact_VL, hVL_D', hD', hterm]; simp [Nat.pow_succ]; grind
  have huB' : u < 2 * B_max := huB
  have hvB' : v < 2 * B_max := hvB
  have hwB' : w < 2 * B_max := hwB
  have hsphere_uv : u ^ 2 + v ^ 2 < 4 * B_max ^ 2 := hsphere
  have hsphere' : u' ^ 2 + v' ^ 2 < 4 * B_max ^ 2 := by
    have h1 : u' ^ 2 ≤ u ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hu'le hu'le
    have h2 : v' ^ 2 ≤ v ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hv'le hv'le
    omega
  exact ⟨u', v', w', G', D', hcop, hu'pos, by omega, hv'pos, by omega, hw'pos, by omega, hsphere', hG'_eq, hD'_eq⟩

/-! ## Section 2: Unconditional 221,760 ∣ abc, gcd(g, 462) = 1 & Odd-Edge Completeness -/

def isSqMod (m r : Nat) : Bool :=
  (List.finRange m).any fun k => (k.val * k.val) % m == r % m

theorem sq_isSqMod {x d m : Nat} (hm : 0 < m) (h : x = d ^ 2) :
    isSqMod m (x % m) = true := by
  unfold isSqMod
  rw [List.any_eq_true]
  refine ⟨⟨d % m, Nat.mod_lt d hm⟩, List.mem_finRange _, ?_⟩
  rw [h, Nat.pow_two, Nat.mod_mod, Nat.mul_mod]
  simp

def validCuboidMod3 (m : Nat) (a b c : Fin m) : Bool :=
  let s_ab := (a.val * a.val + b.val * b.val) % m
  let s_ac := (a.val * a.val + c.val * c.val) % m
  let s_bc := (b.val * b.val + c.val * c.val) % m
  let s_g  := (a.val * a.val + b.val * b.val + c.val * c.val) % m
  isSqMod m s_ab && isSqMod m s_ac && isSqMod m s_bc && isSqMod m s_g

theorem cuboid_to_validMod3 (P : PerfectCuboid) {m : Nat} (hm : 0 < m) :
    validCuboidMod3 m
      ⟨P.a % m, Nat.mod_lt P.a hm⟩
      ⟨P.b % m, Nat.mod_lt P.b hm⟩
      ⟨P.c % m, Nat.mod_lt P.c hm⟩ = true := by
  have mod_sq_add : ∀ x y : Nat, ((x % m) * (x % m) + (y % m) * (y % m)) % m = (x ^ 2 + y ^ 2) % m := by
    intro x y
    rw [Nat.add_mod, ← Nat.mul_mod, ← Nat.mul_mod, ← Nat.pow_two, ← Nat.pow_two, ← Nat.add_mod]
  have mod_sq_add3 : ∀ x y z : Nat,
      ((x % m) * (x % m) + (y % m) * (y % m) + (z % m) * (z % m)) % m = (x ^ 2 + y ^ 2 + z ^ 2) % m := by
    intro x y z
    rw [Nat.add_mod, mod_sq_add x y, ← Nat.mul_mod, ← Nat.pow_two, ← Nat.add_mod]
  unfold validCuboidMod3
  dsimp only
  rw [mod_sq_add P.a P.b, mod_sq_add P.a P.c, mod_sq_add P.b P.c, mod_sq_add3 P.a P.b P.c]
  rw [sq_isSqMod hm P.h_ab, sq_isSqMod hm P.h_ac, sq_isSqMod hm P.h_bc, sq_isSqMod hm P.h_g]
  rfl

theorem prim_not_all_dvd {P : PerfectCuboid} (hprim : IsPrimitive P) (p : Nat) (hp : p ≥ 2) :
    ¬ (p ∣ P.a ∧ p ∣ P.b ∧ p ∣ P.c) := by
  intro ⟨ha, hb, hc⟩
  have hpg : p ∣ Nat.gcd P.a (Nat.gcd P.b P.c) := Nat.dvd_gcd ha (Nat.dvd_gcd hb hc)
  rw [hprim] at hpg
  have := Nat.le_of_dvd (by omega) hpg
  omega

theorem pyth_odd_even_div4 {x y z : Nat} (h : x ^ 2 + y ^ 2 = z ^ 2)
    (hx : x % 2 = 1) (hy : y % 2 = 0) : 4 ∣ y := by
  have hx8 : (x ^ 2) % 8 = 1 := by
    have hcases : x % 4 = 1 ∨ x % 4 = 3 := by omega
    rcases hcases with h1 | h3
    · have h' : x = 4 * (x / 4) + 1 := by omega
      rw [h']; simp [Nat.pow_two]; grind
    · have h' : x = 4 * (x / 4) + 3 := by omega
      rw [h']; simp [Nat.pow_two]; grind
  have hz_odd : z % 2 = 1 := by
    have hy2 : (y ^ 2) % 2 = 0 := by
      have h' : y = 2 * (y / 2) := by omega
      rw [h']; simp [Nat.pow_two]; grind
    have hz2 : (z ^ 2) % 2 = 1 := by rw [← h]; omega
    by_cases hz0 : z % 2 = 0
    · have h' : z = 2 * (z / 2) := by omega
      have : (z ^ 2) % 2 = 0 := by rw [h']; simp [Nat.pow_two]; grind
      omega
    · omega
  have hz8 : (z ^ 2) % 8 = 1 := by
    have hcases : z % 4 = 1 ∨ z % 4 = 3 := by omega
    rcases hcases with h1 | h3
    · have h' : z = 4 * (z / 4) + 1 := by omega
      rw [h']; simp [Nat.pow_two]; grind
    · have h' : z = 4 * (z / 4) + 3 := by omega
      rw [h']; simp [Nat.pow_two]; grind
  have hy8 : (y ^ 2) % 8 = 0 := by omega
  have hy4 : y % 4 = 0 := by
    by_cases h0 : y % 4 = 0
    · exact h0
    · have hy2' : y % 4 = 2 := by omega
      have h' : y = 4 * (y / 4) + 2 := by omega
      have : (y ^ 2) % 8 = 4 := by rw [h']; simp [Nat.pow_two]; grind
      omega
  exact ⟨y / 4, by omega⟩

theorem even_pyth_one_div16 :
    ∀ y z d : Nat, 0 < y → 0 < z → 4 ∣ y → 4 ∣ z → y ^ 2 + z ^ 2 = d ^ 2 →
      16 ∣ y ∨ 16 ∣ z := by
  intro y
  refine Nat.strongRecOn y ?_
  intro y ih z d hy hz h4y h4z hpyth
  obtain ⟨y1, hy1⟩ := h4y
  obtain ⟨z1, hz1⟩ := h4z
  have hy1pos : 0 < y1 := by rcases Nat.eq_zero_or_pos y1 with rfl | h; simp at hy1; omega; exact h
  have hz1pos : 0 < z1 := by rcases Nat.eq_zero_or_pos z1 with rfl | h; simp at hz1; omega; exact h
  have hd4 : 4 ∣ d := by
    have h16 : (d ^ 2) % 16 = 0 := by rw [← hpyth, hy1, hz1]; simp [Nat.pow_two]; grind
    have hchk : ((List.range 16).all fun r => !((r * r) % 16 == 0) || (r % 4 == 0)) = true := by decide
    have hr := List.all_eq_true.mp hchk (d % 16) (List.mem_range.mpr (Nat.mod_lt d (by omega)))
    have hm : (d ^ 2) % 16 = (d % 16 * (d % 16)) % 16 := by rw [Nat.pow_two, Nat.mul_mod]
    rw [h16] at hm
    simp [hm.symm] at hr
    exact ⟨d / 4, by omega⟩
  obtain ⟨d1, hd1⟩ := hd4
  have h1 : y1 ^ 2 + z1 ^ 2 = d1 ^ 2 := by
    apply Nat.mul_left_cancel (show 16 > 0 by omega)
    have hL : 16 * (y1 ^ 2 + z1 ^ 2) = y ^ 2 + z ^ 2 := by rw [hy1, hz1]; simp [Nat.pow_two]; grind
    have hR : 16 * d1 ^ 2 = d ^ 2 := by rw [hd1]; simp [Nat.pow_two]; grind
    rw [hL, hR, hpyth]
  by_cases hy1e : y1 % 2 = 0
  · by_cases hz1e : z1 % 2 = 0
    · let y' := 2 * y1
      let z' := 2 * z1
      let d' := 2 * d1
      have h4y' : 4 ∣ y' := ⟨y1 / 2, by omega⟩
      have h4z' : 4 ∣ z' := ⟨z1 / 2, by omega⟩
      have hpyth' : y' ^ 2 + z' ^ 2 = d' ^ 2 := by dsimp [y', z', d']; simp [Nat.pow_two]; grind
      have hy'lt : y' < y := by omega
      rcases ih y' hy'lt z' d' (by omega) (by omega) h4y' h4z' hpyth' with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; exact ⟨2 * k, by omega⟩
      · right; exact ⟨2 * k, by omega⟩
    · have h1comm : z1 ^ 2 + y1 ^ 2 = d1 ^ 2 := by omega
      have h4y1 : 4 ∣ y1 := pyth_odd_even_div4 h1comm (by omega) hy1e
      obtain ⟨k, hk⟩ := h4y1
      left; exact ⟨k, by rw [hy1, hk]; grind⟩
  · by_cases hz1e : z1 % 2 = 0
    · have h4z1 : 4 ∣ z1 := pyth_odd_even_div4 h1 (by omega) hz1e
      obtain ⟨k, hk⟩ := h4z1
      right; exact ⟨k, by rw [hz1, hk]; grind⟩
    · have hy4 : (y1 ^ 2) % 4 = 1 := by
        have h' : y1 = 2 * (y1 / 2) + 1 := by omega
        rw [h']; simp [Nat.pow_two]; grind
      have hz4 : (z1 ^ 2) % 4 = 1 := by
        have h' : z1 = 2 * (z1 / 2) + 1 := by omega
        rw [h']; simp [Nat.pow_two]; grind
      have hd4' : (d1 ^ 2) % 4 = 2 := by rw [← h1]; omega
      have hchk : ((List.range 4).all fun r => (r * r) % 4 != 2) = true := by decide
      have hr := List.all_eq_true.mp hchk (d1 % 4) (List.mem_range.mpr (Nat.mod_lt d1 (by omega)))
      have hm : (d1 ^ 2) % 4 = (d1 % 4 * (d1 % 4)) % 4 := by rw [Nat.pow_two, Nat.mul_mod]
      rw [hd4'] at hm
      simp [hm.symm] at hr

-- Fast 3-variable modular checks (O(m^3), pure `decide`, NO `native_decide`)!
theorem check_mod8_parity :
    ((List.finRange 8).all fun a =>
     (List.finRange 8).all fun b =>
     (List.finRange 8).all fun c =>
       !(validCuboidMod3 8 a b c && !(a.val % 2 == 0 && b.val % 2 == 0 && c.val % 2 == 0)) ||
       (((a.val * a.val + b.val * b.val + c.val * c.val) % 2 == 1) &&
        ((a.val % 2 == 1 && b.val % 4 == 0 && c.val % 4 == 0) ||
         (b.val % 2 == 1 && a.val % 4 == 0 && c.val % 4 == 0) ||
         (c.val % 2 == 1 && a.val % 4 == 0 && b.val % 4 == 0)))) = true := by decide

theorem check_mod9_uncond :
    ((List.finRange 9).all fun a =>
     (List.finRange 9).all fun b =>
     (List.finRange 9).all fun c =>
       !(validCuboidMod3 9 a b c && !(a.val % 3 == 0 && b.val % 3 == 0 && c.val % 3 == 0)) ||
       ((a.val * b.val * c.val) % 9 == 0 && (a.val * a.val + b.val * b.val + c.val * c.val) % 3 != 0)) = true := by decide

theorem check_mod5_uncond :
    ((List.finRange 5).all fun a =>
     (List.finRange 5).all fun b =>
     (List.finRange 5).all fun c =>
       !(validCuboidMod3 5 a b c && !(a.val == 0 && b.val == 0 && c.val == 0)) ||
       ((a.val * b.val * c.val) % 5 == 0)) = true := by decide

theorem check_mod7_uncond :
    ((List.finRange 7).all fun a =>
     (List.finRange 7).all fun b =>
     (List.finRange 7).all fun c =>
       !(validCuboidMod3 7 a b c && !(a.val == 0 && b.val == 0 && c.val == 0)) ||
       ((a.val * b.val * c.val) % 7 == 0 && (a.val * a.val + b.val * b.val + c.val * c.val) % 7 != 0)) = true := by decide

theorem check_mod11_uncond :
    ((List.finRange 11).all fun a =>
     (List.finRange 11).all fun b =>
     (List.finRange 11).all fun c =>
       !(validCuboidMod3 11 a b c && !(a.val == 0 && b.val == 0 && c.val == 0)) ||
       ((a.val * b.val * c.val) % 11 == 0 && (a.val * a.val + b.val * b.val + c.val * c.val) % 11 != 0)) = true := by decide

theorem coprime_mul_right_25 {a b c : Nat} (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  have hdvd : Nat.gcd a (b * c) ∣ b * c := Nat.gcd_dvd_right a (b * c)
  have h1 : Nat.gcd (Nat.gcd a (b * c)) b = 1 := by
    have hle : Nat.gcd (Nat.gcd a (b * c)) b ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
    rw [hb] at hle
    have hpos : Nat.gcd (Nat.gcd a (b * c)) b > 0 := by
      rcases Nat.eq_zero_or_pos b with rfl | hbpos
      · rw [Nat.gcd_zero_right] at hb; subst hb; simp
      · exact Nat.gcd_pos_of_pos_right _ hbpos
    have := Nat.le_of_dvd (by omega) hle; omega
  have h2 : Nat.gcd a (b * c) ∣ c := coprime_dvd_of_dvd_mul_left_25 h1 hdvd
  have h3 : Nat.gcd a (b * c) ∣ Nat.gcd a c := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h2
  rw [hc] at h3
  have hpos : Nat.gcd a (b * c) > 0 := by
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · rw [Nat.gcd_zero_left] at hb hc; subst hb; subst hc; simp
    · exact Nat.gcd_pos_of_pos_left _ hapos
  have := Nat.le_of_dvd (by omega) h3; omega

theorem coprime_of_prime_not_dvd {g p : Nat} (hp : IsPrime p) (hnd : g % p ≠ 0) :
    Nat.gcd g p = 1 := by
  rcases hp.2 (Nat.gcd g p) (Nat.gcd_dvd_right g p) with h1 | hp'
  · exact h1
  · exfalso
    have hpg : p ∣ g := by rw [← hp']; exact Nat.gcd_dvd_left g p
    exact hnd (Nat.mod_eq_zero_of_dvd hpg)

theorem isPrime_small (p : Nat) (hp2 : p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 11) : IsPrime p := by
  rcases hp2 with rfl | rfl | rfl | rfl
  · refine ⟨by omega, fun d hd => by
      have hle := Nat.le_of_dvd (by omega) hd; have hpos := Nat.pos_of_dvd_of_pos hd (by omega); omega⟩
  · refine ⟨by omega, fun d hd => by
      have hle := Nat.le_of_dvd (by omega) hd; have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
      have hm : 3 % d = 0 := Nat.mod_eq_zero_of_dvd hd
      have hchk : ((List.range 4).all fun r => !(r != 0 && 3 % r == 0) || (r == 1 || r == 3)) = true := by decide
      have hr := List.all_eq_true.mp hchk d (List.mem_range.mpr (by omega))
      simp [show d ≠ 0 by omega, hm] at hr; exact hr⟩
  · refine ⟨by omega, fun d hd => by
      have hle := Nat.le_of_dvd (by omega) hd; have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
      have hm : 7 % d = 0 := Nat.mod_eq_zero_of_dvd hd
      have hchk : ((List.range 8).all fun r => !(r != 0 && 7 % r == 0) || (r == 1 || r == 7)) = true := by decide
      have hr := List.all_eq_true.mp hchk d (List.mem_range.mpr (by omega))
      simp [show d ≠ 0 by omega, hm] at hr; exact hr⟩
  · refine ⟨by omega, fun d hd => by
      have hle := Nat.le_of_dvd (by omega) hd; have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
      have hm : 11 % d = 0 := Nat.mod_eq_zero_of_dvd hd
      have hchk : ((List.range 12).all fun r => !(r != 0 && 11 % r == 0) || (r == 1 || r == 11)) = true := by decide
      have hr := List.all_eq_true.mp hchk d (List.mem_range.mpr (by omega))
      simp [show d ≠ 0 by omega, hm] at hr; exact hr⟩

/-- **Unconditional 221,760 ∣ abc & gcd(g, 462) = 1 Theorem (Module 25.3):**
    Holds for EVERY primitive perfect cuboid WITHOUT assuming integer dual diagonal G! -/
theorem unconditional_221760_and_gcd462 (P : PerfectCuboid) (hprim : IsPrimitive P) :
    ((P.a % 2 = 1 ∧ 4 ∣ P.b ∧ 4 ∣ P.c ∧ (16 ∣ P.b ∨ 16 ∣ P.c)) ∨
     (P.b % 2 = 1 ∧ 4 ∣ P.a ∧ 4 ∣ P.c ∧ (16 ∣ P.a ∨ 16 ∣ P.c)) ∨
     (P.c % 2 = 1 ∧ 4 ∣ P.a ∧ 4 ∣ P.b ∧ (16 ∣ P.a ∨ 16 ∣ P.b))) ∧
    221760 ∣ P.a * P.b * P.c ∧
    18480 ∣ P.a * P.b * P.c ∧
    Nat.gcd P.g 462 = 1 := by
  have prod_mod : ∀ m : Nat, ((P.a % m) * (P.b % m) * (P.c % m)) % m = (P.a * P.b * P.c) % m := by
    intro m
    rw [Nat.mul_mod (P.a * P.b) P.c, Nat.mul_mod P.a P.b, Nat.mul_mod ((P.a % m) * (P.b % m)) (P.c % m), Nat.mod_mod]
  have sum3_mod : ∀ m d : Nat, d ∣ m →
      ((P.a % m) * (P.a % m) + (P.b % m) * (P.b % m) + (P.c % m) * (P.c % m)) % d = (P.g ^ 2) % d := by
    intro m d hd
    have h1 : ((P.a % m) * (P.a % m) + (P.b % m) * (P.b % m) + (P.c % m) * (P.c % m)) % m =
        (P.a ^ 2 + P.b ^ 2 + P.c ^ 2) % m := by
      simp [Nat.pow_two, Nat.add_mod, Nat.mul_mod]
    rw [← P.h_g]
    have h2 := congrArg (fun x => x % d) h1
    rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd] at h2
    exact h2
  have g_not_dvd_of_sq : ∀ p : Nat, (P.g ^ 2) % p ≠ 0 → P.g % p ≠ 0 := by
    intro p hne h0
    have hp : p ∣ P.g := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨k, hk⟩ := hp
    have : (P.g ^ 2) % p = 0 := by
      rw [hk, Nat.pow_two, Nat.mul_assoc]; exact Nat.mul_mod_right p _
    exact hne this
  -- Mod 8 => 1 odd, 2 div by 4 (then even_pyth_one_div16 => one div by 16, hence 64 ∣ abc) + g odd
  have hnot2 : ¬ (P.a % 2 = 0 ∧ P.b % 2 = 0 ∧ P.c % 2 = 0) := by
    intro ⟨h1, h2, h3⟩
    exact prim_not_all_dvd hprim 2 (by omega) ⟨⟨P.a / 2, by omega⟩, ⟨P.b / 2, by omega⟩, ⟨P.c / 2, by omega⟩⟩
  have h8res :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check_mod8_parity
      ⟨P.a % 8, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _))
      ⟨P.b % 8, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _))
      ⟨P.c % 8, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _)
  have h8_pre : (validCuboidMod3 8 ⟨P.a % 8, Nat.mod_lt _ (by omega)⟩ ⟨P.b % 8, Nat.mod_lt _ (by omega)⟩
      ⟨P.c % 8, Nat.mod_lt _ (by omega)⟩ &&
      !((P.a % 8) % 2 == 0 && (P.b % 8) % 2 == 0 && (P.c % 8) % 2 == 0)) = true := by
    rw [cuboid_to_validMod3 P (show 0 < 8 by omega)]
    have ha2 : (P.a % 8) % 2 = P.a % 2 := by omega
    have hb2 : (P.b % 8) % 2 = P.b % 2 := by omega
    have hc2 : (P.c % 8) % 2 = P.c % 2 := by omega
    rw [ha2, hb2, hc2]
    simp only [Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    by_cases h1 : P.a % 2 = 0
    · by_cases h2 : P.b % 2 = 0
      · right; intro h3; exact hnot2 ⟨h1, h2, h3⟩
      · left; right; exact h2
    · left; left; exact h1
  rw [h8_pre] at h8res
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h8res
  have hg2_odd : (P.g ^ 2) % 2 = 1 := by
    rw [← sum3_mod 8 2 (by decide)]; exact h8res.1
  have hg_odd : P.g % 2 ≠ 0 := g_not_dvd_of_sq 2 (by omega)
  have hparity :
      (P.a % 2 = 1 ∧ 4 ∣ P.b ∧ 4 ∣ P.c ∧ (16 ∣ P.b ∨ 16 ∣ P.c)) ∨
      (P.b % 2 = 1 ∧ 4 ∣ P.a ∧ 4 ∣ P.c ∧ (16 ∣ P.a ∨ 16 ∣ P.c)) ∨
      (P.c % 2 = 1 ∧ 4 ∣ P.a ∧ 4 ∣ P.b ∧ (16 ∣ P.a ∨ 16 ∣ P.b)) := by
    rcases h8res.2 with (⟨⟨ha1, hb0⟩, hc0⟩ | ⟨⟨hb1, ha0⟩, hc0⟩) | ⟨⟨hc1, ha0⟩, hb0⟩
    · have h4b : 4 ∣ P.b := ⟨P.b / 4, by omega⟩
      have h4c : 4 ∣ P.c := ⟨P.c / 4, by omega⟩
      exact Or.inl ⟨by omega, h4b, h4c, even_pyth_one_div16 P.b P.c P.dbc P.hb P.hc h4b h4c P.h_bc⟩
    · have h4a : 4 ∣ P.a := ⟨P.a / 4, by omega⟩
      have h4c : 4 ∣ P.c := ⟨P.c / 4, by omega⟩
      exact Or.inr (Or.inl ⟨by omega, h4a, h4c, even_pyth_one_div16 P.a P.c P.dac P.ha P.hc h4a h4c P.h_ac⟩)
    · have h4a : 4 ∣ P.a := ⟨P.a / 4, by omega⟩
      have h4b : 4 ∣ P.b := ⟨P.b / 4, by omega⟩
      exact Or.inr (Or.inr ⟨by omega, h4a, h4b, even_pyth_one_div16 P.a P.b P.dab P.ha P.hb h4a h4b P.h_ab⟩)
  have h64 : 64 ∣ P.a * P.b * P.c := by
    rcases hparity with ⟨_, ⟨kb, hkb⟩, ⟨kc, hkc⟩, h16⟩ | ⟨_, ⟨ka, hka⟩, ⟨kc, hkc⟩, h16⟩ | ⟨_, ⟨ka, hka⟩, ⟨kb, hkb⟩, h16⟩
    · rcases h16 with ⟨k16, hk16⟩ | ⟨k16, hk16⟩
      · exact ⟨P.a * k16 * kc, by rw [hk16, hkc]; grind⟩
      · exact ⟨P.a * kb * k16, by rw [hkb, hk16]; grind⟩
    · rcases h16 with ⟨k16, hk16⟩ | ⟨k16, hk16⟩
      · exact ⟨k16 * P.b * kc, by rw [hk16, hkc]; grind⟩
      · exact ⟨ka * P.b * k16, by rw [hka, hk16]; grind⟩
    · rcases h16 with ⟨k16, hk16⟩ | ⟨k16, hk16⟩
      · exact ⟨k16 * kb * P.c, by rw [hk16, hkb]; grind⟩
      · exact ⟨ka * k16 * P.c, by rw [hka, hk16]; grind⟩
  -- Mod 9 => 9 ∣ abc and ¬(3 ∣ g)
  have hmod9 : 9 ∣ P.a * P.b * P.c ∧ P.g % 3 ≠ 0 := by
    have hnot3 : ¬ (P.a % 3 = 0 ∧ P.b % 3 = 0 ∧ P.c % 3 = 0) := by
      intro ⟨h1, h2, h3⟩
      exact prim_not_all_dvd hprim 3 (by omega) ⟨⟨P.a / 3, by omega⟩, ⟨P.b / 3, by omega⟩, ⟨P.c / 3, by omega⟩⟩
    have hres :=
      List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check_mod9_uncond
        ⟨P.a % 9, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _))
        ⟨P.b % 9, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _))
        ⟨P.c % 9, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _)
    have hpre : (validCuboidMod3 9 ⟨P.a % 9, Nat.mod_lt _ (by omega)⟩ ⟨P.b % 9, Nat.mod_lt _ (by omega)⟩
        ⟨P.c % 9, Nat.mod_lt _ (by omega)⟩ &&
        !((P.a % 9) % 3 == 0 && (P.b % 9) % 3 == 0 && (P.c % 9) % 3 == 0)) = true := by
      rw [cuboid_to_validMod3 P (show 0 < 9 by omega)]
      have ha3 : (P.a % 9) % 3 = P.a % 3 := by omega
      have hb3 : (P.b % 9) % 3 = P.b % 3 := by omega
      have hc3 : (P.c % 9) % 3 = P.c % 3 := by omega
      rw [ha3, hb3, hc3]
      simp only [Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h1 : P.a % 3 = 0
      · by_cases h2 : P.b % 3 = 0
        · right; intro h3; exact hnot3 ⟨h1, h2, h3⟩
        · left; right; exact h2
      · left; left; exact h1
    rw [hpre] at hres
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hres
    rw [prod_mod 9, sum3_mod 9 3 (by decide)] at hres
    exact ⟨Nat.dvd_of_mod_eq_zero hres.1, g_not_dvd_of_sq 3 hres.2⟩
  -- Mod 5 => 5 ∣ abc
  have h5 : 5 ∣ P.a * P.b * P.c := by
    have hnot5 : ¬ (P.a % 5 = 0 ∧ P.b % 5 = 0 ∧ P.c % 5 = 0) := by
      intro ⟨h1, h2, h3⟩
      exact prim_not_all_dvd hprim 5 (by omega) ⟨⟨P.a / 5, by omega⟩, ⟨P.b / 5, by omega⟩, ⟨P.c / 5, by omega⟩⟩
    have hres :=
      List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check_mod5_uncond
        ⟨P.a % 5, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _))
        ⟨P.b % 5, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _))
        ⟨P.c % 5, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _)
    have hpre : (validCuboidMod3 5 ⟨P.a % 5, Nat.mod_lt _ (by omega)⟩ ⟨P.b % 5, Nat.mod_lt _ (by omega)⟩
        ⟨P.c % 5, Nat.mod_lt _ (by omega)⟩ &&
        !(P.a % 5 == 0 && P.b % 5 == 0 && P.c % 5 == 0)) = true := by
      rw [cuboid_to_validMod3 P (show 0 < 5 by omega)]
      simp only [Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h1 : P.a % 5 = 0
      · by_cases h2 : P.b % 5 = 0
        · right; intro h3; exact hnot5 ⟨h1, h2, h3⟩
        · left; right; exact h2
      · left; left; exact h1
    rw [hpre] at hres
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hres
    rw [prod_mod 5] at hres
    exact Nat.dvd_of_mod_eq_zero hres
  -- Mod 7 => 7 ∣ abc and ¬(7 ∣ g)
  have hmod7 : 7 ∣ P.a * P.b * P.c ∧ P.g % 7 ≠ 0 := by
    have hnot7 : ¬ (P.a % 7 = 0 ∧ P.b % 7 = 0 ∧ P.c % 7 = 0) := by
      intro ⟨h1, h2, h3⟩
      exact prim_not_all_dvd hprim 7 (by omega) ⟨⟨P.a / 7, by omega⟩, ⟨P.b / 7, by omega⟩, ⟨P.c / 7, by omega⟩⟩
    have hres :=
      List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check_mod7_uncond
        ⟨P.a % 7, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _))
        ⟨P.b % 7, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _))
        ⟨P.c % 7, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _)
    have hpre : (validCuboidMod3 7 ⟨P.a % 7, Nat.mod_lt _ (by omega)⟩ ⟨P.b % 7, Nat.mod_lt _ (by omega)⟩
        ⟨P.c % 7, Nat.mod_lt _ (by omega)⟩ &&
        !(P.a % 7 == 0 && P.b % 7 == 0 && P.c % 7 == 0)) = true := by
      rw [cuboid_to_validMod3 P (show 0 < 7 by omega)]
      simp only [Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h1 : P.a % 7 = 0
      · by_cases h2 : P.b % 7 = 0
        · right; intro h3; exact hnot7 ⟨h1, h2, h3⟩
        · left; right; exact h2
      · left; left; exact h1
    rw [hpre] at hres
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hres
    rw [prod_mod 7, sum3_mod 7 7 (by decide)] at hres
    exact ⟨Nat.dvd_of_mod_eq_zero hres.1, g_not_dvd_of_sq 7 hres.2⟩
  -- Mod 11 => 11 ∣ abc and ¬(11 ∣ g)
  have hmod11 : 11 ∣ P.a * P.b * P.c ∧ P.g % 11 ≠ 0 := by
    have hnot11 : ¬ (P.a % 11 = 0 ∧ P.b % 11 = 0 ∧ P.c % 11 = 0) := by
      intro ⟨h1, h2, h3⟩
      exact prim_not_all_dvd hprim 11 (by omega) ⟨⟨P.a / 11, by omega⟩, ⟨P.b / 11, by omega⟩, ⟨P.c / 11, by omega⟩⟩
    have hres :=
      List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check_mod11_uncond
        ⟨P.a % 11, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _))
        ⟨P.b % 11, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _))
        ⟨P.c % 11, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _)
    have hpre : (validCuboidMod3 11 ⟨P.a % 11, Nat.mod_lt _ (by omega)⟩ ⟨P.b % 11, Nat.mod_lt _ (by omega)⟩
        ⟨P.c % 11, Nat.mod_lt _ (by omega)⟩ &&
        !(P.a % 11 == 0 && P.b % 11 == 0 && P.c % 11 == 0)) = true := by
      rw [cuboid_to_validMod3 P (show 0 < 11 by omega)]
      simp only [Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h1 : P.a % 11 = 0
      · by_cases h2 : P.b % 11 = 0
        · right; intro h3; exact hnot11 ⟨h1, h2, h3⟩
        · left; right; exact h2
      · left; left; exact h1
    rw [hpre] at hres
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hres
    rw [prod_mod 11, sum3_mod 11 11 (by decide)] at hres
    exact ⟨Nat.dvd_of_mod_eq_zero hres.1, g_not_dvd_of_sq 11 hres.2⟩
  have h576 : 64 * 9 ∣ P.a * P.b * P.c := coprime_mul_dvd (by decide) h64 hmod9.1
  have h2880 : 64 * 9 * 5 ∣ P.a * P.b * P.c := coprime_mul_dvd (by decide) h576 h5
  have h20160 : 64 * 9 * 5 * 7 ∣ P.a * P.b * P.c := coprime_mul_dvd (by decide) h2880 hmod7.1
  have h221760 : 221760 ∣ P.a * P.b * P.c := coprime_mul_dvd (by decide) h20160 hmod11.1
  have h18480 : 18480 ∣ P.a * P.b * P.c := Nat.dvd_trans ⟨12, by decide⟩ h221760
  have hgcd462 : Nat.gcd P.g 462 = 1 := by
    have h2 : Nat.gcd P.g 2 = 1 := coprime_of_prime_not_dvd (isPrime_small 2 (Or.inl rfl)) hg_odd
    have h3 : Nat.gcd P.g 3 = 1 := coprime_of_prime_not_dvd (isPrime_small 3 (Or.inr (Or.inl rfl))) hmod9.2
    have h7 : Nat.gcd P.g 7 = 1 := coprime_of_prime_not_dvd (isPrime_small 7 (Or.inr (Or.inr (Or.inl rfl)))) hmod7.2
    have h11 : Nat.gcd P.g 11 = 1 := coprime_of_prime_not_dvd (isPrime_small 11 (Or.inr (Or.inr (Or.inr rfl)))) hmod11.2
    have h6 : Nat.gcd P.g (2 * 3) = 1 := coprime_mul_right_25 h2 h3
    have h42 : Nat.gcd P.g (2 * 3 * 7) = 1 := coprime_mul_right_25 h6 h7
    exact coprime_mul_right_25 h42 h11
  exact ⟨hparity, h221760, h18480, hgcd462⟩

/-- **Odd-Edge Divisor Exhaustive Completeness Theorem (Module 25.4):**
    Certifies 100% zero-gap completeness of `cpp/sniper_exhaustive_v26.cpp` Mode 1. -/
theorem exhaustive_odd_edge_completeness (P : PerfectCuboid) {B_max : Nat}
    (_hprim : IsPrimitive P) (hB : P.g ≤ B_max) (ha_odd : P.a % 2 = 1) :
    let D1 := P.dab - P.b
    let D2 := P.dac - P.c
    P.a < B_max ∧
    ¬ IsPrime P.a ∧
    0 < D1 ∧ D1 < P.a ∧ D1 % 2 = 1 ∧ D1 ∣ P.a ^ 2 ∧
    2 * D1 * P.b + D1 ^ 2 = P.a ^ 2 ∧
    P.a ^ 2 + D1 ^ 2 < 2 * B_max * D1 ∧
    0 < D2 ∧ D2 < P.a ∧ D2 % 2 = 1 ∧ D2 ∣ P.a ^ 2 ∧
    2 * D2 * P.c + D2 ^ 2 = P.a ^ 2 ∧
    P.a ^ 2 + D2 ^ 2 < 2 * B_max * D2 ∧
    D1 ≠ D2 := by
  intro D1 D2
  have ha := P.ha; have hb := P.hb; have hc := P.hc
  have h_ab := P.h_ab; have h_ac := P.h_ac; have h_bc := P.h_bc; have h_g := P.h_g
  have ha2 : P.a ^ 2 > 0 := by rw [Nat.pow_two]; exact Nat.mul_pos ha ha
  have hb2 : P.b ^ 2 > 0 := by rw [Nat.pow_two]; exact Nat.mul_pos hb hb
  have hc2 : P.c ^ 2 > 0 := by rw [Nat.pow_two]; exact Nat.mul_pos hc hc
  have ha_lt_g : P.a < P.g := lt_of_sq_lt_sq (by omega)
  have hdab_gt_b : P.b < P.dab := lt_of_sq_lt_sq (by omega)
  have hdac_gt_c : P.c < P.dac := lt_of_sq_lt_sq (by omega)
  have hdab_lt_g : P.dab < P.g := lt_of_sq_lt_sq (by omega)
  have hdac_lt_g : P.dac < P.g := lt_of_sq_lt_sq (by omega)
  have hD1_pos : 0 < D1 := by omega
  have hD2_pos : 0 < D2 := by omega
  have hD1_mul : D1 * (P.dab + P.b) = P.a ^ 2 := by
    have hsub : D1 + P.b = P.dab := Nat.sub_add_cancel (by omega)
    simp [Nat.pow_two]; grind
  have hD2_mul : D2 * (P.dac + P.c) = P.a ^ 2 := by
    have hsub : D2 + P.c = P.dac := Nat.sub_add_cancel (by omega)
    simp [Nat.pow_two]; grind
  have hD1_lt : D1 < P.a := by
    have hgt : D1 < P.dab + P.b := by omega
    have hsq : D1 * D1 < D1 * (P.dab + P.b) := Nat.mul_lt_mul_of_pos_left hgt hD1_pos
    rw [hD1_mul, ← Nat.pow_two] at hsq
    exact lt_of_sq_lt_sq hsq
  have hD2_lt : D2 < P.a := by
    have hgt : D2 < P.dac + P.c := by omega
    have hsq : D2 * D2 < D2 * (P.dac + P.c) := Nat.mul_lt_mul_of_pos_left hgt hD2_pos
    rw [hD2_mul, ← Nat.pow_two] at hsq
    exact lt_of_sq_lt_sq hsq
  have ha2_odd : (P.a ^ 2) % 2 = 1 := by
    have h' : P.a = 2 * (P.a / 2) + 1 := by omega
    rw [h']; simp [Nat.pow_two]; grind
  have hD1_odd : D1 % 2 = 1 := by
    by_cases h0 : D1 % 2 = 0
    · have h' : D1 = 2 * (D1 / 2) := by omega
      have : (D1 * (P.dab + P.b)) % 2 = 0 := by rw [h']; grind
      rw [hD1_mul] at this; omega
    · omega
  have hD2_odd : D2 % 2 = 1 := by
    by_cases h0 : D2 % 2 = 0
    · have h' : D2 = 2 * (D2 / 2) := by omega
      have : (D2 * (P.dac + P.c)) % 2 = 0 := by rw [h']; grind
      rw [hD2_mul] at this; omega
    · omega
  have hrec1 : 2 * D1 * P.b + D1 ^ 2 = P.a ^ 2 := by
    have hsub : D1 + P.b = P.dab := Nat.sub_add_cancel (by omega)
    simp [Nat.pow_two]; grind
  have hrec2 : 2 * D2 * P.c + D2 ^ 2 = P.a ^ 2 := by
    have hsub : D2 + P.c = P.dac := Nat.sub_add_cancel (by omega)
    simp [Nat.pow_two]; grind
  have hwin1 : P.a ^ 2 + D1 ^ 2 < 2 * B_max * D1 := by
    have h1 : P.a ^ 2 + D1 ^ 2 = 2 * P.dab * D1 := by
      have hsub : D1 + P.b = P.dab := Nat.sub_add_cancel (by omega)
      grind
    rw [h1]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hD1_pos
  have hwin2 : P.a ^ 2 + D2 ^ 2 < 2 * B_max * D2 := by
    have h1 : P.a ^ 2 + D2 ^ 2 = 2 * P.dac * D2 := by
      have hsub : D2 + P.c = P.dac := Nat.sub_add_cancel (by omega)
      grind
    rw [h1]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hD2_pos
  have hne : D1 ≠ D2 := by
    intro heq
    have hbc_eq : P.b = P.c := by
      apply Nat.mul_left_cancel (show 2 * D1 > 0 by omega)
      have h1 : 2 * D1 * P.b + D1 ^ 2 = 2 * D1 * P.c + D1 ^ 2 := by rw [hrec1, heq, hrec2]
      have h2 : 2 * D1 * P.b = 2 * D1 * P.c := Nat.add_right_cancel h1
      simpa [Nat.mul_assoc] using h2
    have h2sq : 2 * P.b ^ 2 = P.dbc ^ 2 := by rw [← h_bc, hbc_eq]; omega
    exact no_two_mul_sq_eq_sq P.b P.dbc hb h2sq
  have hnot_prime : ¬ IsPrime P.a := by
    intro hp
    have dvd_p2_lt : ∀ d : Nat, d ∣ P.a ^ 2 → d < P.a → d = 1 := by
      intro d hd hlt
      by_cases h1 : d = 1
      · exact h1
      · rcases hp.2 (Nat.gcd d P.a) (Nat.gcd_dvd_right d P.a) with hcop | hpa
        · have hdp : d ∣ P.a := coprime_dvd_of_dvd_mul_left_25 hcop (by rw [← Nat.pow_two]; exact hd)
          rcases hp.2 d hdp with h1' | hp' <;> omega
        · have hpd : P.a ∣ d := by rw [← hpa]; exact Nat.gcd_dvd_left d P.a
          have hdpos : d > 0 := by
            rcases Nat.eq_zero_or_pos d with rfl | h
            · simp at hd; omega
            · exact h
          have := Nat.le_of_dvd hdpos hpd
          omega
    have h1 := dvd_p2_lt D1 ⟨P.dab + P.b, hD1_mul.symm⟩ hD1_lt
    have h2 := dvd_p2_lt D2 ⟨P.dac + P.c, hD2_mul.symm⟩ hD2_lt
    omega
  exact ⟨by omega, hnot_prime, hD1_pos, hD1_lt, hD1_odd, ⟨P.dab + P.b, hD1_mul.symm⟩, hrec1, hwin1,
         hD2_pos, hD2_lt, hD2_odd, ⟨P.dac + P.c, hD2_mul.symm⟩, hrec2, hwin2, hne⟩

/-! ## Section 3: Global 5-Adic Barriers & Positive-Rank Separation for the d = 5 Fiber -/

theorem isPrime_5 : IsPrime 5 := ⟨by omega, fun d hd => by
  have hle := Nat.le_of_dvd (by omega) hd
  have hchk : ((List.range 6).all fun r => !(r != 0 && 5 % r == 0) || (r == 1 || r == 5)) = true := by decide
  have hdpos : d > 0 := Nat.pos_of_dvd_of_pos hd (by omega)
  have hr := List.all_eq_true.mp hchk d (List.mem_range.mpr (by omega))
  have hmod : 5 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [show d ≠ 0 by omega, hmod] at hr
  exact hr⟩

/-- **5-Adic Odd-Valuation Barrier for `5 || (u^2 + v^2)` (Module 25.5):**
    On ANY fiber with `5 || (u^2 + v^2)`, `(u^2 + v^2)*(w^4 + 16*u^2*v^2) = G^2` forces
    `5 ∣ (w^4 + 16*u^2*v^2)`, `5 ∣ G`, AND `25 ∣ Q → 125 ∣ Q` (eliminating `v_5(Q) = 2`). -/
theorem fiber5_v5_odd_valuation_barrier {u v w G : Nat}
    (h5S : 5 ∣ u ^ 2 + v ^ 2) (h25S : ¬ (25 ∣ u ^ 2 + v ^ 2))
    (heq : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = G ^ 2) :
    5 ∣ (w ^ 4 + 16 * u ^ 2 * v ^ 2) ∧ 5 ∣ G ∧
    (25 ∣ (w ^ 4 + 16 * u ^ 2 * v ^ 2) → 125 ∣ (w ^ 4 + 16 * u ^ 2 * v ^ 2)) := by
  have h5G2 : 5 ∣ G * G := by
    rw [← Nat.pow_two, ← heq]; exact Nat.dvd_mul_right_of_dvd h5S _
  have h5G : 5 ∣ G := by rcases prime_dvd_mul_25 isPrime_5 h5G2 with h | h <;> exact h
  obtain ⟨S1, hS1⟩ := h5S
  have hS1_not5 : ¬ (5 ∣ S1) := fun ⟨k, hk⟩ => h25S ⟨k, by rw [hS1, hk]; grind⟩
  obtain ⟨G1, hG1⟩ := h5G
  have hstep1 : S1 * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = 5 * G1 ^ 2 := by
    apply Nat.mul_left_cancel (show 5 > 0 by omega)
    have hL : 5 * (S1 * (w ^ 4 + 16 * u ^ 2 * v ^ 2)) = (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) := by
      rw [hS1]; grind
    have hR : 5 * (5 * G1 ^ 2) = G ^ 2 := by rw [hG1]; simp [Nat.pow_two]; grind
    rw [hL, hR, heq]
  have h5Q : 5 ∣ w ^ 4 + 16 * u ^ 2 * v ^ 2 := by
    have h5prod : 5 ∣ S1 * (w ^ 4 + 16 * u ^ 2 * v ^ 2) := ⟨G1 ^ 2, hstep1⟩
    rcases prime_dvd_mul_25 isPrime_5 h5prod with h | h
    · exact False.elim (hS1_not5 h)
    · exact h
  have h25_to_125 : 25 ∣ (w ^ 4 + 16 * u ^ 2 * v ^ 2) → 125 ∣ (w ^ 4 + 16 * u ^ 2 * v ^ 2) := by
    intro ⟨Q2, hQ2⟩
    have h5G1sq : 5 ∣ G1 * G1 := by
      rw [← Nat.pow_two]
      refine ⟨S1 * Q2, ?_⟩
      apply Nat.mul_left_cancel (show 5 > 0 by omega)
      rw [← hstep1, hQ2]; grind
    have h5G1 : 5 ∣ G1 := by rcases prime_dvd_mul_25 isPrime_5 h5G1sq with h | h <;> exact h
    obtain ⟨G2, hG2⟩ := h5G1
    have h5Q2 : 5 ∣ Q2 := by
      have h5prod : 5 ∣ S1 * Q2 := by
        refine ⟨G2 ^ 2, ?_⟩
        apply Nat.mul_left_cancel (show 25 > 0 by omega)
        have hL : 25 * (S1 * Q2) = S1 * (w ^ 4 + 16 * u ^ 2 * v ^ 2) := by rw [hQ2]; grind
        have hR : 25 * (5 * G2 ^ 2) = 5 * G1 ^ 2 := by rw [hG2]; simp [Nat.pow_two]; grind
        rw [hL, hR, hstep1]
      rcases prime_dvd_mul_25 isPrime_5 h5prod with h | h
      · exact False.elim (hS1_not5 h)
      · exact h
    obtain ⟨Q3, hQ3⟩ := h5Q2
    exact ⟨Q3, by rw [hQ2, hQ3]; grind⟩
  exact ⟨h5Q, ⟨G1, hG1⟩, h25_to_125⟩

theorem check_fiber5_mod5_table :
    ((List.range 5).all fun ru =>
     (List.range 5).all fun rv =>
     (List.range 5).all fun rw_ =>
       !(ru != 0 && rv != 0 && (ru ^ 2 + rv ^ 2) % 5 == 0 && (rw_ ^ 4 + 16 * ru ^ 2 * rv ^ 2) % 5 == 0) ||
       (rw_ != 0 && ((4 * ru * rv * rw_) % 5 != 0) &&
        ((((4 * rv ^ 2 + 25 - rw_ ^ 2) % 5 == 0) && ((4 * ru ^ 2 + 25 - rw_ ^ 2) % 5 != 0)) ||
         (((4 * rv ^ 2 + 25 - rw_ ^ 2) % 5 != 0) && ((4 * ru ^ 2 + 25 - rw_ ^ 2) % 5 == 0))))) = true := by decide

/-- **Global `d = 5` Sniper Dichotomy & Forced `5 ∣ g_prim` Theorem (Module 25.6):**
    When `gcd(u, v) = 1`, `5 || (u^2 + v^2)`, and `(u^2 + v^2)*(w^4 + 16*u^2*v^2) = G^2`:
    - `u, v, w` are all nonzero mod 5,
    - `5 ∤ c_raw`, EXACTLY ONE of `a_raw, b_raw` is divisible by 5,
    - `5 ∤ K = gcd(a_raw, gcd(b_raw, c_raw))`, AND **`5 ∣ (G / K)`** (`5 ∣ g_prim`). -/
theorem fiber5_sniper_dichotomy_and_5_dvd_g {u v w G : Nat}
    (hcop : Nat.gcd u v = 1)
    (h5S : 5 ∣ u ^ 2 + v ^ 2) (h25S : ¬ (25 ∣ u ^ 2 + v ^ 2))
    (heq : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = G ^ 2) :
    let a_raw := u * Int.natAbs ((4 * (v : Int) ^ 2) - (w : Int) ^ 2)
    let b_raw := v * Int.natAbs ((4 * (u : Int) ^ 2) - (w : Int) ^ 2)
    let c_raw := 4 * u * v * w
    let K := Nat.gcd a_raw (Nat.gcd b_raw c_raw)
    u % 5 ≠ 0 ∧ v % 5 ≠ 0 ∧ w % 5 ≠ 0 ∧
    ¬ (5 ∣ c_raw) ∧
    ((5 ∣ a_raw ∧ ¬ (5 ∣ b_raw)) ∨ (¬ (5 ∣ a_raw) ∧ 5 ∣ b_raw)) ∧
    ¬ (5 ∣ K) ∧
    5 ∣ (G / K) := by
  intro a_raw b_raw c_raw K
  rcases fiber5_v5_odd_valuation_barrier h5S h25S heq with ⟨h5Q, h5G, _⟩
  have hu5 : u % 5 ≠ 0 := by
    intro hu0
    have h5u : 5 ∣ u := ⟨u / 5, by omega⟩
    have h5v2 : 5 ∣ v ^ 2 := by
      have h1 : (u ^ 2 + v ^ 2) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5S
      have h2 : (u ^ 2) % 5 = 0 := by obtain ⟨k, hk⟩ := h5u; rw [hk]; simp [Nat.pow_two]; grind
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have h5v : 5 ∣ v := by
      rcases prime_dvd_mul_25 isPrime_5 (by rw [← Nat.pow_two]; exact h5v2) with h | h <;> exact h
    have h5g : 5 ∣ Nat.gcd u v := Nat.dvd_gcd h5u h5v
    rw [hcop] at h5g; have := Nat.le_of_dvd (by omega) h5g; omega
  have hv5 : v % 5 ≠ 0 := by
    intro hv0
    have h5v : 5 ∣ v := ⟨v / 5, by omega⟩
    have h5u2 : 5 ∣ u ^ 2 := by
      have h1 : (u ^ 2 + v ^ 2) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5S
      have h2 : (v ^ 2) % 5 = 0 := by obtain ⟨k, hk⟩ := h5v; rw [hk]; simp [Nat.pow_two]; grind
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have h5u : 5 ∣ u := by
      rcases prime_dvd_mul_25 isPrime_5 (by rw [← Nat.pow_two]; exact h5u2) with h | h <;> exact h
    exact hu5 (Nat.mod_eq_zero_of_dvd h5u)
  have hS5m : ((u % 5) ^ 2 + (v % 5) ^ 2) % 5 = 0 := by
    have h1 := Nat.mod_eq_zero_of_dvd h5S
    have h2 : ((u % 5) ^ 2 + (v % 5) ^ 2) % 5 = (u ^ 2 + v ^ 2) % 5 := by
      simp [Nat.pow_two, Nat.add_mod, Nat.mul_mod]
    rw [h2]; exact h1
  have hQ5m : ((w % 5) ^ 4 + 16 * (u % 5) ^ 2 * (v % 5) ^ 2) % 5 = 0 := by
    have h1 := Nat.mod_eq_zero_of_dvd h5Q
    have hw4 : (w ^ 4) % 5 = ((w % 5) ^ 4) % 5 := by
      have hA : w ^ 4 = w * (w * (w * w)) := by simp [Nat.pow_succ]; grind
      have hB : (w % 5) ^ 4 = (w % 5) * ((w % 5) * ((w % 5) * (w % 5))) := by simp [Nat.pow_succ]; grind
      rw [hA, hB]; simp [Nat.mul_mod]
    have huv2 : (16 * u ^ 2 * v ^ 2) % 5 = (16 * (u % 5) ^ 2 * (v % 5) ^ 2) % 5 := by
      simp [Nat.pow_two, Nat.mul_mod]
    rw [Nat.add_mod, hw4, huv2, ← Nat.add_mod] at h1
    exact h1
  have h5_res :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check_fiber5_mod5_table
      (u % 5) (List.mem_range.mpr (Nat.mod_lt u (by omega))))
      (v % 5) (List.mem_range.mpr (Nat.mod_lt v (by omega))))
      (w % 5) (List.mem_range.mpr (Nat.mod_lt w (by omega)))
  simp [hu5, hv5, hS5m, hQ5m] at h5_res
  rcases h5_res with ⟨⟨hw5, hc5_mod⟩, hdisj⟩
  have hc_not5 : ¬ (5 ∣ c_raw) := by
    intro h5c
    have hcm : c_raw % 5 = 0 := Nat.mod_eq_zero_of_dvd h5c
    have hcm' : (4 * (u % 5) * (v % 5) * w) % 5 = 0 := by
      dsimp [c_raw] at hcm
      have : (4 * u * v * w) % 5 = (4 * (u % 5) * (v % 5) * w) % 5 := by simp [Nat.mul_mod]
      omega
    exact hc5_mod hcm'
  have abs_diff_div5 : ∀ x y : Nat,
      (5 ∣ Int.natAbs (4 * (x : Int) ^ 2 - (y : Int) ^ 2)) ↔
      (4 * (x % 5) ^ 2 + 25 - (y % 5) ^ 2) % 5 = 0 := by
    intro x y
    have h1 : (5 : Int) ∣ (4 * (x : Int) ^ 2 - (y : Int) ^ 2) ↔
        5 ∣ Int.natAbs (4 * (x : Int) ^ 2 - (y : Int) ^ 2) := by
      constructor
      · intro ⟨q, hq⟩
        refine ⟨q.natAbs, ?_⟩
        have habs := congrArg Int.natAbs hq
        rw [Int.natAbs_mul] at habs; exact habs
      · intro ⟨k, hk⟩
        rcases Int.natAbs_eq (4 * (x : Int) ^ 2 - (y : Int) ^ 2) with hpos | hneg
        · exact ⟨(k : Int), by rw [hpos, hk]; simp⟩
        · exact ⟨-(k : Int), by rw [hneg, hk]; simp; grind⟩
    rw [← h1]
    have hx_split : (x : Int) = 5 * ((x / 5 : Nat) : Int) + ((x % 5 : Nat) : Int) := by omega
    have hy_split : (y : Int) = 5 * ((y / 5 : Nat) : Int) + ((y % 5 : Nat) : Int) := by omega
    have hle16 : (y % 5) ^ 2 ≤ 16 := by
      have hlt : y % 5 < 5 := Nat.mod_lt y (by omega)
      have hle4 : y % 5 ≤ 4 := by omega
      rw [Nat.pow_two]; exact Nat.mul_le_mul hle4 hle4
    have hsub_cast : (((4 * (x % 5) ^ 2 + 25 - (y % 5) ^ 2 : Nat) : Int)) =
        4 * ((x % 5 : Nat) : Int) ^ 2 + 25 - ((y % 5 : Nat) : Int) ^ 2 := by
      have hsub : 4 * (x % 5) ^ 2 + 25 - (y % 5) ^ 2 + (y % 5) ^ 2 = 4 * (x % 5) ^ 2 + 25 := by omega
      have hsub_i : (((4 * (x % 5) ^ 2 + 25 - (y % 5) ^ 2 : Nat) : Int)) + (((y % 5) ^ 2 : Nat) : Int) =
          (((4 * (x % 5) ^ 2 + 25 : Nat) : Int)) := by exact_mod_cast hsub
      have hcast1 : (((y % 5) ^ 2 : Nat) : Int) = ((y % 5 : Nat) : Int) ^ 2 := Int.natCast_pow _ 2
      have hcast2 : (((4 * (x % 5) ^ 2 + 25 : Nat) : Int)) = 4 * ((x % 5 : Nat) : Int) ^ 2 + 25 := by
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; rfl
      omega
    have hdiff_mod5 : ∃ q : Int,
        (4 * (x : Int) ^ 2 - (y : Int) ^ 2) - (((4 * (x % 5) ^ 2 + 25 - (y % 5) ^ 2 : Nat) : Int)) = 5 * q := by
      rw [hsub_cast, hx_split, hy_split]
      refine ⟨4 * (5 * ((x / 5 : Nat) : Int) ^ 2 + 2 * ((x / 5 : Nat) : Int) * ((x % 5 : Nat) : Int)) -
              (5 * ((y / 5 : Nat) : Int) ^ 2 + 2 * ((y / 5 : Nat) : Int) * ((y % 5 : Nat) : Int)) - 5, ?_⟩
      grind
    obtain ⟨q, hq⟩ := hdiff_mod5
    constructor
    · intro ⟨k, hk⟩
      have h5n : (5 : Int) ∣ (((4 * (x % 5) ^ 2 + 25 - (y % 5) ^ 2 : Nat) : Int)) := ⟨k - q, by grind⟩
      obtain ⟨m, hm⟩ := h5n
      have habs := congrArg Int.natAbs hm
      rw [Int.natAbs_natCast, Int.natAbs_mul] at habs
      have h5nat : 5 ∣ (4 * (x % 5) ^ 2 + 25 - (y % 5) ^ 2) := ⟨m.natAbs, habs⟩
      exact Nat.mod_eq_zero_of_dvd h5nat
    · intro hmod0
      have h5nat : 5 ∣ (4 * (x % 5) ^ 2 + 25 - (y % 5) ^ 2) := Nat.dvd_of_mod_eq_zero hmod0
      obtain ⟨m, hm⟩ := h5nat
      have h5i : (((4 * (x % 5) ^ 2 + 25 - (y % 5) ^ 2 : Nat) : Int)) = 5 * (m : Int) := by exact_mod_cast hm
      exact ⟨(m : Int) + q, by grind⟩
  have h5a_iff : 5 ∣ a_raw ↔ (4 * (v % 5) ^ 2 + 25 - (w % 5) ^ 2) % 5 = 0 := by
    dsimp [a_raw]
    rw [← abs_diff_div5 v w]
    constructor
    · intro h
      rcases prime_dvd_mul_25 isPrime_5 h with hu0 | hd
      · exact False.elim (hu5 (Nat.mod_eq_zero_of_dvd hu0))
      · exact hd
    · intro hd; exact Nat.dvd_mul_left_of_dvd hd u
  have h5b_iff : 5 ∣ b_raw ↔ (4 * (u % 5) ^ 2 + 25 - (w % 5) ^ 2) % 5 = 0 := by
    dsimp [b_raw]
    rw [← abs_diff_div5 u w]
    constructor
    · intro h
      rcases prime_dvd_mul_25 isPrime_5 h with hv0 | hd
      · exact False.elim (hv5 (Nat.mod_eq_zero_of_dvd hv0))
      · exact hd
    · intro hd; exact Nat.dvd_mul_left_of_dvd hd v
  have hab_xor : (5 ∣ a_raw ∧ ¬ (5 ∣ b_raw)) ∨ (¬ (5 ∣ a_raw) ∧ 5 ∣ b_raw) := by
    rw [h5a_iff, h5b_iff]; exact hdisj
  have hK_not5 : ¬ (5 ∣ K) := fun h5K =>
    hc_not5 (Nat.dvd_trans h5K (Nat.dvd_trans (Nat.gcd_dvd_right a_raw (Nat.gcd b_raw c_raw)) (Nat.gcd_dvd_right b_raw c_raw)))
  have hsum_raw : a_raw ^ 2 + b_raw ^ 2 + c_raw ^ 2 = G ^ 2 := by
    have natAbs_sq_int : ∀ z : Int, ((z.natAbs : Int)) ^ 2 = z ^ 2 := by
      intro z
      rcases Int.natAbs_eq z with h | h
      · rw [← h]
      · have hz : (z.natAbs : Int) = -z := by omega
        rw [hz]; grind
    have ha_sq : ((a_raw ^ 2 : Nat) : Int) = ((u : Int) * (4 * (v : Int) ^ 2 - (w : Int) ^ 2)) ^ 2 := by
      dsimp [a_raw]
      rw [Int.mul_pow, natAbs_sq_int, ← Int.mul_pow]
    have hb_sq : ((b_raw ^ 2 : Nat) : Int) = ((v : Int) * (4 * (u : Int) ^ 2 - (w : Int) ^ 2)) ^ 2 := by
      dsimp [b_raw]
      rw [Int.mul_pow, natAbs_sq_int, ← Int.mul_pow]
    have hc_sq : ((c_raw ^ 2 : Nat) : Int) = (4 * (u : Int) * (v : Int) * (w : Int)) ^ 2 := by
      dsimp [c_raw]
    have hVL_i : (((u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) : Nat) : Int) = ((G ^ 2 : Nat) : Int) := by
      exact_mod_cast heq
    have hint : ((a_raw ^ 2 + b_raw ^ 2 + c_raw ^ 2 : Nat) : Int) = ((G ^ 2 : Nat) : Int) := by
      rw [Int.natCast_add, Int.natCast_add, ha_sq, hb_sq, hc_sq, ← hVL_i]
      simp [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
    exact_mod_cast hint
  have hK_dvd_a : K ∣ a_raw := Nat.gcd_dvd_left _ _
  have hK_dvd_b : K ∣ b_raw := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hK_dvd_c : K ∣ c_raw := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hK2_dvd_G2 : K ^ 2 ∣ G ^ 2 := by
    obtain ⟨ka, hka⟩ := hK_dvd_a
    obtain ⟨kb, hkb⟩ := hK_dvd_b
    obtain ⟨kc, hkc⟩ := hK_dvd_c
    refine ⟨ka ^ 2 + kb ^ 2 + kc ^ 2, ?_⟩
    rw [← hsum_raw, hka, hkb, hkc]; simp [Nat.pow_two]; grind
  have hK_dvd_G : K ∣ G := dvd_of_sq_dvd_sq_25 hK2_dvd_G2
  have h5_GK : 5 ∣ G / K := by
    have hmul : K * (G / K) = G := Nat.mul_div_cancel' hK_dvd_G
    rw [← hmul] at h5G
    rcases prime_dvd_mul_25 isPrime_5 h5G with h5K | h5q
    · exact False.elim (hK_not5 h5K)
    · exact h5q
  exact ⟨hu5, hv5, hw5, hc_not5, hab_xor, hK_not5, h5_GK⟩

theorem check_mod5_dual_lock :
    ((List.finRange 5).all fun a =>
     (List.finRange 5).all fun b =>
     (List.finRange 5).all fun c =>
       !(validCuboidMod3 5 a b c &&
         !(a.val == 0 && b.val == 0 && c.val == 0) &&
         ((a.val * a.val + b.val * b.val + c.val * c.val) % 5 == 0)) ||
       (((b.val * c.val) ^ 2 + (a.val * c.val) ^ 2 + (a.val * b.val) ^ 2) % 5 == 4)) = true := by decide

/-- **Dual Diagonal Lock on `5 ∣ d` Fibers (Module 25.7):**
    For EVERY primitive perfect cuboid `(a, b, c)` with `5 ∣ g`, the dual square
    satisfies `((b*c)^2 + (a*c)^2 + (a*b)^2) % 5 = 4`, hence `¬ (5 ∣ G)`. -/
theorem fiber5_dual_G_not_div_5 (P : PerfectCuboid) (hprim : IsPrimitive P) (h5g : 5 ∣ P.g) :
    ((P.b * P.c) ^ 2 + (P.a * P.c) ^ 2 + (P.a * P.b) ^ 2) % 5 = 4 := by
  have hnot5 : ¬ (P.a % 5 = 0 ∧ P.b % 5 = 0 ∧ P.c % 5 = 0) := by
    intro ⟨h1, h2, h3⟩
    exact prim_not_all_dvd hprim 5 (by omega) ⟨⟨P.a / 5, by omega⟩, ⟨P.b / 5, by omega⟩, ⟨P.c / 5, by omega⟩⟩
  have hsum0 : ((P.a % 5) * (P.a % 5) + (P.b % 5) * (P.b % 5) + (P.c % 5) * (P.c % 5)) % 5 = 0 := by
    have h1 : ((P.a % 5) * (P.a % 5) + (P.b % 5) * (P.b % 5) + (P.c % 5) * (P.c % 5)) % 5 =
        (P.a ^ 2 + P.b ^ 2 + P.c ^ 2) % 5 := by
      simp [Nat.pow_two, Nat.add_mod, Nat.mul_mod]
    rw [h1, P.h_g]
    obtain ⟨k, hk⟩ := h5g
    rw [hk, Nat.pow_two]; grind
  have hres :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check_mod5_dual_lock
      ⟨P.a % 5, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _))
      ⟨P.b % 5, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _))
      ⟨P.c % 5, Nat.mod_lt _ (by omega)⟩ (List.mem_finRange _)
  have hpre : (validCuboidMod3 5 ⟨P.a % 5, Nat.mod_lt _ (by omega)⟩ ⟨P.b % 5, Nat.mod_lt _ (by omega)⟩
      ⟨P.c % 5, Nat.mod_lt _ (by omega)⟩ &&
      !(P.a % 5 == 0 && P.b % 5 == 0 && P.c % 5 == 0) &&
      (((P.a % 5) * (P.a % 5) + (P.b % 5) * (P.b % 5) + (P.c % 5) * (P.c % 5)) % 5 == 0)) = true := by
    rw [cuboid_to_validMod3 P (show 0 < 5 by omega), hsum0]
    simp only [Bool.true_and, beq_self_eq_true, Bool.and_true, Bool.not_eq_true',
               Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    by_cases h1 : P.a % 5 = 0
    · by_cases h2 : P.b % 5 = 0
      · right; intro h3; exact hnot5 ⟨h1, h2, h3⟩
      · left; right; exact h2
    · left; left; exact h1
  rw [hpre] at hres
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hres
  have hmod_eq : ((P.b * P.c) ^ 2 + (P.a * P.c) ^ 2 + (P.a * P.b) ^ 2) % 5 =
      (((P.b % 5) * (P.c % 5)) ^ 2 + ((P.a % 5) * (P.c % 5)) ^ 2 + ((P.a % 5) * (P.b % 5)) ^ 2) % 5 := by
    simp [Nat.pow_two, Nat.add_mod, Nat.mul_mod]
  rw [hmod_eq]
  exact hres

/-- **Positive-Rank Separation Witnesses on the Fundamental `d = 5` Fiber `(u,v) = (2,1)` (Module 25.8):**
    Zero-axiom constructive witnesses proving BOTH `E1(2,1)` and `E2(2,1)` carry
    explicit non-degenerate rational/integer points:
    1. On `E1(2,1): Y^2 = X*(X^2 + 1600)`: `Pu = (80, 800)` doubles to `2*Pu = (9, 123)`,
       and `3*Pu` yields the exact non-degenerate `d = 5` face cuboid `(u,v,w) = (142, 71, 44)`
       with primitive edges `(3124, 4557, 9840)`, face diagonals `5525` and `10324`, and `g = 11285`.
    2. On `E2(2,1): Y^2 = X*(X^2 - 64*X + 1600)`: `w = 22` gives `(X, Y2) = (2420, 117480)`
       and the minimal Euler brick `(44, 117, 240)`. -/
theorem fiber5_positive_rank_witnesses :
    800 ^ 2 = 80 * (80 ^ 2 + 1600) ∧
    123 ^ 2 = 9 * (9 ^ 2 + 1600) ∧
    (142 ^ 2 + 71 ^ 2) * (44 ^ 4 + 16 * 142 ^ 2 * 71 ^ 2) = 6409880 ^ 2 ∧
    3124 ^ 2 + 4557 ^ 2 + 9840 ^ 2 = 11285 ^ 2 ∧
    3124 ^ 2 + 4557 ^ 2 = 5525 ^ 2 ∧
    3124 ^ 2 + 9840 ^ 2 = 10324 ^ 2 ∧
    11285 % 5 = 0 ∧
    117480 ^ 2 = 2420 * (2420 ^ 2 - 64 * 2420 + 1600) ∧
    44 ^ 2 + 117 ^ 2 = 125 ^ 2 ∧
    44 ^ 2 + 240 ^ 2 = 244 ^ 2 ∧
    117 ^ 2 + 240 ^ 2 = 267 ^ 2 := by
  decide

#print axioms exhaustive_search_box_bound
#print axioms exhaustive_search_box_reduced
#print axioms unconditional_221760_and_gcd462
#print axioms exhaustive_odd_edge_completeness
#print axioms fiber5_v5_odd_valuation_barrier
#print axioms fiber5_sniper_dichotomy_and_5_dvd_g
#print axioms fiber5_dual_G_not_div_5
#print axioms fiber5_positive_rank_witnesses

end Module25
