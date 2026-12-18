/-
  Module 23: Universal (u, v, w) Euler Brick Reduction, Lossless Sniper
  Congruence Theorem, and Unconditional Fourth-Power Prime Exclusions.
  Pure-core Lean 4 (no Mathlib, no sorry, no axiom, no native_decide).

  Main results:
  1. `sniper_bridge_identity` & `sniper_prime_power_split`:
       Exact polynomial factorization
         w^4 + 16*u^2*v^2 = (w - 2u)(w + 2u)(w - 2v)(w + 2v) + 4*w^2*(u^2 + v^2),
       proving that for EVERY odd prime power p^k dividing gcd(u^2+v^2, w^4+16u^2v^2)
       (with gcd(u,v) = 1), p^k divides one of {w - 2u, w + 2u, w - 2v, w + 2v}.
       Certifies Module 22's CRT Sniper Generator is 100% lossless!
  2. `universal_euler_brick_to_uvw` & `universal_perfect_cuboid_to_uvw`:
       Constructively proves EVERY integer Euler brick / perfect cuboid (including
       non-Saunderson families) embeds into the (u, v, w) parametrization via
       u = d_bc + b, v = d_ac + a, w = 2*c, satisfying BOTH:
         (u^2 + v^2) * (w^4 + 16*u^2*v^2) = (8*u*v*g)^2
         (u^2 + v^2) * (w^4 + 16*u^2*v^2) - 16*u^2*v^2*w^2 = (8*u*v*d_ab)^2.
  3. `euler_brick_44_117_240_in_uvw`:
       Formal verification that non-Saunderson Euler brick (44, 117, 240) arises
       at (u, v, w) = (2, 1, 22) with u^2 + v^2 ≠ w^2.
  4. `unconditional_not_dvd_sum_fourth_{3,5,11,19,29,43,53,59,67}`:
       Unconditional proof (WITHOUT assuming an integer dual diagonal G) that
       p ∤ (a^4 + b^4 + c^4) for every primitive perfect cuboid and every
       p ∈ {3, 5, 11, 19, 29, 43, 53, 59, 67}.
  5. `inert_83_local_counterexample`:
       Formal proof that at p = 83 ≡ 3 (mod 8), (1, 5, 29) solves all four
       perfect cuboid equations mod 83 with 83 ∣ (a^4 + b^4 + c^4), 83 ∤ g,
       and a^2*b^2 + a^2*c^2 + b^2*c^2 a quadratic nonresidue mod 83.
-/

namespace Module23

/-! ## Section 1: Pure-Core Integer Divisibility & Sniper Prime-Power Splitting -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem nat_coprime_dvd_of_dvd_mul_left {p a b : Nat} (hcop : Nat.gcd p a = 1) (hdvd : p ∣ a * b) :
    p ∣ b := by
  have h1 : Nat.gcd (p * b) (a * b) = Nat.gcd p a * b := Nat.gcd_mul_right p b a
  rw [hcop, Nat.one_mul] at h1
  have h3 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right p b) hdvd
  rw [h1] at h3
  exact h3

theorem nat_prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
  · exact Or.inr (nat_coprime_dvd_of_dvd_mul_left h1 hdvd)
  · left; rw [← hp']; exact Nat.gcd_dvd_right p a

theorem nat_prime_dvd_of_dvd_sq {p a : Nat} (hp : IsPrime p) (h : p ∣ a * a) : p ∣ a := by
  rcases nat_prime_dvd_mul hp h with h1 | h1 <;> exact h1

theorem int_dvd_iff_natAbs {p : Nat} {x : Int} : ((p : Int) ∣ x) ↔ (p ∣ x.natAbs) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have : x.natAbs = ((p : Int) * k).natAbs := by rw [hk]
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
  · rintro ⟨k, hk⟩
    rcases Int.natAbs_eq x with hx | hx
    · refine ⟨(k : Int), ?_⟩
      rw [hx, hk]; simp
    · refine ⟨-(k : Int), ?_⟩
      rw [hx, hk]; simp; grind

theorem int_prime_dvd_mul {p : Nat} {x y : Int} (hp : IsPrime p) (h : (p : Int) ∣ x * y) :
    (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  rw [int_dvd_iff_natAbs, Int.natAbs_mul] at h
  rcases nat_prime_dvd_mul hp h with hx | hy
  · left; exact int_dvd_iff_natAbs.mpr hx
  · right; exact int_dvd_iff_natAbs.mpr hy

theorem int_prime_pow_dvd_of_not_dvd_left {p k : Nat} {x y : Int}
    (hp : IsPrime p) (hpx : ¬ ((p : Int) ∣ x)) (hdvd : (p : Int) ^ k ∣ x * y) :
    (p : Int) ^ k ∣ y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    have hp_xy : (p : Int) ∣ x * y := by
      have hsub : (p : Int) ∣ (p : Int) ^ (k + 1) := ⟨(p : Int) ^ k, by rw [Int.pow_succ]; grind⟩
      exact Int.dvd_trans hsub hdvd
    rcases int_prime_dvd_mul hp hp_xy with hx | hy
    · exact False.elim (hpx hx)
    · obtain ⟨y', hy'⟩ := hy
      have hdvd' : (p : Int) ^ k ∣ x * y' := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q, ?_⟩
        have hpne : (p : Int) ≠ 0 := by have := hp.1; omega
        apply Int.eq_of_mul_eq_mul_left hpne
        have h1 : (p : Int) * (x * y') = x * y := by rw [hy']; grind
        have h2 : (p : Int) * ((p : Int) ^ k * q) = (p : Int) ^ (k + 1) * q := by
          rw [Int.pow_succ]; grind
        rw [h1, h2, hq]
      obtain ⟨r, hr⟩ := ih hdvd'
      refine ⟨r, ?_⟩
      rw [hy', hr, Int.pow_succ]; grind

/-- **Sniper Polynomial Bridge Identity (Module 22 / 23):**
    `w^4 + 16*u^2*v^2 = (w - 2u)(w + 2u)(w - 2v)(w + 2v) + 4*w^2*(u^2 + v^2)`. -/
theorem sniper_bridge_identity (u v w : Int) :
    w ^ 4 + 16 * u ^ 2 * v ^ 2 =
      (w - 2 * u) * (w + 2 * u) * (w - 2 * v) * (w + 2 * v) + 4 * w ^ 2 * (u ^ 2 + v ^ 2) := by
  grind

/-- **Sniper Divisibility Theorem:**
    Any common divisor `d` of `u^2 + v^2` and `w^4 + 16*u^2*v^2` divides the
    quartic product `(w - 2u)(w + 2u)(w - 2v)(w + 2v)`. -/
theorem sniper_factor_divisibility {d u v w : Int}
    (h1 : d ∣ u ^ 2 + v ^ 2) (h2 : d ∣ w ^ 4 + 16 * u ^ 2 * v ^ 2) :
    d ∣ (w - 2 * u) * (w + 2 * u) * (w - 2 * v) * (w + 2 * v) := by
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := h2
  refine ⟨q2 - 4 * w ^ 2 * q1, ?_⟩
  have hbr := sniper_bridge_identity u v w
  rw [hq1, hq2] at hbr
  grind

/-- **Lossless Sniper Prime-Power Splitting Theorem (Module 22 / 23):**
    For any odd prime `p`, `k ≥ 1`, and coprime integers `(u, v)`, if `p^k` divides
    both `u^2 + v^2` and `w^4 + 16*u^2*v^2`, then `p^k` MUST divide one of the four
    linear forms `w - 2u`, `w + 2u`, `w - 2v`, `w + 2v`.
    Hence `w ≡ ±2u, ±2v (mod p^k)` is an exact, lossless residue set for CRT generation. -/
theorem sniper_prime_power_split {p k : Nat} {u v w : Int}
    (hp : IsPrime p) (hp_odd : p ≠ 2) (hk : k ≥ 1)
    (hcop : Nat.gcd u.natAbs v.natAbs = 1)
    (huv : (p : Int) ^ k ∣ u ^ 2 + v ^ 2)
    (hw4 : (p : Int) ^ k ∣ w ^ 4 + 16 * u ^ 2 * v ^ 2) :
    (p : Int) ^ k ∣ (w - 2 * u) ∨
    (p : Int) ^ k ∣ (w + 2 * u) ∨
    (p : Int) ^ k ∣ (w - 2 * v) ∨
    (p : Int) ^ k ∣ (w + 2 * v) := by
  have hprod : (p : Int) ^ k ∣ (w - 2 * u) * (w + 2 * u) * (w - 2 * v) * (w + 2 * v) :=
    sniper_factor_divisibility huv hw4
  have hp_uv : (p : Int) ∣ u ^ 2 + v ^ 2 := by
    obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    rw [ht] at huv
    exact Int.dvd_trans ⟨(p : Int) ^ t, by rw [Int.pow_succ]; grind⟩ huv
  have hp_not_2 : ¬ ((p : Int) ∣ 2) := by
    intro h
    have hn : p ∣ 2 := int_dvd_iff_natAbs.mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hn
    have := hp.1; omega
  have hp_not_u : ¬ ((p : Int) ∣ u) := by
    intro hpu
    have hpu2 : (p : Int) ∣ u ^ 2 := by
      obtain ⟨q, hq⟩ := hpu; exact ⟨p * q * q, by rw [hq]; grind⟩
    have hpv2 : (p : Int) ∣ v ^ 2 := by
      obtain ⟨q1, hq1⟩ := hp_uv; obtain ⟨q2, hq2⟩ := hpu2
      exact ⟨q1 - q2, by grind⟩
    have hpv : (p : Int) ∣ v := by
      have hsq : (p : Int) ∣ v * v := by
        have hv2 : v ^ 2 = v * v := by grind
        rw [← hv2]; exact hpv2
      rcases int_prime_dvd_mul hp hsq with h | h <;> exact h
    have h1 : p ∣ u.natAbs := int_dvd_iff_natAbs.mp hpu
    have h2 : p ∣ v.natAbs := int_dvd_iff_natAbs.mp hpv
    have hg : p ∣ Nat.gcd u.natAbs v.natAbs := Nat.dvd_gcd h1 h2
    rw [hcop] at hg
    have := Nat.le_of_dvd (by omega) hg
    have := hp.1; omega
  have hp_not_v : ¬ ((p : Int) ∣ v) := by
    intro hpv
    have hpv2 : (p : Int) ∣ v ^ 2 := by
      obtain ⟨q, hq⟩ := hpv; exact ⟨p * q * q, by rw [hq]; grind⟩
    have hpu2 : (p : Int) ∣ u ^ 2 := by
      obtain ⟨q1, hq1⟩ := hp_uv; obtain ⟨q2, hq2⟩ := hpv2
      exact ⟨q1 - q2, by grind⟩
    have hpu : (p : Int) ∣ u := by
      have hsq : (p : Int) ∣ u * u := by
        have hu2 : u ^ 2 = u * u := by grind
        rw [← hu2]; exact hpu2
      rcases int_prime_dvd_mul hp hsq with h | h <;> exact h
    exact hp_not_u hpu
  -- Pairwise differences among f1 = w-2u, f2 = w+2u, f3 = w-2v, f4 = w+2v are not divisible by p:
  have hp_not_4u : ¬ ((p : Int) ∣ 4 * u) := by
    intro h
    rcases int_prime_dvd_mul hp h with h4 | hu
    · have h22 : (p : Int) ∣ 2 * 2 := by simpa using h4
      rcases int_prime_dvd_mul hp h22 with h2 | h2 <;> exact hp_not_2 h2
    · exact hp_not_u hu
  have hp_not_4v : ¬ ((p : Int) ∣ 4 * v) := by
    intro h
    rcases int_prime_dvd_mul hp h with h4 | hv
    · have h22 : (p : Int) ∣ 2 * 2 := by simpa using h4
      rcases int_prime_dvd_mul hp h22 with h2 | h2 <;> exact hp_not_2 h2
    · exact hp_not_v hv
  have hp_not_2_uv : ¬ ((p : Int) ∣ 2 * (u - v)) := by
    intro h
    rcases int_prime_dvd_mul hp h with h2 | huv_d
    · exact hp_not_2 h2
    · have h2u2 : (p : Int) ∣ 2 * u ^ 2 := by
        obtain ⟨q1, hq1⟩ := huv_d
        obtain ⟨q2, hq2⟩ := hp_uv
        refine ⟨q1 * (u + v) + q2, ?_⟩
        have : (u - v) * (u + v) + (u ^ 2 + v ^ 2) = 2 * u ^ 2 := by grind
        rw [hq1, hq2] at this; grind
      rcases int_prime_dvd_mul hp h2u2 with h2 | hu2
      · exact hp_not_2 h2
      · have hsq : (p : Int) ∣ u * u := by
          have hu2' : u ^ 2 = u * u := by grind
          rw [← hu2']; exact hu2
        rcases int_prime_dvd_mul hp hsq with hu | hu <;> exact hp_not_u hu
  have hp_not_2_u_plus_v : ¬ ((p : Int) ∣ 2 * (u + v)) := by
    intro h
    rcases int_prime_dvd_mul hp h with h2 | huv_d
    · exact hp_not_2 h2
    · have h2u2 : (p : Int) ∣ 2 * u ^ 2 := by
        obtain ⟨q1, hq1⟩ := huv_d
        obtain ⟨q2, hq2⟩ := hp_uv
        refine ⟨q1 * (u - v) + q2, ?_⟩
        have : (u + v) * (u - v) + (u ^ 2 + v ^ 2) = 2 * u ^ 2 := by grind
        rw [hq1, hq2] at this; grind
      rcases int_prime_dvd_mul hp h2u2 with h2 | hu2
      · exact hp_not_2 h2
      · have hsq : (p : Int) ∣ u * u := by
          have hu2' : u ^ 2 = u * u := by grind
          rw [← hu2']; exact hu2
        rcases int_prime_dvd_mul hp hsq with hu | hu <;> exact hp_not_u hu
  -- Helper: if p divides one factor, it cannot divide any of the other three!
  let f1 := w - 2 * u
  let f2 := w + 2 * u
  let f3 := w - 2 * v
  let f4 := w + 2 * v
  have sub_dvd : ∀ x y : Int, (p : Int) ∣ x → (p : Int) ∣ y → (p : Int) ∣ (x - y) := by
    intro x y ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a - b, by grind⟩
  have h12_excl : (p : Int) ∣ f1 → ¬ ((p : Int) ∣ f2) := fun h1 h2 =>
    hp_not_4u (by have := sub_dvd f2 f1 h2 h1; simpa [f1, f2, show f2 - f1 = 4 * u by grind] using this)
  have h13_excl : (p : Int) ∣ f1 → ¬ ((p : Int) ∣ f3) := fun h1 h3 =>
    hp_not_2_uv (by have := sub_dvd f3 f1 h3 h1; simpa [f1, f3, show f3 - f1 = 2 * (u - v) by grind] using this)
  have h14_excl : (p : Int) ∣ f1 → ¬ ((p : Int) ∣ f4) := fun h1 h4 =>
    hp_not_2_u_plus_v (by have := sub_dvd f4 f1 h4 h1; simpa [f1, f4, show f4 - f1 = 2 * (u + v) by grind] using this)
  have h23_excl : (p : Int) ∣ f2 → ¬ ((p : Int) ∣ f3) := fun h2 h3 =>
    hp_not_2_u_plus_v (by have := sub_dvd f2 f3 h2 h3; simpa [f2, f3, show f2 - f3 = 2 * (u + v) by grind] using this)
  have h24_excl : (p : Int) ∣ f2 → ¬ ((p : Int) ∣ f4) := fun h2 h4 =>
    hp_not_2_uv (by have := sub_dvd f2 f4 h2 h4; simpa [f2, f4, show f2 - f4 = 2 * (u - v) by grind] using this)
  have h34_excl : (p : Int) ∣ f3 → ¬ ((p : Int) ∣ f4) := fun h3 h4 =>
    hp_not_4v (by have := sub_dvd f4 f3 h4 h3; simpa [f3, f4, show f4 - f3 = 4 * v by grind] using this)
  -- Case split on which factor (if any) is divisible by p
  by_cases hf1 : (p : Int) ∣ f1
  · left
    have h2 := h12_excl hf1
    have h3 := h13_excl hf1
    have h4 := h14_excl hf1
    have hprod' : (p : Int) ^ k ∣ f2 * (f3 * (f4 * f1)) := by
      have : f2 * (f3 * (f4 * f1)) = f1 * f2 * f3 * f4 := by grind
      rw [this]; exact hprod
    have s1 := int_prime_pow_dvd_of_not_dvd_left hp h2 hprod'
    have s2 := int_prime_pow_dvd_of_not_dvd_left hp h3 s1
    exact int_prime_pow_dvd_of_not_dvd_left hp h4 s2
  · by_cases hf2 : (p : Int) ∣ f2
    · right; left
      have h3 := h23_excl hf2
      have h4 := h24_excl hf2
      have hprod' : (p : Int) ^ k ∣ f1 * (f3 * (f4 * f2)) := by
        have : f1 * (f3 * (f4 * f2)) = f1 * f2 * f3 * f4 := by grind
        rw [this]; exact hprod
      have s1 := int_prime_pow_dvd_of_not_dvd_left hp hf1 hprod'
      have s2 := int_prime_pow_dvd_of_not_dvd_left hp h3 s1
      exact int_prime_pow_dvd_of_not_dvd_left hp h4 s2
    · by_cases hf3 : (p : Int) ∣ f3
      · right; right; left
        have h4 := h34_excl hf3
        have hprod' : (p : Int) ^ k ∣ f1 * (f2 * (f4 * f3)) := by
          have : f1 * (f2 * (f4 * f3)) = f1 * f2 * f3 * f4 := by grind
          rw [this]; exact hprod
        have s1 := int_prime_pow_dvd_of_not_dvd_left hp hf1 hprod'
        have s2 := int_prime_pow_dvd_of_not_dvd_left hp hf2 s1
        exact int_prime_pow_dvd_of_not_dvd_left hp h4 s2
      · by_cases hf4 : (p : Int) ∣ f4
        · right; right; right
          have hprod' : (p : Int) ^ k ∣ f1 * (f2 * (f3 * f4)) := by
            have : f1 * (f2 * (f3 * f4)) = f1 * f2 * f3 * f4 := by grind
            rw [this]; exact hprod
          have s1 := int_prime_pow_dvd_of_not_dvd_left hp hf1 hprod'
          have s2 := int_prime_pow_dvd_of_not_dvd_left hp hf2 s1
          exact int_prime_pow_dvd_of_not_dvd_left hp hf3 s2
        · exfalso
          have hprod' : (p : Int) ^ k ∣ f1 * (f2 * (f3 * (f4 * 1))) := by
            have : f1 * (f2 * (f3 * (f4 * 1))) = f1 * f2 * f3 * f4 := by grind
            rw [this]; exact hprod
          have s1 := int_prime_pow_dvd_of_not_dvd_left hp hf1 hprod'
          have s2 := int_prime_pow_dvd_of_not_dvd_left hp hf2 s1
          have s3 := int_prime_pow_dvd_of_not_dvd_left hp hf3 s2
          have s4 := int_prime_pow_dvd_of_not_dvd_left hp hf4 s3
          -- p^k ∣ 1 with k ≥ 1 and p ≥ 2 is impossible
          have hp1 : (p : Int) ∣ 1 := by
            obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
            rw [ht] at s4
            exact Int.dvd_trans ⟨(p : Int) ^ t, by rw [Int.pow_succ]; grind⟩ s4
          have hn : p ∣ 1 := int_dvd_iff_natAbs.mp hp1
          have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hn
          have := hp.1; omega

/-! ## Section 2: Universal (u, v, w) Parametrization of ALL Euler Bricks & Perfect Cuboids -/

structure EulerBrick where
  a : Nat
  b : Nat
  c : Nat
  dab : Nat
  dac : Nat
  dbc : Nat
  ha : a > 0
  hb : b > 0
  hc : c > 0
  hab : a ^ 2 + b ^ 2 = dab ^ 2
  hac : a ^ 2 + c ^ 2 = dac ^ 2
  hbc : b ^ 2 + c ^ 2 = dbc ^ 2

structure PerfectCuboid extends EulerBrick where
  g : Nat
  hg : a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2

/-- **Universal Euler Brick Reduction to (u, v, w) (Module 23):**
    EVERY Euler brick (Saunderson OR non-Saunderson, with no exceptions) embeds
    constructively into the (u, v, w) parametrization via
      u = d_bc + b,  v = d_ac + a,  w = 2*c,
    with exact scaling factor `s = 8*u*v > 0`. -/
theorem universal_euler_brick_to_uvw (E : EulerBrick) :
    let u : Int := E.dbc + E.b
    let v : Int := E.dac + E.a
    let w : Int := 2 * E.c
    let s : Int := 8 * u * v
    u > 0 ∧ v > 0 ∧ w > 0 ∧ s > 0 ∧
    u * (4 * v ^ 2 - w ^ 2) = s * E.a ∧
    v * (4 * u ^ 2 - w ^ 2) = s * E.b ∧
    4 * u * v * w = s * E.c ∧
    (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) - 16 * u ^ 2 * v ^ 2 * w ^ 2 = (s * E.dab) ^ 2 := by
  intro u v w s
  have h1 : (E.a : Int) ^ 2 + (E.b : Int) ^ 2 = (E.dab : Int) ^ 2 := by exact_mod_cast E.hab
  have h2 : (E.a : Int) ^ 2 + (E.c : Int) ^ 2 = (E.dac : Int) ^ 2 := by exact_mod_cast E.hac
  have h3 : (E.b : Int) ^ 2 + (E.c : Int) ^ 2 = (E.dbc : Int) ^ 2 := by exact_mod_cast E.hbc
  have ha : (E.a : Int) > 0 := by have := E.ha; omega
  have hb : (E.b : Int) > 0 := by have := E.hb; omega
  have hc : (E.c : Int) > 0 := by have := E.hc; omega
  have hu : u > 0 := by omega
  have hv : v > 0 := by omega
  have hw : w > 0 := by omega
  have hs : s > 0 := by
    have huv : u * v > 0 := Int.mul_pos hu hv
    have hs8 : s = 8 * (u * v) := by dsimp [s]; grind
    omega
  refine ⟨hu, hv, hw, hs, ?_, ?_, ?_, ?_⟩
  · have h4v : 4 * v ^ 2 - w ^ 2 = 8 * (E.a : Int) * v := by
      dsimp [v, w]; grind
    rw [h4v]; dsimp [s]; grind
  · have h4u : 4 * u ^ 2 - w ^ 2 = 8 * (E.b : Int) * u := by
      dsimp [u, w]; grind
    rw [h4u]; dsimp [s]; grind
  · dsimp [w, s]; grind
  · have ha_eq : u * (4 * v ^ 2 - w ^ 2) = s * E.a := by
      have h4v : 4 * v ^ 2 - w ^ 2 = 8 * (E.a : Int) * v := by dsimp [v, w]; grind
      rw [h4v]; dsimp [s]; grind
    have hb_eq : v * (4 * u ^ 2 - w ^ 2) = s * E.b := by
      have h4u : 4 * u ^ 2 - w ^ 2 = 8 * (E.b : Int) * u := by dsimp [u, w]; grind
      rw [h4u]; dsimp [s]; grind
    have hpoly : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) - 16 * u ^ 2 * v ^ 2 * w ^ 2 =
        (u * (4 * v ^ 2 - w ^ 2)) ^ 2 + (v * (4 * u ^ 2 - w ^ 2)) ^ 2 := by grind
    rw [hpoly, ha_eq, hb_eq]
    have : (s * E.a) ^ 2 + (s * E.b) ^ 2 = s ^ 2 * ((E.a : Int) ^ 2 + (E.b : Int) ^ 2) := by grind
    rw [this, h1]; grind

/-- **Universal Perfect Cuboid Reduction to (u, v, w) (Module 23):**
    EVERY perfect cuboid satisfies the coupled polynomial system in (u, v, w):
      (u^2 + v^2) * (w^4 + 16*u^2*v^2) = (s*g)^2
      (u^2 + v^2) * (w^4 + 16*u^2*v^2) - 16*u^2*v^2*w^2 = (s*d_ab)^2. -/
theorem universal_perfect_cuboid_to_uvw (P : PerfectCuboid) :
    let u : Int := P.dbc + P.b
    let v : Int := P.dac + P.a
    let w : Int := 2 * P.c
    let s : Int := 8 * u * v
    (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = (s * P.g) ^ 2 ∧
    (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) - 16 * u ^ 2 * v ^ 2 * w ^ 2 = (s * P.dab) ^ 2 := by
  intro u v w s
  have hE := universal_euler_brick_to_uvw P.toEulerBrick
  rcases hE with ⟨_, _, _, _, ha_eq, hb_eq, hc_eq, hdab_eq⟩
  have hg_int : (P.a : Int) ^ 2 + (P.b : Int) ^ 2 + (P.c : Int) ^ 2 = (P.g : Int) ^ 2 := by
    exact_mod_cast P.hg
  refine ⟨?_, hdab_eq⟩
  have hpoly : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) =
      (u * (4 * v ^ 2 - w ^ 2)) ^ 2 + (v * (4 * u ^ 2 - w ^ 2)) ^ 2 + (4 * u * v * w) ^ 2 := by
    grind
  rw [hpoly, ha_eq, hb_eq, hc_eq]
  have : (s * P.a) ^ 2 + (s * P.b) ^ 2 + (s * P.c) ^ 2 =
      s ^ 2 * ((P.a : Int) ^ 2 + (P.b : Int) ^ 2 + (P.c : Int) ^ 2) := by grind
  rw [this, hg_int]; grind

/-- Formal verification that the classic non-Saunderson Euler brick (44, 117, 240)
    arises directly in the free-(u, v, w) parametrization at (u, v, w) = (2, 1, 22),
    with u^2 + v^2 = 5 ≠ 22^2. -/
theorem euler_brick_44_117_240_in_uvw :
    let u : Int := 2
    let v : Int := 1
    let w : Int := 22
    u * (4 * v ^ 2 - w ^ 2) = -(4 * 240) ∧
    v * (4 * u ^ 2 - w ^ 2) = -(4 * 117) ∧
    4 * u * v * w = 4 * 44 ∧
    u ^ 2 + v ^ 2 ≠ w ^ 2 ∧
    44 ^ 2 + 117 ^ 2 = 125 ^ 2 ∧
    44 ^ 2 + 240 ^ 2 = 244 ^ 2 ∧
    117 ^ 2 + 240 ^ 2 = 267 ^ 2 := by
  decide

/-! ## Section 3: Unconditional Fourth-Power Exclusions (No Integer G Required!) -/

-- Fast square-lookup table and homogeneous (1, y, z) checker over F_p
def sqSet (p : Nat) : List Nat :=
  (List.range (p / 2 + 1)).map (fun i => (i * i) % p)

def checkInv (p : Nat) : Bool :=
  (List.range p).all fun r =>
    r == 0 || (List.range p).any (fun inv => (r * inv) % p == 1)

def checkNoSumFourthZero (p : Nat) : Bool :=
  let sqs := sqSet p
  let isSq (x : Nat) : Bool := sqs.contains (x % p)
  sqs.all fun y =>
    sqs.all fun z =>
      !(isSq (1 + y) && isSq (1 + z) && isSq (y + z) && isSq (1 + y + z) &&
        ((1 + y * y + z * z) % p == 0))

theorem sq_mem_sqSet {p : Nat} (hp : p > 0) (x : Nat) : (x * x) % p ∈ sqSet p := by
  unfold sqSet
  have hlt : x % p < p := Nat.mod_lt x hp
  by_cases hhalf : x % p ≤ p / 2
  · apply List.mem_map.mpr
    refine ⟨x % p, List.mem_range.mpr (by omega), ?_⟩
    rw [← Nat.mul_mod]
  · apply List.mem_map.mpr
    refine ⟨p - x % p, List.mem_range.mpr (by omega), ?_⟩
    let r := x % p
    have hsub : (p - r) + r = p := Nat.sub_add_cancel (by omega)
    have hid : (p - r) * (p - r) + p * (2 * r) = p * p + r * r := by grind
    have h1 : ((p - r) * (p - r)) % p = ((p - r) * (p - r) + p * (2 * r)) % p := by
      rw [Nat.add_mul_mod_self_left]
    have h2 : (p * p + r * r) % p = (r * r) % p := by
      rw [Nat.mul_add_mod]
    rw [h1, hid, h2]
    exact (Nat.mul_mod x x p).symm

theorem has_inv_of_checkInv {p r : Nat} (hchk : checkInv p = true) (hr : r < p) (hr0 : r ≠ 0) :
    ∃ inv : Nat, (r * inv) % p = 1 := by
  have hall := List.all_eq_true.mp hchk r (List.mem_range.mpr hr)
  have hr_ne : (r == 0) = false := by simp [hr0]
  rw [hr_ne, Bool.false_or] at hall
  rcases List.any_eq_true.mp hall with ⟨inv, _, hinv⟩
  exact ⟨inv, by simpa using hinv⟩

theorem sum_fourth_ne_zero_of_a_nonzero {p a b c dab dac dbc g : Nat}
    (hp : p > 0)
    (hinv_chk : checkInv p = true)
    (hno4_chk : checkNoSumFourthZero p = true)
    (ha0 : a % p ≠ 0)
    (hab : a ^ 2 + b ^ 2 = dab ^ 2)
    (hac : a ^ 2 + c ^ 2 = dac ^ 2)
    (hbc : b ^ 2 + c ^ 2 = dbc ^ 2)
    (hg : a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2) :
    (a ^ 4 + b ^ 4 + c ^ 4) % p ≠ 0 := by
  intro hzero
  rcases has_inv_of_checkInv hinv_chk (Nat.mod_lt a hp) ha0 with ⟨inv, hinv⟩
  have hainv : (a * inv) % p = 1 := by
    calc (a * inv) % p = ((a % p) * (inv % p)) % p := Nat.mul_mod a inv p
      _ = (((a % p) % p) * (inv % p)) % p := by rw [Nat.mod_mod]
      _ = ((a % p) * inv) % p := (Nat.mul_mod (a % p) inv p).symm
      _ = 1 := hinv
  let a' := a * inv
  let b' := b * inv
  let c' := c * inv
  let dab' := dab * inv
  let dac' := dac * inv
  let dbc' := dbc * inv
  let g' := g * inv
  have ha'1 : (a' * a') % p = 1 % p := by
    rw [Nat.mul_mod, hainv, Nat.mul_one]
  let y := (b' * b') % p
  let z := (c' * c') % p
  have hy_mem : y ∈ sqSet p := sq_mem_sqSet hp b'
  have hz_mem : z ∈ sqSet p := sq_mem_sqSet hp c'
  have hstep := List.all_eq_true.mp hno4_chk y hy_mem
  have hstep := List.all_eq_true.mp hstep z hz_mem
  have isSq_of_eq : ∀ s t : Nat, s % p = (t * t) % p → s % p ∈ sqSet p := by
    intro s t heq
    rw [heq]
    exact sq_mem_sqSet hp t
  have h_1y : (1 + y) % p = (dab' * dab') % p := by
    have hmul : a' * a' + b' * b' = dab' * dab' := by
      have h1 : a * a + b * b = dab * dab := by simpa [Nat.pow_two] using hab
      dsimp [a', b', dab']; grind
    rw [← hmul, Nat.add_mod (a' * a'), ha'1]
    simp [y, Nat.add_mod]
  have h_1z : (1 + z) % p = (dac' * dac') % p := by
    have hmul : a' * a' + c' * c' = dac' * dac' := by
      have h1 : a * a + c * c = dac * dac := by simpa [Nat.pow_two] using hac
      dsimp [a', c', dac']; grind
    rw [← hmul, Nat.add_mod (a' * a'), ha'1]
    simp [z, Nat.add_mod]
  have h_yz : (y + z) % p = (dbc' * dbc') % p := by
    have hmul : b' * b' + c' * c' = dbc' * dbc' := by
      have h1 : b * b + c * c = dbc * dbc := by simpa [Nat.pow_two] using hbc
      dsimp [b', c', dbc']; grind
    rw [← hmul]
    simp [y, z, Nat.add_mod]
  have h_1yz : (1 + y + z) % p = (g' * g') % p := by
    have hmul : a' * a' + b' * b' + c' * c' = g' * g' := by
      have h1 : a * a + b * b + c * c = g * g := by simpa [Nat.pow_two] using hg
      dsimp [a', b', c', g']; grind
    rw [← hmul, Nat.add_mod (a' * a' + b' * b'), Nat.add_mod (a' * a'), ha'1]
    simp [y, z, Nat.add_mod]
  have h_fourth : (1 + y * y + z * z) % p = 0 := by
    have hmul4 : a' ^ 4 + b' ^ 4 + c' ^ 4 = (a ^ 4 + b ^ 4 + c ^ 4) * inv ^ 4 := by
      dsimp [a', b', c']; simp [Nat.pow_succ]; grind
    have h4zero : (a' ^ 4 + b' ^ 4 + c' ^ 4) % p = 0 := by
      rw [hmul4, Nat.mul_mod, hzero, Nat.zero_mul, Nat.zero_mod]
    have ha'4 : (a' ^ 4) % p = 1 % p := by
      have : a' ^ 4 = (a' * a') * (a' * a') := by simp [Nat.pow_succ]; grind
      rw [this, Nat.mul_mod, ha'1, ← Nat.mul_mod, Nat.one_mul]
    have hb'4 : (b' ^ 4) % p = (y * y) % p := by
      have : b' ^ 4 = (b' * b') * (b' * b') := by simp [Nat.pow_succ]; grind
      rw [this, Nat.mul_mod]
    have hc'4 : (c' ^ 4) % p = (z * z) % p := by
      have : c' ^ 4 = (c' * c') * (c' * c') := by simp [Nat.pow_succ]; grind
      rw [this, Nat.mul_mod]
    have hrew : (1 + y * y + z * z) % p = (a' ^ 4 + b' ^ 4 + c' ^ 4) % p := by
      rw [Nat.add_mod (a' ^ 4 + b' ^ 4), Nat.add_mod (a' ^ 4), ha'4, hb'4, hc'4]
      simp [Nat.add_mod]
    rw [hrew, h4zero]
  have s1 := isSq_of_eq (1 + y) dab' h_1y
  have s2 := isSq_of_eq (1 + z) dac' h_1z
  have s3 := isSq_of_eq (y + z) dbc' h_yz
  have s4 := isSq_of_eq (1 + y + z) g' h_1yz
  simp [h_fourth, s1, s2, s3, s4] at hstep

/-- Generic unconditional exclusion: if `p` passes `checkInv p` and `checkNoSumFourthZero p`,
    then `p ∤ (a^4 + b^4 + c^4)` for EVERY primitive perfect cuboid (without assuming integer G). -/
theorem unconditional_not_dvd_sum_fourth {p a b c dab dac dbc g : Nat}
    (hp : p > 0)
    (hinv_chk : checkInv p = true)
    (hno4_chk : checkNoSumFourthZero p = true)
    (hprim : a % p ≠ 0 ∨ b % p ≠ 0 ∨ c % p ≠ 0)
    (hab : a ^ 2 + b ^ 2 = dab ^ 2)
    (hac : a ^ 2 + c ^ 2 = dac ^ 2)
    (hbc : b ^ 2 + c ^ 2 = dbc ^ 2)
    (hg : a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2) :
    (a ^ 4 + b ^ 4 + c ^ 4) % p ≠ 0 := by
  rcases hprim with ha0 | hb0 | hc0
  · exact sum_fourth_ne_zero_of_a_nonzero hp hinv_chk hno4_chk ha0 hab hac hbc hg
  · have h := sum_fourth_ne_zero_of_a_nonzero hp hinv_chk hno4_chk hb0
      (by omega : b ^ 2 + a ^ 2 = dab ^ 2) hbc hac (by omega : b ^ 2 + a ^ 2 + c ^ 2 = g ^ 2)
    have heq : b ^ 4 + a ^ 4 + c ^ 4 = a ^ 4 + b ^ 4 + c ^ 4 := by omega
    rw [heq] at h; exact h
  · have h := sum_fourth_ne_zero_of_a_nonzero hp hinv_chk hno4_chk hc0
      (by omega : c ^ 2 + b ^ 2 = dbc ^ 2) (by omega : c ^ 2 + a ^ 2 = dac ^ 2)
      (by omega : b ^ 2 + a ^ 2 = dab ^ 2) (by omega : c ^ 2 + b ^ 2 + a ^ 2 = g ^ 2)
    have heq : c ^ 4 + b ^ 4 + a ^ 4 = a ^ 4 + b ^ 4 + c ^ 4 := by omega
    rw [heq] at h; exact h

-- Pure kernel `decide` certificates for ALL NINE unconditional inert primes p ∈ {3,5,11,19,29,43,53,59,67}:
theorem cert_inv_3  : checkInv 3  = true := by decide
theorem cert_inv_5  : checkInv 5  = true := by decide
theorem cert_inv_11 : checkInv 11 = true := by decide
theorem cert_inv_19 : checkInv 19 = true := by decide
theorem cert_inv_29 : checkInv 29 = true := by decide
theorem cert_inv_43 : checkInv 43 = true := by decide
theorem cert_inv_53 : checkInv 53 = true := by decide
theorem cert_inv_59 : checkInv 59 = true := by decide
theorem cert_inv_67 : checkInv 67 = true := by decide

theorem cert_no4_3  : checkNoSumFourthZero 3  = true := by decide
theorem cert_no4_5  : checkNoSumFourthZero 5  = true := by decide
theorem cert_no4_11 : checkNoSumFourthZero 11 = true := by decide
theorem cert_no4_19 : checkNoSumFourthZero 19 = true := by decide
theorem cert_no4_29 : checkNoSumFourthZero 29 = true := by decide
theorem cert_no4_43 : checkNoSumFourthZero 43 = true := by decide
theorem cert_no4_53 : checkNoSumFourthZero 53 = true := by decide
theorem cert_no4_59 : checkNoSumFourthZero 59 = true := by decide
theorem cert_no4_67 : checkNoSumFourthZero 67 = true := by decide

/-- **Unconditional Fourth-Power Prime Exclusion Bundle (Module 23):**
    For EVERY primitive perfect cuboid (WITHOUT assuming integer dual diagonal G),
    none of p ∈ {3, 5, 11, 19, 29, 43, 53, 59, 67} can divide `a^4 + b^4 + c^4`. -/
theorem unconditional_exclusions_bundle (P : PerfectCuboid)
    (hprim : ∀ p, p ∈ [3, 5, 11, 19, 29, 43, 53, 59, 67] →
      P.a % p ≠ 0 ∨ P.b % p ≠ 0 ∨ P.c % p ≠ 0) :
    (P.a ^ 4 + P.b ^ 4 + P.c ^ 4) % 3  ≠ 0 ∧
    (P.a ^ 4 + P.b ^ 4 + P.c ^ 4) % 5  ≠ 0 ∧
    (P.a ^ 4 + P.b ^ 4 + P.c ^ 4) % 11 ≠ 0 ∧
    (P.a ^ 4 + P.b ^ 4 + P.c ^ 4) % 19 ≠ 0 ∧
    (P.a ^ 4 + P.b ^ 4 + P.c ^ 4) % 29 ≠ 0 ∧
    (P.a ^ 4 + P.b ^ 4 + P.c ^ 4) % 43 ≠ 0 ∧
    (P.a ^ 4 + P.b ^ 4 + P.c ^ 4) % 53 ≠ 0 ∧
    (P.a ^ 4 + P.b ^ 4 + P.c ^ 4) % 59 ≠ 0 ∧
    (P.a ^ 4 + P.b ^ 4 + P.c ^ 4) % 67 ≠ 0 := by
  refine ⟨
    unconditional_not_dvd_sum_fourth (by omega) cert_inv_3  cert_no4_3  (hprim 3  (by decide)) P.hab P.hac P.hbc P.hg,
    unconditional_not_dvd_sum_fourth (by omega) cert_inv_5  cert_no4_5  (hprim 5  (by decide)) P.hab P.hac P.hbc P.hg,
    unconditional_not_dvd_sum_fourth (by omega) cert_inv_11 cert_no4_11 (hprim 11 (by decide)) P.hab P.hac P.hbc P.hg,
    unconditional_not_dvd_sum_fourth (by omega) cert_inv_19 cert_no4_19 (hprim 19 (by decide)) P.hab P.hac P.hbc P.hg,
    unconditional_not_dvd_sum_fourth (by omega) cert_inv_29 cert_no4_29 (hprim 29 (by decide)) P.hab P.hac P.hbc P.hg,
    unconditional_not_dvd_sum_fourth (by omega) cert_inv_43 cert_no4_43 (hprim 43 (by decide)) P.hab P.hac P.hbc P.hg,
    unconditional_not_dvd_sum_fourth (by omega) cert_inv_53 cert_no4_53 (hprim 53 (by decide)) P.hab P.hac P.hbc P.hg,
    unconditional_not_dvd_sum_fourth (by omega) cert_inv_59 cert_no4_59 (hprim 59 (by decide)) P.hab P.hac P.hbc P.hg,
    unconditional_not_dvd_sum_fourth (by omega) cert_inv_67 cert_no4_67 (hprim 67 (by decide)) P.hab P.hac P.hbc P.hg⟩

/-- **Sharp Boundary of the Z[√2] Inert-Prime Barrier (p = 83 ≡ 3 mod 8):**
    Without assuming an integer dual diagonal G, the inert prime p = 83 CAN divide
    `a^4 + b^4 + c^4` while `83 ∤ g`, witnessed locally by `(a,b,c) = (1,5,29) mod 83`,
    where `S2 = a^2b^2 + a^2c^2 + b^2c^2 ≡ 62 (mod 83)` is a quadratic nonresidue. -/
theorem inert_83_local_counterexample :
    let a := 1; let b := 5; let c := 29
    let dab := 21; let dac := 26; let dbc := 6; let g := 28
    (a ^ 2 + b ^ 2) % 83 = (dab ^ 2) % 83 ∧
    (a ^ 2 + c ^ 2) % 83 = (dac ^ 2) % 83 ∧
    (b ^ 2 + c ^ 2) % 83 = (dbc ^ 2) % 83 ∧
    (a ^ 2 + b ^ 2 + c ^ 2) % 83 = (g ^ 2) % 83 ∧
    (a ^ 4 + b ^ 4 + c ^ 4) % 83 = 0 ∧
    g % 83 ≠ 0 ∧
    ((List.range 83).all fun G => (G * G) % 83 != (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) % 83) = true := by
  decide

#print axioms sniper_bridge_identity
#print axioms sniper_prime_power_split
#print axioms universal_euler_brick_to_uvw
#print axioms universal_perfect_cuboid_to_uvw
#print axioms euler_brick_44_117_240_in_uvw
#print axioms unconditional_exclusions_bundle
#print axioms inert_83_local_counterexample

end Module23
