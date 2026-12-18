/-
  Module 24: Elliptic Fibration of the Van Luijk Surface for General d > 1,
  Gaussian Integer Ring Z[i], Fermat p ≡ 1 (mod 4) Barrier, Exact 2-Adic
  Even-d Barrier, and Complete Fermat Descent Closure of the d = 2 (u = v) Fiber.
  Pure-core Lean 4 v4.37.0 (no Mathlib, no sorry, no axiom, no native_decide).

  Main theorems:
  1. `van_luijk_coupled_elliptic_fibration`:
       Every solution to the universal (u, v, w) perfect-cuboid system maps to a
       synchronized pair of points on the coupled elliptic fibers over X = S*w^2:
         E1(u,v): Y1^2 = X*(X^2 + (4*S*u*v)^2)
         E2(u,v): Y2^2 = X*(X^2 - 16*u^2*v^2*X + (4*S*u*v)^2)
       with Pythagorean coupling Y1^2 - Y2^2 = (4*u*v*X)^2.
  2. `van_luijk_degenerate_sections_and_doubling`:
       Explicit universal sections at w = 2u and w = 2v on both E1 and E2,
       satisfying X(Pu) * X(Pv) = B^2 (2-torsion shift) and doubling numerator
       (X(Pu)^2 - B^2) = 2 * Y1(Pu) * (u^2 - v^2), showing Pu is 4-torsion iff u = v.
  3. `ZGauss.norm_mul` & `van_luijk_gaussian_norm_factorization`:
       Formalization of Z[i] with multiplicative norm N(a + bi) = a^2 + b^2,
       yielding (u^2 + v^2)(w^4 + 16*u^2*v^2) = N((u + iv)*(w^2 + 4iuv)).
  4. `fermat_little_prime` & `odd_prime_dvd_sum_sq_mod4`:
       Pure-core proof of Fermat's Little Theorem (via binomial coefficients) and
       the global Fermat barrier: for coprime u, v, NO prime p ≡ 3 (mod 4) can
       divide u^2 + v^2; hence EVERY odd prime dividing d = gcd(u^2+v^2, w^4+16u^2v^2)
       MUST satisfy p ≡ 1 (mod 4).
  5. `even_d_forces_v2_w_eq_1`:
       Exact 2-adic barrier for even d (u, v both odd): any solution to
       (u^2 + v^2)*(w^4 + 16*u^2*v^2) = G^2 with w > 0 MUST satisfy w ≡ 2 (mod 4).
       Formally certifies the 2x even-d Sniper pruning in cpp/sniper_v25.cpp!
  6. `quartic_6_no_nontrivial_solution`, `fermat_x4_y4_eq_2z2`, and
     `fiber_d2_no_nondegenerate_cuboid`:
       Complete Fermat infinite descent closing the ENTIRE d = 2 fiber (u = v > 0):
       w^4 + (2u)^4 = 2*Y^2 implies w = 2u (degenerate a = b = 0).
-/

namespace Module24

/-! ## Section 1: Coupled Elliptic Fibration of the Van Luijk Surface -/

/-- **Coupled Elliptic Fibration Theorem (Module 24):**
    Every integer solution `(u, v, w, G, D)` to the universal Module 23 system
      (u^2 + v^2) * (w^4 + 16*u^2*v^2) = G^2
      (u^2 + v^2) * (w^4 + 16*u^2*v^2) - 16*u^2*v^2*w^2 = D^2
    yields two synchronized rational/integer points `(X, Y1) ∈ E1(u,v)` and
    `(X, Y2) ∈ E2(u,v)` sharing the exact same x-coordinate `X = (u^2 + v^2)*w^2`. -/
theorem van_luijk_coupled_elliptic_fibration {u v w G D : Int}
    (hG : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = G ^ 2)
    (hD : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) - 16 * u ^ 2 * v ^ 2 * w ^ 2 = D ^ 2) :
    let S : Int := u ^ 2 + v ^ 2
    let B : Int := 4 * S * u * v
    let X : Int := S * w ^ 2
    let Y1 : Int := S * w * G
    let Y2 : Int := S * w * D
    Y1 ^ 2 = X * (X ^ 2 + B ^ 2) ∧
    Y2 ^ 2 = X * (X ^ 2 - 16 * u ^ 2 * v ^ 2 * X + B ^ 2) ∧
    Y1 ^ 2 - Y2 ^ 2 = (4 * u * v * X) ^ 2 := by
  intro S B X Y1 Y2
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Y1 ^ 2 = S ^ 2 * w ^ 2 * G ^ 2 := by dsimp [Y1]; grind
    rw [h1, ← hG]
    dsimp [S, B, X]; grind
  · have h2 : Y2 ^ 2 = S ^ 2 * w ^ 2 * D ^ 2 := by dsimp [Y2]; grind
    rw [h2, ← hD]
    dsimp [S, B, X]; grind
  · have h1 : Y1 ^ 2 = S ^ 2 * w ^ 2 * G ^ 2 := by dsimp [Y1]; grind
    have h2 : Y2 ^ 2 = S ^ 2 * w ^ 2 * D ^ 2 := by dsimp [Y2]; grind
    rw [h1, h2, ← hG, ← hD]
    dsimp [S, X]; grind

/-- **Universal Degenerate Sections & Doubling Formula on E1(u,v) / E2(u,v):**
    Both fibers carry universal sections at `w = 2u` (`Xu = 4*S*u^2`) and `w = 2v`
    (`Xv = 4*S*v^2`), corresponding to degenerate cuboids `b = 0` and `a = 0`.
    They satisfy `Xu * Xv = B^2` (2-torsion shift on E1) and exact doubling numerator
    `Xu^2 - B^2 = 2 * Y1(Pu) * (u^2 - v^2)`, so `2*Pu = (0,0)` iff `u^2 = v^2` (d = 2). -/
theorem van_luijk_degenerate_sections_and_doubling (u v : Int) :
    let S : Int := u ^ 2 + v ^ 2
    let B : Int := 4 * S * u * v
    let Xu : Int := 4 * S * u ^ 2
    let Xv : Int := 4 * S * v ^ 2
    let Y1u : Int := 8 * S ^ 2 * u ^ 2
    let Y1v : Int := 8 * S ^ 2 * v ^ 2
    let Y2u : Int := 8 * S * u ^ 2 * (u ^ 2 - v ^ 2)
    let Y2v : Int := 8 * S * v ^ 2 * (u ^ 2 - v ^ 2)
    Y1u ^ 2 = Xu * (Xu ^ 2 + B ^ 2) ∧
    Y1v ^ 2 = Xv * (Xv ^ 2 + B ^ 2) ∧
    Y2u ^ 2 = Xu * (Xu ^ 2 - 16 * u ^ 2 * v ^ 2 * Xu + B ^ 2) ∧
    Y2v ^ 2 = Xv * (Xv ^ 2 - 16 * u ^ 2 * v ^ 2 * Xv + B ^ 2) ∧
    Xu * Xv = B ^ 2 ∧
    Xu ^ 2 - B ^ 2 = 2 * Y1u * (u ^ 2 - v ^ 2) := by
  intro S B Xu Xv Y1u Y1v Y2u Y2v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [S, B, Xu, Xv, Y1u, Y1v, Y2u, Y2v] <;> grind

/-! ## Section 2: Gaussian Integer Ring Z[i] & Norm Factorization -/

structure ZGauss where
  re : Int
  im : Int

namespace ZGauss

def mul (a b : ZGauss) : ZGauss :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

def conj (a : ZGauss) : ZGauss :=
  ⟨a.re, -a.im⟩

def norm (a : ZGauss) : Int :=
  a.re ^ 2 + a.im ^ 2

theorem norm_mul (a b : ZGauss) : norm (mul a b) = norm a * norm b := by
  unfold norm mul; grind

theorem norm_conj (a : ZGauss) : norm (conj a) = norm a := by
  unfold norm conj; grind

end ZGauss

/-- **Gaussian Norm Factorization of the Van Luijk Space Diagonal Equation:**
    `(u^2 + v^2) * (w^4 + 16*u^2*v^2) = N((u + i*v) * (w^2 + 4*i*u*v))`
    explicitly yields `a^2 + d_bc^2 = (u*(w^2 - 4*v^2))^2 + (v*(w^2 + 4*u^2))^2`. -/
theorem van_luijk_gaussian_norm_factorization (u v w : Int) :
    let α : ZGauss := ⟨u, v⟩
    let β : ZGauss := ⟨w ^ 2, 4 * u * v⟩
    ZGauss.norm α = u ^ 2 + v ^ 2 ∧
    ZGauss.norm β = w ^ 4 + 16 * u ^ 2 * v ^ 2 ∧
    ZGauss.norm (ZGauss.mul α β) = (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) ∧
    (u * (w ^ 2 - 4 * v ^ 2)) ^ 2 + (v * (w ^ 2 + 4 * u ^ 2)) ^ 2 =
      (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) := by
  intro α β
  refine ⟨rfl,
          by unfold ZGauss.norm; dsimp [β]; grind,
          ?_, by grind⟩
  rw [ZGauss.norm_mul]
  unfold ZGauss.norm; dsimp [α, β]; grind

/-! ## Section 3: Pure-Core Fermat's Little Theorem & p ≡ 1 (mod 4) Global Barrier on d -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem coprime_dvd_of_dvd_mul_left {p a b : Nat} (hcop : Nat.gcd p a = 1) (hdvd : p ∣ a * b) :
    p ∣ b := by
  have h1 : Nat.gcd (p * b) (a * b) = Nat.gcd p a * b := Nat.gcd_mul_right p b a
  rw [hcop, Nat.one_mul] at h1
  have h3 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right p b) hdvd
  rw [h1] at h3
  exact h3

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
  · exact Or.inr (coprime_dvd_of_dvd_mul_left h1 hdvd)
  · left; rw [← hp']; exact Nat.gcd_dvd_right p a

theorem prime_dvd_of_dvd_sq {p a : Nat} (hp : IsPrime p) (h : p ∣ a * a) : p ∣ a := by
  rcases prime_dvd_mul hp h with h1 | h1 <;> exact h1

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold choose
    have hgt : ∀ m k, m < k → choose m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ k => rfl
      | succ m ihm =>
        intro k hk
        cases k with
        | zero => omega
        | succ k => unfold choose; rw [ihm k (by omega), ihm (k + 1) (by omega)]
    rw [choose_self n, hgt n (n + 1) (by omega)]

theorem choose_mul_fact : ∀ n k : Nat, k ≤ n →
    choose n k * (fact k * fact (n - k)) = fact n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp [choose, fact]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        rw [choose_self, Nat.sub_self]
        simp [fact]
      · have hk_le : k ≤ n := by omega
        have hk1_le : k + 1 ≤ n := by omega
        have h1 := ih k hk_le
        have h2 := ih (k + 1) hk1_le
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub2]
        unfold choose
        have hf1 : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
          rw [hsub]; rfl
        have hf2 : fact (k + 1) = (k + 1) * fact k := rfl
        have hfn : fact (n + 1) = (n + 1) * fact n := rfl
        rw [hfn]
        -- Expand (choose n k + choose n (k+1)) * ((k+1)*fact k * ((n-k)*fact(n-(k+1))))
        have t1 : choose n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          rw [hf2]
          have : choose n k * ((k + 1) * fact k * fact (n - k)) =
              (k + 1) * (choose n k * (fact k * fact (n - k))) := by grind
          rw [this, h1]
        have t2 : choose n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          rw [hf1]
          have : choose n (k + 1) * (fact (k + 1) * ((n - k) * fact (n - (k + 1)))) =
              (n - k) * (choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by grind
          rw [this, h2]
        rw [Nat.add_mul, t1, t2, ← Nat.add_mul]
        have : k + 1 + (n - k) = n + 1 := by omega
        rw [this]

theorem prime_not_dvd_fact {p : Nat} (hp : IsPrime p) : ∀ m : Nat, m < p → ¬ (p ∣ fact m) := by
  intro m
  induction m with
  | zero =>
    intro _ h
    unfold fact at h
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) h
    have hp2 := hp.1
    omega
  | succ m ihm =>
    intro hlt h
    unfold fact at h
    rcases prime_dvd_mul hp h with hm1 | hfm
    · have hle : p ≤ m + 1 := Nat.le_of_dvd (by omega) hm1
      omega
    · exact ihm (by omega) hfm

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  have hmul := choose_mul_fact p k (by omega)
  have hpf : p ∣ fact p := by
    cases p with
    | zero => have := hp.1; omega
    | succ q => unfold fact; exact Nat.dvd_mul_right (q + 1) (fact q)
  rw [← hmul] at hpf
  rcases prime_dvd_mul hp hpf with hc | hff
  · exact hc
  · exfalso
    rcases prime_dvd_mul hp hff with hfk | hfsub
    · exact prime_not_dvd_fact hp k hkp hfk
    · exact prime_not_dvd_fact hp (p - k) (by omega) hfsub

def sumBinom (a : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | n, k + 1 => sumBinom a n k + choose n k * a ^ k

theorem binom_expand (a : Nat) : ∀ n : Nat, (a + 1) ^ n = sumBinom a n (n + 1) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Prove helper: (a + 1) * sumBinom a n (k + 1) = sumBinom a (n + 1) (k + 1) + choose n k * a^(k+1)
    have hstep : ∀ k : Nat, k ≤ n →
        (a + 1) * sumBinom a n (k + 1) = sumBinom a (n + 1) (k + 1) + choose n k * a ^ (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [sumBinom, choose, Nat.pow_succ]; grind
      | succ k ihk =>
        intro hle
        have hprev := ihk (by omega)
        have h1 : sumBinom a n (k + 2) = sumBinom a n (k + 1) + choose n (k + 1) * a ^ (k + 1) := rfl
        have h2 : sumBinom a (n + 1) (k + 2) =
            sumBinom a (n + 1) (k + 1) + choose (n + 1) (k + 1) * a ^ (k + 1) := rfl
        have hch : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
        rw [h1, Nat.mul_add, hprev, h2, hch]
        have hp : a ^ (k + 2) = a ^ (k + 1) * a := Nat.pow_succ a (k + 1)
        rw [hp]; grind
    have hpow : (a + 1) ^ (n + 1) = (a + 1) * (a + 1) ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ih, hstep n (Nat.le_refl n)]
    have hlast : sumBinom a (n + 1) (n + 2) =
        sumBinom a (n + 1) (n + 1) + choose (n + 1) (n + 1) * a ^ (n + 1) := rfl
    rw [hlast, choose_self n, choose_self (n + 1)]

theorem dvd_sumBinom_middle {p a : Nat} (hp : IsPrime p) :
    ∀ k : Nat, 1 ≤ k → k ≤ p → (sumBinom a p k) % p = 1 % p := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ihk =>
    intro h1 hle
    cases k with
    | zero =>
      simp [sumBinom, choose]
    | succ m =>
      have hm0 : 0 < m + 1 := by omega
      have hmp : m + 1 < p := by omega
      have hdvd : p ∣ choose p (m + 1) := prime_dvd_choose hp hm0 hmp
      have hprev := ihk (by omega) (by omega)
      have hdef : sumBinom a p (m + 2) = sumBinom a p (m + 1) + choose p (m + 1) * a ^ (m + 1) := rfl
      rw [hdef, Nat.add_mod, hprev]
      obtain ⟨q, hq⟩ := hdvd
      have hz : (choose p (m + 1) * a ^ (m + 1)) % p = 0 := by
        rw [hq, Nat.mul_assoc, Nat.mul_mod_right]
      rw [hz, Nat.add_zero, Nat.mod_mod]

/-- **Fermat's Little Theorem (Pure-Core Lean 4):**
    For every prime `p` and natural number `a`, `a^p ≡ a (mod p)`. -/
theorem fermat_little_prime {p : Nat} (hp : IsPrime p) : ∀ a : Nat, (a ^ p) % p = a % p := by
  intro a
  induction a with
  | zero =>
    have hp0 : p ≠ 0 := by have := hp.1; omega
    rw [Nat.zero_pow (by omega)]
  | succ a iha =>
    rw [binom_expand a p]
    have hlast : sumBinom a p (p + 1) = sumBinom a p p + choose p p * a ^ p := rfl
    rw [hlast, choose_self p, Nat.one_mul, Nat.add_mod]
    have hmid := @dvd_sumBinom_middle p a hp p (by have := hp.1; omega) (Nat.le_refl p)
    rw [hmid, iha, ← Nat.add_mod, Nat.add_comm]

theorem int_odd_pow_sum_dvd (x y : Int) : ∀ m : Nat, (x + y) ∣ (x ^ (2 * m + 1) + y ^ (2 * m + 1)) := by
  intro m
  induction m with
  | zero => refine ⟨1, by grind⟩
  | succ m ihm =>
    obtain ⟨q, hq⟩ := ihm
    refine ⟨x ^ 2 * q - y ^ (2 * m + 1) * (x - y), ?_⟩
    have hexp : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by omega
    have hx : x ^ (2 * (m + 1) + 1) = x ^ 2 * x ^ (2 * m + 1) := by rw [hexp, Int.pow_add]
    have hy : y ^ (2 * (m + 1) + 1) = y ^ 2 * y ^ (2 * m + 1) := by rw [hexp, Int.pow_add]
    have hq' : x ^ (2 * m + 1) = (x + y) * q - y ^ (2 * m + 1) := by grind
    rw [hx, hy, hq']; grind

/-- **Global Fermat p ≡ 1 (mod 4) Barrier on d (Module 24):**
    For any prime `p ≡ 3 (mod 4)` and coprime natural numbers `(u, v)`,
    `p` NEVER divides `u^2 + v^2`.
    Consequently, EVERY odd prime divisor of `d = gcd(u^2 + v^2, w^4 + 16*u^2*v^2)`
    MUST satisfy `p ≡ 1 (mod 4)` (and therefore splits in Z[i]). -/
theorem prime_3mod4_not_dvd_sum_sq {p u v : Nat}
    (hp : IsPrime p) (hp3 : p % 4 = 3) (hcop : Nat.gcd u v = 1) :
    ¬ (p ∣ u ^ 2 + v ^ 2) := by
  intro hdvd
  have hpu : ¬ (p ∣ u) := by
    intro h1
    have hpu2 : p ∣ u ^ 2 := by rw [Nat.pow_two]; exact Nat.dvd_mul_right_of_dvd h1 u
    obtain ⟨q1, hq1⟩ := hdvd
    obtain ⟨q2, hq2⟩ := hpu2
    have hle : q2 ≤ q1 := by
      have : p * q2 ≤ p * q1 := by rw [← hq1, ← hq2]; omega
      exact Nat.le_of_mul_le_mul_left this (by have := hp.1; omega)
    have hpv2 : p ∣ v * v := ⟨q1 - q2, by
      have hv2 : v ^ 2 = v * v := Nat.pow_two v
      have : p * (q1 - q2) + p * q2 = p * q1 := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      rw [← hq1, ← hq2, hv2] at this; omega⟩
    have hpv : p ∣ v := prime_dvd_of_dvd_sq hp hpv2
    have hpg : p ∣ Nat.gcd u v := Nat.dvd_gcd h1 hpv
    rw [hcop] at hpg
    have := Nat.le_of_dvd (by omega) hpg
    have := hp.1; omega
  have hpv : ¬ (p ∣ v) := by
    intro h1
    have hpv2 : p ∣ v ^ 2 := by rw [Nat.pow_two]; exact Nat.dvd_mul_right_of_dvd h1 v
    obtain ⟨q1, hq1⟩ := hdvd
    obtain ⟨q2, hq2⟩ := hpv2
    have hle : q2 ≤ q1 := by
      have : p * q2 ≤ p * q1 := by rw [← hq1, ← hq2]; omega
      exact Nat.le_of_mul_le_mul_left this (by have := hp.1; omega)
    have hpu2 : p ∣ u * u := ⟨q1 - q2, by
      have hu2 : u ^ 2 = u * u := Nat.pow_two u
      have : p * (q1 - q2) + p * q2 = p * q1 := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      rw [← hq1, ← hq2, hu2] at this; omega⟩
    exact hpu (prime_dvd_of_dvd_sq hp hpu2)
  -- Write p = 4m + 3 => p - 1 = 2*(2m + 1)
  let m := p / 4
  have hpm : p = 4 * m + 3 := by omega
  have hexp : 2 * (2 * m + 1) = p - 1 := by omega
  -- By int_odd_pow_sum_dvd: (u^2 + v^2) ∣ ((u^2)^(2m+1) + (v^2)^(2m+1)) = u^(p-1) + v^(p-1)
  have hdvd_int : ((p : Int)) ∣ ((u : Int) ^ 2 + (v : Int) ^ 2) := by
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨(q : Int), by exact_mod_cast hq⟩
  have hsum_pow : ((p : Int)) ∣ ((u : Int) ^ (p - 1) + (v : Int) ^ (p - 1)) := by
    have h1 := Int.dvd_trans hdvd_int (int_odd_pow_sum_dvd ((u : Int) ^ 2) ((v : Int) ^ 2) m)
    have hu_eq : ((u : Int) ^ 2) ^ (2 * m + 1) = (u : Int) ^ (p - 1) := by
      rw [← Int.pow_mul, hexp]
    have hv_eq : ((v : Int) ^ 2) ^ (2 * m + 1) = (v : Int) ^ (p - 1) := by
      rw [← Int.pow_mul, hexp]
    rw [hu_eq, hv_eq] at h1
    exact h1
  -- Therefore p ∣ (u^(p-1) + v^(p-1)) in Nat via Int.natAbs
  have hsum_nat : p ∣ (u ^ (p - 1) + v ^ (p - 1)) := by
    obtain ⟨q, hq⟩ := hsum_pow
    refine ⟨q.natAbs, ?_⟩
    have hcast : (((u ^ (p - 1) + v ^ (p - 1) : Nat) : Int)) = (p : Int) * q := by
      rw [Int.natCast_add, Int.natCast_pow, Int.natCast_pow]
      exact hq
    have habs := congrArg Int.natAbs hcast
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at habs
    exact habs
  -- By Fermat's Little Theorem, u^(p-1) % p = 1 and v^(p-1) % p = 1
  have fermat_pow_sub1 : ∀ a : Nat, ¬ (p ∣ a) → (a ^ (p - 1)) % p = 1 := by
    intro a hpa
    have ha_pos : a > 0 := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · exact False.elim (hpa ⟨0, by simp⟩)
      · exact h
    have hpow_pos : a ^ (p - 1) ≥ 1 := Nat.one_le_pow (p - 1) a ha_pos
    have hflt : (a ^ p) % p = a % p := fermat_little_prime hp a
    have hmul_eq : a * a ^ (p - 1) = a ^ p := by
      have hp1 : (p - 1) + 1 = p := by have := hp.1; omega
      calc a * a ^ (p - 1) = a ^ (p - 1) * a := Nat.mul_comm a _
        _ = a ^ ((p - 1) + 1) := (Nat.pow_succ a (p - 1)).symm
        _ = a ^ p := by rw [hp1]
    have hdvd_diff : p ∣ a * (a ^ (p - 1) - 1) := by
      have h1 : a * (a ^ (p - 1) - 1) + a = a ^ p := by
        have hsub : a ^ (p - 1) - 1 + 1 = a ^ (p - 1) := Nat.sub_add_cancel hpow_pos
        calc a * (a ^ (p - 1) - 1) + a = a * (a ^ (p - 1) - 1 + 1) := by grind
          _ = a * a ^ (p - 1) := by rw [hsub]
          _ = a ^ p := hmul_eq
      have hmod0 : (a * (a ^ (p - 1) - 1)) % p = 0 := by
        have : (a * (a ^ (p - 1) - 1) + a) % p = a % p := by rw [h1, hflt]
        have hp_pos : p > 0 := by have := hp.1; omega
        have hdiv1 := Nat.div_add_mod (a * (a ^ (p - 1) - 1)) p
        have hdiv2 := Nat.div_add_mod a p
        have hlt1 : (a * (a ^ (p - 1) - 1)) % p < p := Nat.mod_lt _ hp_pos
        have hlt2 : a % p < p := Nat.mod_lt _ hp_pos
        have haddm : ((a * (a ^ (p - 1) - 1)) % p + a % p) % p = a % p := by
          rw [← Nat.add_mod]; exact this
        by_cases hsum_lt : (a * (a ^ (p - 1) - 1)) % p + a % p < p
        · rw [Nat.mod_eq_of_lt hsum_lt] at haddm; omega
        · have hsub_lt : (a * (a ^ (p - 1) - 1)) % p + a % p - p < p := by omega
          have hsplit : (a * (a ^ (p - 1) - 1)) % p + a % p =
              ((a * (a ^ (p - 1) - 1)) % p + a % p - p) + p := by omega
          rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at haddm
          omega
      exact Nat.dvd_of_mod_eq_zero hmod0
    rcases prime_dvd_mul hp hdvd_diff with ha | hsub1
    · exact False.elim (hpa ha)
    · obtain ⟨k, hk⟩ := hsub1
      have : a ^ (p - 1) = p * k + 1 := by omega
      rw [this, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by have := hp.1; omega)
  have hu1 : (u ^ (p - 1)) % p = 1 := fermat_pow_sub1 u hpu
  have hv1 : (v ^ (p - 1)) % p = 1 := fermat_pow_sub1 v hpv
  have hsum2 : (u ^ (p - 1) + v ^ (p - 1)) % p = 2 := by
    rw [Nat.add_mod, hu1, hv1]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨k, hk⟩ := hsum_nat
  have hsum0 : (u ^ (p - 1) + v ^ (p - 1)) % p = 0 := by
    rw [hk, Nat.mul_mod_right]
  omega

theorem odd_prime_dvd_sum_sq_mod4 {p u v : Nat}
    (hp : IsPrime p) (hp_odd : p ≠ 2) (hcop : Nat.gcd u v = 1) (hdvd : p ∣ u ^ 2 + v ^ 2) :
    p % 4 = 1 := by
  have hp_not_0 : p % 4 ≠ 0 := by
    intro h0
    have h2p : 2 ∣ p := ⟨2 * (p / 4), by omega⟩
    rcases hp.2 2 h2p with h | h <;> omega
  have hp_not_2 : p % 4 ≠ 2 := by
    intro h2
    have h2p : 2 ∣ p := ⟨2 * (p / 4) + 1, by omega⟩
    rcases hp.2 2 h2p with h | h <;> omega
  have hp_not_3 : p % 4 ≠ 3 := fun h3 => prime_3mod4_not_dvd_sum_sq hp h3 hcop hdvd
  omega

/-! ## Section 4: Exact 2-Adic Barrier for Even d (Certifying v2.5 Sniper Pruning) -/

/-- **Exact 2-Adic Even-d Barrier (Module 24):**
    If `u` and `v` are both odd (so `2 || (u^2 + v^2)`, i.e. `2 | d_sf`), then ANY
    solution to `(u^2 + v^2) * (w^4 + 16*u^2*v^2) = G^2` MUST satisfy `w % 4 = 2`
    (equivalently `v_2(w) = 1`: neither odd `w` nor `4 | w` can ever solve it).
    This certifies the exact 2x even-d pruning implemented in `cpp/sniper_v25.cpp`. -/
theorem even_d_forces_v2_w_eq_1 {u v w G : Nat}
    (hu_odd : u % 2 = 1) (hv_odd : v % 2 = 1)
    (heq : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = G ^ 2) :
    w % 4 = 2 := by
  have hS_mod4 : (u ^ 2 + v ^ 2) % 4 = 2 := by
    have hu4 : (u ^ 2) % 4 = 1 := by
      have : u = 2 * (u / 2) + 1 := by omega
      rw [this]; simp [Nat.pow_two]; grind
    have hv4 : (v ^ 2) % 4 = 1 := by
      have : v = 2 * (v / 2) + 1 := by omega
      rw [this]; simp [Nat.pow_two]; grind
    omega
  have sq_not_2_mod4 : ∀ x : Nat, (x ^ 2) % 4 ≠ 2 := by
    intro x
    have hm : (x ^ 2) % 4 = ((x % 4) * (x % 4)) % 4 := by
      rw [Nat.pow_two, Nat.mul_mod]
    have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] at hm <;> omega
  have hw_not_odd : w % 2 ≠ 1 := by
    intro hw1
    have hw4_odd : (w ^ 4 + 16 * u ^ 2 * v ^ 2) % 2 = 1 := by
      have : w = 2 * (w / 2) + 1 := by omega
      rw [this]; simp [Nat.pow_succ]; grind
    have hprod2 : ((u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2)) % 4 = 2 := by
      have hS2 : u ^ 2 + v ^ 2 = 4 * ((u ^ 2 + v ^ 2) / 4) + 2 := by omega
      have hQ2 : w ^ 4 + 16 * u ^ 2 * v ^ 2 = 2 * ((w ^ 4 + 16 * u ^ 2 * v ^ 2) / 2) + 1 := by omega
      rw [hS2, hQ2]; grind
    rw [heq] at hprod2
    exact sq_not_2_mod4 G hprod2
  have hw_not_4 : w % 4 ≠ 0 := by
    intro hw0
    let w1 := w / 4
    have hw_eq : w = 4 * w1 := by omega
    have huv_odd : (u ^ 2 * v ^ 2) % 2 = 1 := by
      have hu2 : u = 2 * (u / 2) + 1 := by omega
      have hv2 : v = 2 * (v / 2) + 1 := by omega
      rw [hu2, hv2]; simp [Nat.pow_two]; grind
    have hQ_fact : w ^ 4 + 16 * u ^ 2 * v ^ 2 = 16 * (16 * w1 ^ 4 + u ^ 2 * v ^ 2) := by
      rw [hw_eq]; simp [Nat.pow_succ]; grind
    have hG2_div16 : 16 ∣ G ^ 2 := by
      rw [← heq, hQ_fact]
      exact ⟨(u ^ 2 + v ^ 2) * (16 * w1 ^ 4 + u ^ 2 * v ^ 2), by grind⟩
    -- 16 ∣ G^2 implies 4 ∣ G
    have h4G : 4 ∣ G := by
      have hmod16 : (G ^ 2) % 16 = 0 := Nat.mod_eq_zero_of_dvd hG2_div16
      have hm : (G ^ 2) % 16 = ((G % 16) * (G % 16)) % 16 := by rw [Nat.pow_two, Nat.mul_mod]
      have hlt : G % 16 < 16 := Nat.mod_lt G (by omega)
      have hG4 : G % 4 = 0 := by
        have hchk : ((List.range 16).all fun r => !((r * r) % 16 == 0) || (r % 4 == 0)) = true := by decide
        have hr := List.all_eq_true.mp hchk (G % 16) (List.mem_range.mpr hlt)
        rw [hmod16] at hm
        have hrr : (G % 16 * (G % 16)) % 16 = 0 := hm.symm
        simp [hrr] at hr
        omega
      exact ⟨G / 4, by omega⟩
    obtain ⟨G1, hG1⟩ := h4G
    have hcancel : (u ^ 2 + v ^ 2) * (16 * w1 ^ 4 + u ^ 2 * v ^ 2) = G1 ^ 2 := by
      apply Nat.mul_left_cancel (show 16 > 0 by omega)
      have hL : 16 * ((u ^ 2 + v ^ 2) * (16 * w1 ^ 4 + u ^ 2 * v ^ 2)) =
          (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) := by rw [hQ_fact]; grind
      have hR : 16 * G1 ^ 2 = G ^ 2 := by rw [hG1]; simp [Nat.pow_two]; grind
      rw [hL, hR, heq]
    have hinner_odd : (16 * w1 ^ 4 + u ^ 2 * v ^ 2) % 2 = 1 := by omega
    have hprod2 : ((u ^ 2 + v ^ 2) * (16 * w1 ^ 4 + u ^ 2 * v ^ 2)) % 4 = 2 := by
      have hS2 : u ^ 2 + v ^ 2 = 4 * ((u ^ 2 + v ^ 2) / 4) + 2 := by omega
      have hI2 : 16 * w1 ^ 4 + u ^ 2 * v ^ 2 = 2 * ((16 * w1 ^ 4 + u ^ 2 * v ^ 2) / 2) + 1 := by omega
      rw [hS2, hI2]; grind
    rw [hcancel] at hprod2
    exact sq_not_2_mod4 G1 hprod2
  omega

/-! ## Section 5: Complete Fermat Descent Closure of the d = 2 Fiber (u = v) -/

theorem exists_prime_dvd_24 : ∀ n : Nat, n ≥ 2 → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn
  have hsearch : ∀ k, k ≤ n → (∃ d, 2 ≤ d ∧ d < k ∧ d ∣ n) ∨ (∀ d, 2 ≤ d → d < k → ¬ (d ∣ n)) := by
    intro k
    induction k with
    | zero => intro _; right; intro d _ hlt; omega
    | succ k ihk =>
      intro hle
      rcases ihk (by omega) with ⟨d, hd2, hdlt, hdd⟩ | hall
      · exact Or.inl ⟨d, hd2, by omega, hdd⟩
      · by_cases hk2 : 2 ≤ k
        · by_cases hkd : k ∣ n
          · exact Or.inl ⟨k, hk2, by omega, hkd⟩
          · right; intro d hd2 hdlt
            by_cases hdk : d = k
            · subst hdk; exact hkd
            · exact hall d hd2 (by omega)
        · right; intro d hd2 hdlt; omega
  rcases hsearch n (Nat.le_refl n) with ⟨d, hd2, hdlt, hdd⟩ | hall
  · rcases ih d hdlt hd2 with ⟨p, hp, hpd⟩
    exact ⟨p, hp, Nat.dvd_trans hpd hdd⟩
  · refine ⟨n, ⟨hn, ?_⟩, Nat.dvd_refl n⟩
    intro d hdn
    have hpos : d > 0 := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hle : d ≤ n := Nat.le_of_dvd (by omega) hdn
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases hdn' : d = n
      · exact Or.inr hdn'
      · exact False.elim (hall d (by omega) (by omega) hdn)

theorem coprime_mul_right_24 {a b c : Nat} (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  apply Classical.byContradiction; intro hne
  have hg_pos : Nat.gcd a (b * c) > 0 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [Nat.gcd_zero_left] at hb; subst hb
      rw [Nat.gcd_zero_left] at hc; subst hc; simp at hne
    · exact Nat.gcd_pos_of_pos_left _ ha
  rcases exists_prime_dvd_24 (Nat.gcd a (b * c)) (by omega) with ⟨p, hp, hpg⟩
  have hpa : p ∣ a := Nat.dvd_trans hpg (Nat.gcd_dvd_left a (b * c))
  have hpbc : p ∣ b * c := Nat.dvd_trans hpg (Nat.gcd_dvd_right a (b * c))
  rcases prime_dvd_mul hp hpbc with hpb | hpc
  · have : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hb] at this; have := Nat.le_of_dvd (by omega) this; have := hp.1; omega
  · have : p ∣ Nat.gcd a c := Nat.dvd_gcd hpa hpc
    rw [hc] at this; have := Nat.le_of_dvd (by omega) this; have := hp.1; omega

theorem gcd_sq_24 (a b : Nat) : Nat.gcd (a * a) (b * b) = Nat.gcd a b * Nat.gcd a b := by
  rcases Nat.eq_zero_or_pos (Nat.gcd a b) with hg0 | hgpos
  · have h := Nat.gcd_eq_zero_iff.mp hg0
    rw [h.1, h.2]; simp
  · let g := Nat.gcd a b
    obtain ⟨a1, ha1⟩ := Nat.gcd_dvd_left a b
    obtain ⟨b1, hb1⟩ := Nat.gcd_dvd_right a b
    have hcop : Nat.gcd a1 b1 = 1 := by
      have hmul := Nat.gcd_mul_left g a1 b1
      rw [← ha1, ← hb1] at hmul
      exact (Nat.mul_left_cancel hgpos (by simpa [g] using hmul)).symm
    have hcop_sq : Nat.gcd (a1 * a1) (b1 * b1) = 1 := by
      have h1 := coprime_mul_right_24 hcop hcop
      have h2 := coprime_mul_right_24 (by rw [Nat.gcd_comm]; exact h1) (by rw [Nat.gcd_comm]; exact h1)
      rw [Nat.gcd_comm]; exact h2
    have haa : a * a = (g * g) * (a1 * a1) := by rw [ha1]; grind
    have hbb : b * b = (g * g) * (b1 * b1) := by rw [hb1]; grind
    rw [haa, hbb, Nat.gcd_mul_left, hcop_sq, Nat.mul_one]

theorem coprime_mul_eq_sq_24 {r s b : Nat} (hcop : Nat.gcd r s = 1) (heq : r * s = b * b) :
    ∃ m n : Nat, r = m * m ∧ s = n * n := by
  refine ⟨Nat.gcd r b, Nat.gcd s b, ?_, ?_⟩
  · rw [← gcd_sq_24, ← heq, Nat.gcd_mul_left, hcop, Nat.mul_one]
  · rw [← gcd_sq_24, ← heq, Nat.mul_comm r s, Nat.gcd_mul_left, Nat.gcd_comm s r, hcop, Nat.mul_one]

theorem dvd_of_sq_dvd_sq {x y : Nat} (_hy : y > 0) (hdvd : y * y ∣ x * x) : y ∣ x := by
  have hgc : Nat.gcd (x * x) (y * y) = y * y := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.mul_comm (y * y) q]
    have := Nat.gcd_mul_right q 1 (y * y)
    simp
  rw [gcd_sq_24] at hgc
  have heq : Nat.gcd x y = y := by
    apply Classical.byContradiction; intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
    · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
  rw [← heq]; exact Nat.gcd_dvd_left x y

/-- Primitive Pythagorean parametrization when the even leg is `B`. -/
theorem pyth_even_leg_24 {A B C : Nat}
    (hpyth : A * A = B * B + C * C) (hcop : Nat.gcd A B = 1)
    (hB : B > 0) (hC : C > 0) (hBeven : B % 2 = 0) :
    ∃ m n : Nat, m > 0 ∧ n > 0 ∧ Nat.gcd m n = 1 ∧ A = m * m + n * n ∧ B = 2 * m * n := by
  have hAodd : A % 2 = 1 := by
    apply Classical.byContradiction; intro hne
    have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd ⟨A / 2, by omega⟩ ⟨B / 2, by omega⟩
    rw [hcop] at h2g; have := Nat.le_of_dvd (by omega) h2g; omega
  have hCodd : C % 2 = 1 := by
    have hA2 : (A * A) % 2 = 1 := by
      have hA1 : A = 2 * (A / 2) + 1 := by omega
      rw [hA1]; grind
    have hB2 : (B * B) % 2 = 0 := by
      have hB1 : B = 2 * (B / 2) := by omega
      rw [hB1]; grind
    have hC2 : (C * C) % 2 = 1 := by omega
    apply Classical.byContradiction; intro hne
    have hCe : C = 2 * (C / 2) := by omega
    have hC2e : (C * C) % 2 = 0 := by rw [hCe]; grind
    omega
  have hCA : C < A := by
    apply Classical.byContradiction; intro hge
    have : A * A ≤ C * C := Nat.mul_le_mul (by omega) (by omega)
    have : B * B > 0 := Nat.mul_pos hB hB
    omega
  let r := (A + C) / 2
  let s := (A - C) / 2
  let b := B / 2
  have hr2 : 2 * r = A + C := by omega
  have hs2 : 2 * s = A - C := by omega
  have hb2 : 2 * b = B := by omega
  have hrpos : r > 0 := by omega
  have hspos : s > 0 := by omega
  have hAeq : A = r + s := by omega
  have hrs_eq : r * s = b * b := by
    apply Nat.mul_left_cancel (show 4 > 0 by omega)
    have hL : 4 * (r * s) = (A + C) * (A - C) := by
      have : 4 * (r * s) = (2 * r) * (2 * s) := by grind
      rw [this, hr2, hs2]
    have hR : 4 * (b * b) = B * B := by
      have : 4 * (b * b) = (2 * b) * (2 * b) := by grind
      rw [this, hb2]
    have hsub : A - C + C = A := Nat.sub_add_cancel (by omega)
    have hdiff : (A + C) * (A - C) + C * C = A * A := by grind
    rw [hL, hR]; omega
  have hcop_rs : Nat.gcd r s = 1 := by
    apply Classical.byContradiction; intro hne
    have hgpos : Nat.gcd r s > 0 := Nat.gcd_pos_of_pos_left s hrpos
    rcases exists_prime_dvd_24 (Nat.gcd r s) (by omega) with ⟨p, hp, hpg⟩
    have hpr : p ∣ r := Nat.dvd_trans hpg (Nat.gcd_dvd_left r s)
    have hps : p ∣ s := Nat.dvd_trans hpg (Nat.gcd_dvd_right r s)
    have hpA : p ∣ A := by rw [hAeq]; exact Nat.dvd_add hpr hps
    have hpb : p ∣ b := prime_dvd_of_dvd_sq hp (by rw [← hrs_eq]; exact Nat.dvd_mul_right_of_dvd hpr s)
    have hpB : p ∣ B := by rw [← hb2]; exact Nat.dvd_mul_left_of_dvd hpb 2
    have hpgAB : p ∣ Nat.gcd A B := Nat.dvd_gcd hpA hpB
    rw [hcop] at hpgAB; have := Nat.le_of_dvd (by omega) hpgAB; have := hp.1; omega
  rcases coprime_mul_eq_sq_24 hcop_rs hrs_eq with ⟨m, n, hrm, hsn⟩
  have hmpos : m > 0 := by rcases Nat.eq_zero_or_pos m with rfl | h; simp at hrm; omega; exact h
  have hnpos : n > 0 := by rcases Nat.eq_zero_or_pos n with rfl | h; simp at hsn; omega; exact h
  have hcop_mn : Nat.gcd m n = 1 := by
    have hsq : Nat.gcd m n * Nat.gcd m n = 1 := by rw [← gcd_sq_24, ← hrm, ← hsn, hcop_rs]
    have hgpos : Nat.gcd m n > 0 := Nat.gcd_pos_of_pos_left n hmpos
    apply Classical.byContradiction; intro hne
    have : 2 * 2 ≤ Nat.gcd m n * Nat.gcd m n := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hbm : b = m * n := by
    have hsq : b * b = (m * n) * (m * n) := by rw [← hrs_eq, hrm, hsn]; grind
    apply Classical.byContradiction; intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
    · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
  exact ⟨m, n, hmpos, hnpos, hcop_mn, by rw [hAeq, hrm, hsn], by rw [← hb2, hbm]; grind⟩

/-- Helper: given `c^2 = b^2 + d^2` and `a^2 = c^2 + b^2` with `a, b, c, d > 0`,
    produce `M, N, a' > 0` with `a' ≤ a` and `M^4 + 6*M^2*N^2 + N^4 = a'^2`. -/
theorem step_pair_to_quartic6 {a b c d : Nat}
    (_ha : a > 0) (hb : b > 0) (hc : c > 0) (hd : d > 0)
    (h1 : c * c = b * b + d * d) (h2 : a * a = c * c + b * b) :
    ∃ M N a' : Nat, M > 0 ∧ N > 0 ∧ a' ≤ a ∧ M ^ 4 + 6 * M ^ 2 * N ^ 2 + N ^ 4 = a' ^ 2 := by
  let g := Nat.gcd c b
  have hgpos : g > 0 := Nat.gcd_pos_of_pos_left b hc
  obtain ⟨c1, hc1⟩ := Nat.gcd_dvd_left c b
  obtain ⟨b1, hb1⟩ := Nat.gcd_dvd_right c b
  have hcop : Nat.gcd c1 b1 = 1 := by
    have hm := Nat.gcd_mul_left g c1 b1
    rw [← hc1, ← hb1] at hm
    exact (Nat.mul_left_cancel hgpos (by simpa [g] using hm)).symm
  have hb1pos : b1 > 0 := by rcases Nat.eq_zero_or_pos b1 with rfl | h; simp at hb1; omega; exact h
  have hgd : g ∣ d := by
    apply dvd_of_sq_dvd_sq hgpos
    have hle : b1 * b1 ≤ c1 * c1 := by
      have : g * g * (b1 * b1) ≤ g * g * (c1 * c1) := by
        have hL : g * g * (b1 * b1) = b * b := by rw [hb1]; grind
        have hR : g * g * (c1 * c1) = c * c := by rw [hc1]; grind
        rw [hL, hR]; omega
      exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos hgpos hgpos)
    refine ⟨c1 * c1 - b1 * b1, ?_⟩
    have hL : g * g * (b1 * b1) = b * b := by rw [hb1]; grind
    have hR : g * g * (c1 * c1) = c * c := by rw [hc1]; grind
    have : g * g * (c1 * c1 - b1 * b1) + g * g * (b1 * b1) = g * g * (c1 * c1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    rw [hL, hR] at this; omega
  have hga : g ∣ a := by
    apply dvd_of_sq_dvd_sq hgpos
    refine ⟨c1 * c1 + b1 * b1, ?_⟩
    have hL : g * g * (b1 * b1) = b * b := by rw [hb1]; grind
    have hR : g * g * (c1 * c1) = c * c := by rw [hc1]; grind
    rw [h2, ← hL, ← hR]; grind
  obtain ⟨d1, hd1⟩ := hgd
  obtain ⟨a1, ha1⟩ := hga
  have hd1pos : d1 > 0 := by rcases Nat.eq_zero_or_pos d1 with rfl | h; simp at hd1; omega; exact h
  have ha1le : a1 ≤ a := by
    have : 1 * a1 ≤ g * a1 := Nat.mul_le_mul_right a1 hgpos
    omega
  have hgg : g * g > 0 := Nat.mul_pos hgpos hgpos
  have h1' : c1 * c1 = b1 * b1 + d1 * d1 := by
    apply Nat.mul_left_cancel hgg
    have hL : g * g * (c1 * c1) = c * c := by rw [hc1]; grind
    have hR : g * g * (b1 * b1 + d1 * d1) = b * b + d * d := by rw [hb1, hd1]; grind
    rw [hL, hR, h1]
  have h2' : a1 * a1 = c1 * c1 + b1 * b1 := by
    apply Nat.mul_left_cancel hgg
    have hL : g * g * (a1 * a1) = a * a := by rw [ha1]; grind
    have hR : g * g * (c1 * c1 + b1 * b1) = c * c + b * b := by rw [hc1, hb1]; grind
    rw [hL, hR, h2]
  -- Prove b1 MUST be even (otherwise c1^2 = b1^2 + d1^2 and a1^2 = c1^2 + b1^2 give 2 mod 4 contradiction!)
  have hb1_even : b1 % 2 = 0 := by
    apply Classical.byContradiction; intro hodd
    have hb1o : b1 % 2 = 1 := by omega
    have hb4 : (b1 * b1) % 4 = 1 := by
      have h1 : b1 = 2 * (b1 / 2) + 1 := by omega
      rw [h1]; grind
    have sq_mod4 : ∀ x : Nat, (x * x) % 4 = 0 ∨ (x * x) % 4 = 1 := by
      intro x
      have hm : (x * x) % 4 = ((x % 4) * (x % 4)) % 4 := Nat.mul_mod x x 4
      have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] at hm <;> omega
    rcases sq_mod4 c1 with hc0 | hc1'
    · rcases sq_mod4 d1 with hd0 | hd1' <;> omega
    · rcases sq_mod4 a1 with ha0 | ha1' <;> omega
  rcases pyth_even_leg_24 h1' hcop hb1pos hd1pos hb1_even with ⟨M, N, hM, hN, _, hc1eq, hb1eq⟩
  refine ⟨M, N, a1, hM, hN, ha1le, ?_⟩
  have hcalc : M ^ 4 + 6 * M ^ 2 * N ^ 2 + N ^ 4 = c1 * c1 + b1 * b1 := by
    rw [hc1eq, hb1eq]; simp [Nat.pow_succ]; grind
  rw [hcalc, ← h2', Nat.pow_two]

/-- **Fermat Infinite Descent on `p^4 + 6*p^2*q^2 + q^4 = z^2` (Module 24):**
    There exist NO positive integers `p, q, z > 0` satisfying `p^4 + 6*p^2*q^2 + q^4 = z^2`. -/
theorem quartic_6_no_nontrivial_solution :
    ∀ z p q : Nat, p > 0 → q > 0 → p ^ 4 + 6 * p ^ 2 * q ^ 2 + q ^ 4 ≠ z ^ 2 := by
  intro z
  refine Nat.strongRecOn z ?_
  intro z ih p q hp hq heq
  have hz_pos : z > 0 := by
    have : p ^ 4 ≥ 1 := Nat.one_le_pow 4 p hp
    have : z ^ 2 = z * z := Nat.pow_two z
    rcases Nat.eq_zero_or_pos z with rfl | hpos
    · simp at heq; omega
    · exact hpos
  -- Reduce to gcd(p, q) = 1
  by_cases hcop : Nat.gcd p q = 1
  · -- Check parity: if p and q are both odd, p^4+6p^2q^2+q^4 ≡ 8 (mod 16)? Actually ≡ 1+6+1=8 (mod 8) => divided by 4 gives 2 mod 4!
    have hpar : (p + q) % 2 = 1 := by
      apply Classical.byContradiction; intro hnot
      have hboth_odd : p % 2 = 1 ∧ q % 2 = 1 := by
        have hnot_even : ¬ (p % 2 = 0 ∧ q % 2 = 0) := by
          intro ⟨hpe, hqe⟩
          have h2g : 2 ∣ Nat.gcd p q := Nat.dvd_gcd ⟨p / 2, by omega⟩ ⟨q / 2, by omega⟩
          rw [hcop] at h2g; have := Nat.le_of_dvd (by omega) h2g; omega
        omega
      have hp8 : (p ^ 4) % 8 = 1 := by
        have : p = 2 * (p / 2) + 1 := by omega
        rw [this]; simp [Nat.pow_succ]; grind
      have hq8 : (q ^ 4) % 8 = 1 := by
        have : q = 2 * (q / 2) + 1 := by omega
        rw [this]; simp [Nat.pow_succ]; grind
      have h68 : (6 * p ^ 2 * q ^ 2) % 8 = 6 := by
        have hp2 : p = 2 * (p / 2) + 1 := by omega
        have hq2 : q = 2 * (q / 2) + 1 := by omega
        rw [hp2, hq2]; simp [Nat.pow_two]; grind
      have h0 : (z ^ 2) % 8 = 0 := by rw [← heq]; omega
      -- Actually z^2 ≡ 8 (mod 16)! Check mod 16: odd^4 ≡ 1 (mod 16), 6*odd^2*odd^2 ≡ 6 (mod 16) -> sum ≡ 8 (mod 16)!
      have hp16 : (p ^ 4) % 16 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h1 | h3
        · have : p = 4 * (p / 4) + 1 := by omega
          rw [this]; simp [Nat.pow_succ]; grind
        · have : p = 4 * (p / 4) + 3 := by omega
          rw [this]; simp [Nat.pow_succ]; grind
      have hq16 : (q ^ 4) % 16 = 1 := by
        have : q % 4 = 1 ∨ q % 4 = 3 := by omega
        rcases this with h1 | h3
        · have : q = 4 * (q / 4) + 1 := by omega
          rw [this]; simp [Nat.pow_succ]; grind
        · have : q = 4 * (q / 4) + 3 := by omega
          rw [this]; simp [Nat.pow_succ]; grind
      have h616 : (6 * p ^ 2 * q ^ 2) % 16 = 6 := by
        have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        have hq_mod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
        rcases hp_mod4 with hp1 | hp3 <;> rcases hq_mod4 with hq1 | hq3
        · have h1 : p = 4 * (p / 4) + 1 := by omega
          have h2 : q = 4 * (q / 4) + 1 := by omega
          rw [h1, h2]; simp [Nat.pow_two]; grind
        · have h1 : p = 4 * (p / 4) + 1 := by omega
          have h2 : q = 4 * (q / 4) + 3 := by omega
          rw [h1, h2]; simp [Nat.pow_two]; grind
        · have h1 : p = 4 * (p / 4) + 3 := by omega
          have h2 : q = 4 * (q / 4) + 1 := by omega
          rw [h1, h2]; simp [Nat.pow_two]; grind
        · have h1 : p = 4 * (p / 4) + 3 := by omega
          have h2 : q = 4 * (q / 4) + 3 := by omega
          rw [h1, h2]; simp [Nat.pow_two]; grind
      have hz16 : (z ^ 2) % 16 = 8 := by rw [← heq]; omega
      have hchk : ((List.range 16).all fun r => (r * r) % 16 != 8) = true := by decide
      have hr := List.all_eq_true.mp hchk (z % 16) (List.mem_range.mpr (Nat.mod_lt z (by omega)))
      have hm : (z ^ 2) % 16 = ((z % 16) * (z % 16)) % 16 := by rw [Nat.pow_two, Nat.mul_mod]
      rw [hz16] at hm
      simp [hm.symm] at hr
    -- Now (p^2 + q^2)^2 + (2*p*q)^2 = z^2 is a primitive Pythagorean triple!
    have hpyth_z : z * z = (2 * p * q) * (2 * p * q) + (p * p + q * q) * (p * p + q * q) := by
      have : z * z = z ^ 2 := (Nat.pow_two z).symm
      rw [this, ← heq]; simp [Nat.pow_succ]; grind
    have hcop_legs : Nat.gcd z (2 * p * q) = 1 := by
      apply Classical.byContradiction; intro hne
      have hgpos : Nat.gcd z (2 * p * q) > 0 := Nat.gcd_pos_of_pos_left _ hz_pos
      rcases exists_prime_dvd_24 (Nat.gcd z (2 * p * q)) (by omega) with ⟨r, hr, hrg⟩
      have hrz : r ∣ z := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
      have hr2pq : r ∣ 2 * p * q := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
      have hr_pq_sum : r ∣ (p * p + q * q) := by
        apply prime_dvd_of_dvd_sq hr
        obtain ⟨a1, ha1⟩ := hrz
        obtain ⟨a2, ha2⟩ := hr2pq
        have hle : a2 * a2 ≤ a1 * a1 := by
          have : r * r * (a2 * a2) ≤ r * r * (a1 * a1) := by
            have hL : r * r * (a2 * a2) = (2 * p * q) * (2 * p * q) := by rw [ha2]; grind
            have hR : r * r * (a1 * a1) = z * z := by rw [ha1]; grind
            rw [hL, hR]; omega
          exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos (by have := hr.1; omega) (by have := hr.1; omega))
        refine ⟨r * (a1 * a1 - a2 * a2), ?_⟩
        have hL : r * r * (a2 * a2) = (2 * p * q) * (2 * p * q) := by rw [ha2]; grind
        have hR : r * r * (a1 * a1) = z * z := by rw [ha1]; grind
        have : r * r * (a1 * a1 - a2 * a2) + r * r * (a2 * a2) = r * r * (a1 * a1) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle]
        rw [hL, hR] at this
        have : r * (r * (a1 * a1 - a2 * a2)) = r * r * (a1 * a1 - a2 * a2) := by grind
        omega
      have h2pq_assoc : 2 * p * q = 2 * (p * q) := by grind
      rw [h2pq_assoc] at hr2pq
      rcases prime_dvd_mul hr hr2pq with hr2 | hrpq
      · have hr_eq2 : r = 2 := by
          have hle := Nat.le_of_dvd (by omega) hr2
          have := hr.1; omega
        subst hr_eq2
        -- 2 ∣ p^2 + q^2 contradicts (p + q) % 2 = 1!
        have hodd_sum : (p * p + q * q) % 2 = 1 := by
          have : (p % 2 = 0 ∧ q % 2 = 1) ∨ (p % 2 = 1 ∧ q % 2 = 0) := by omega
          rcases this with ⟨hp0, hq1⟩ | ⟨hp1, hq0⟩
          · have h1 : p = 2 * (p / 2) := by omega
            have h2 : q = 2 * (q / 2) + 1 := by omega
            rw [h1, h2]; grind
          · have h1 : p = 2 * (p / 2) + 1 := by omega
            have h2 : q = 2 * (q / 2) := by omega
            rw [h1, h2]; grind
        obtain ⟨k, hk⟩ := hr_pq_sum; omega
      · rcases prime_dvd_mul hr hrpq with hrp | hrq
        · have hrp2 : r ∣ p * p := Nat.dvd_mul_right_of_dvd hrp p
          obtain ⟨k1, hk1⟩ := hr_pq_sum; obtain ⟨k2, hk2⟩ := hrp2
          have hle : k2 ≤ k1 := by
            have : r * k2 ≤ r * k1 := by rw [← hk1, ← hk2]; omega
            exact Nat.le_of_mul_le_mul_left this (by have := hr.1; omega)
          have hrq2 : r ∣ q * q := ⟨k1 - k2, by
            have : r * (k1 - k2) + r * k2 = r * k1 := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
            rw [← hk1, ← hk2] at this; omega⟩
          have hrq' := prime_dvd_of_dvd_sq hr hrq2
          have hrg' : r ∣ Nat.gcd p q := Nat.dvd_gcd hrp hrq'
          rw [hcop] at hrg'; have := Nat.le_of_dvd (by omega) hrg'; have := hr.1; omega
        · have hrq2 : r ∣ q * q := Nat.dvd_mul_right_of_dvd hrq q
          obtain ⟨k1, hk1⟩ := hr_pq_sum; obtain ⟨k2, hk2⟩ := hrq2
          have hle : k2 ≤ k1 := by
            have : r * k2 ≤ r * k1 := by rw [← hk1, ← hk2]; omega
            exact Nat.le_of_mul_le_mul_left this (by have := hr.1; omega)
          have hrp2 : r ∣ p * p := ⟨k1 - k2, by
            have : r * (k1 - k2) + r * k2 = r * k1 := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
            rw [← hk1, ← hk2] at this; omega⟩
          have hrp' := prime_dvd_of_dvd_sq hr hrp2
          have hrg' : r ∣ Nat.gcd p q := Nat.dvd_gcd hrp' hrq
          rw [hcop] at hrg'; have := Nat.le_of_dvd (by omega) hrg'; have := hr.1; omega
    -- Apply pyth_even_leg_24 to get coprime m, n > 0 with z = m^2 + n^2, p*q = m*n, p^2 + q^2 = |m^2 - n^2|
    have h2pq_pos : 2 * p * q > 0 := Nat.mul_pos (Nat.mul_pos (by omega) hp) hq
    have hsum_pos : p * p + q * q > 0 := by have := Nat.mul_pos hp hp; omega
    have h2pq_even : (2 * p * q) % 2 = 0 := by
      rw [Nat.mul_assoc]; exact Nat.mul_mod_right 2 (p * q)
    rcases pyth_even_leg_24 hpyth_z hcop_legs h2pq_pos hsum_pos h2pq_even with
      ⟨m0, n0, hm0, hn0, hcop_mn0, hz_eq0, h2pq_eq0⟩
    -- WLOG m ≥ n (swap if needed!)
    have hex_mn : ∃ m n : Nat, m > 0 ∧ n > 0 ∧ n < m ∧ Nat.gcd m n = 1 ∧
        z = m * m + n * n ∧ p * q = m * n ∧ p * p + q * q = m * m - n * n := by
      have hpq0 : p * q = m0 * n0 := by
        apply Nat.mul_left_cancel (show 2 > 0 by omega)
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact h2pq_eq0
      have hdiff0 : (m0 * m0 + n0 * n0) * (m0 * m0 + n0 * n0) =
          (2 * m0 * n0) * (2 * m0 * n0) + (p * p + q * q) * (p * p + q * q) := by
        rw [← hz_eq0, ← h2pq_eq0]; exact hpyth_z
      by_cases hle : n0 ≤ m0
      · have hsq_eq : (p * p + q * q) * (p * p + q * q) = (m0 * m0 - n0 * n0) * (m0 * m0 - n0 * n0) := by
          have hsub : m0 * m0 - n0 * n0 + n0 * n0 = m0 * m0 := Nat.sub_add_cancel (Nat.mul_le_mul hle hle)
          grind
        have hdiff_eq : p * p + q * q = m0 * m0 - n0 * n0 := by
          apply Classical.byContradiction; intro hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
          · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
        have hnlt : n0 < m0 := by
          by_cases heq' : n0 = m0
          · subst heq'; simp at hdiff_eq; omega
          · omega
        exact ⟨m0, n0, hm0, hn0, hnlt, hcop_mn0, hz_eq0, hpq0, hdiff_eq⟩
      · have hle' : m0 ≤ n0 := by omega
        have hsq_eq : (p * p + q * q) * (p * p + q * q) = (n0 * n0 - m0 * m0) * (n0 * n0 - m0 * m0) := by
          have hsub : n0 * n0 - m0 * m0 + m0 * m0 = n0 * n0 := Nat.sub_add_cancel (Nat.mul_le_mul hle' hle')
          grind
        have hdiff_eq : p * p + q * q = n0 * n0 - m0 * m0 := by
          apply Classical.byContradiction; intro hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
          · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
        exact ⟨n0, m0, hn0, hm0, by omega, by rw [Nat.gcd_comm]; exact hcop_mn0,
               by omega, by rw [Nat.mul_comm n0 m0]; exact hpq0, hdiff_eq⟩
    rcases hex_mn with ⟨m, n, hm, hn, hnltm, hcop_mn, hz_eq, hpq_mn, hdiff_eq⟩
    -- Factor p*q = m*n with gcd(p,q)=1, gcd(m,n)=1 into a=gcd(p,m), b=p/a, c=m/a, d=q/c!
    let a := Nat.gcd p m
    have hapos : a > 0 := Nat.gcd_pos_of_pos_left m hp
    obtain ⟨b, hb_eq⟩ := Nat.gcd_dvd_left p m
    obtain ⟨c, hc_eq⟩ := Nat.gcd_dvd_right p m
    have hbpos : b > 0 := by rcases Nat.eq_zero_or_pos b with rfl | h; simp at hb_eq; omega; exact h
    have hcpos : c > 0 := by rcases Nat.eq_zero_or_pos c with rfl | h; simp at hc_eq; omega; exact h
    have hcop_bc : Nat.gcd b c = 1 := by
      have hm' := Nat.gcd_mul_left a b c
      rw [← hb_eq, ← hc_eq] at hm'
      exact (Nat.mul_left_cancel hapos (by simpa [a] using hm')).symm
    have hbq_cn : b * q = c * n := by
      apply Nat.mul_left_cancel hapos
      calc a * (b * q) = p * q := by rw [hb_eq]; grind
        _ = m * n := hpq_mn
        _ = a * (c * n) := by rw [hc_eq]; grind
    have hc_dvd_q : c ∣ q := coprime_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hcop_bc) ⟨n, by rw [← hbq_cn]⟩
    obtain ⟨d, hd_eq⟩ := hc_dvd_q
    have hdpos : d > 0 := by rcases Nat.eq_zero_or_pos d with rfl | h; simp at hd_eq; omega; exact h
    have hn_eq : n = b * d := by
      apply Nat.mul_left_cancel hcpos
      calc c * n = b * q := hbq_cn.symm
        _ = c * (b * d) := by rw [hd_eq]; grind
    have hcop_ad : Nat.gcd a d = 1 := by
      apply Classical.byContradiction; intro hne
      have hgpos : Nat.gcd a d > 0 := Nat.gcd_pos_of_pos_left d hapos
      rcases exists_prime_dvd_24 (Nat.gcd a d) (by omega) with ⟨r, hr, hrg⟩
      have hra : r ∣ a := Nat.dvd_trans hrg (Nat.gcd_dvd_left a d)
      have hrd : r ∣ d := Nat.dvd_trans hrg (Nat.gcd_dvd_right a d)
      have hrp : r ∣ p := Nat.dvd_trans hra ⟨b, hb_eq⟩
      have hrq : r ∣ q := Nat.dvd_trans hrd ⟨c, by rw [hd_eq, Nat.mul_comm]⟩
      have hrg' : r ∣ Nat.gcd p q := Nat.dvd_gcd hrp hrq
      rw [hcop] at hrg'; have := Nat.le_of_dvd (by omega) hrg'; have := hr.1; omega
    -- Substitute p=a*b, q=c*d, m=a*c, n=b*d into p^2 + q^2 + n^2 = m^2:
    -- gives a^2*(c^2 - b^2) = d^2*(c^2 + b^2)!
    have hbc_lt : b < c := by
      apply Classical.byContradiction; intro hge
      have hle : c * c ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
      have h1 : a * a * (c * c) ≤ a * a * (b * b) := Nat.mul_le_mul_left (a * a) hle
      have hp2_ge_m2 : m * m ≤ p * p := by
        calc m * m = (a * c) * (a * c) := by rw [hc_eq]
          _ = a * a * (c * c) := by grind
          _ ≤ a * a * (b * b) := h1
          _ = (a * b) * (a * b) := by grind
          _ = p * p := by rw [← hb_eq]
      have hsum_gt : m * m = p * p + q * q + n * n := by
        have hsub : m * m - n * n + n * n = m * m := Nat.sub_add_cancel (Nat.mul_le_mul (by omega) (by omega))
        omega
      have hq2pos : q * q > 0 := Nat.mul_pos hq hq
      omega
    have hmain_eq : a * a * (c * c - b * b) = d * d * (c * c + b * b) := by
      have hsub_mn : m * m - n * n + n * n = m * m := Nat.sub_add_cancel (Nat.mul_le_mul (by omega) (by omega))
      have hsub_cb : c * c - b * b + b * b = c * c := Nat.sub_add_cancel (Nat.mul_le_mul (by omega) (by omega))
      have hm2 : m * m = a * a * (c * c) := by rw [hc_eq]; grind
      have hp2 : p * p = a * a * (b * b) := by rw [hb_eq]; grind
      have hq2 : q * q = d * d * (c * c) := by rw [hd_eq]; grind
      have hn2 : n * n = d * d * (b * b) := by rw [hn_eq]; grind
      grind
    -- Strict descent bounds: a < z and c < z (since a ≤ a*c = m < m^2 + n^2 = z!)
    have hm_lt_z : m < z := by
      have h1 : m ≤ m * m := Nat.le_mul_self m
      have h2 : n * n > 0 := Nat.mul_pos hn hn
      omega
    have ha_lt_z : a < z := by
      have ha_le_m : a ≤ m := by rw [hc_eq]; simpa using Nat.mul_le_mul_left a hcpos
      omega
    have hc_lt_z : c < z := by
      have hc_le_m : c ≤ m := by rw [hc_eq]; simpa using Nat.mul_le_mul_right c hapos
      omega
    have hcop_ad_sq : Nat.gcd (a * a) (d * d) = 1 := by
      rw [gcd_sq_24, hcop_ad]
    -- Split on gcd(c^2 - b^2, c^2 + b^2): either 1 (b, c opposite parity) or 2 (b, c both odd)!
    by_cases hpar_bc : (b + c) % 2 = 1
    · -- Case 1: gcd(c^2 - b^2, c^2 + b^2) = 1 => c^2 - b^2 = d^2 and c^2 + b^2 = a^2!
      have hcop_cb_pm : Nat.gcd (c * c - b * b) (c * c + b * b) = 1 := by
        apply Classical.byContradiction; intro hne
        have hpos_sub : c * c - b * b > 0 := by
          have : b * b < c * c := Nat.mul_lt_mul_of_lt_of_lt hbc_lt hbc_lt; omega
        have hgpos : Nat.gcd (c * c - b * b) (c * c + b * b) > 0 := Nat.gcd_pos_of_pos_left _ hpos_sub
        rcases exists_prime_dvd_24 (Nat.gcd (c * c - b * b) (c * c + b * b)) (by omega) with ⟨r, hr, hrg⟩
        have hr1 : r ∣ (c * c - b * b) := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
        have hr2 : r ∣ (c * c + b * b) := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
        have hsub_cb : c * c - b * b + b * b = c * c := Nat.sub_add_cancel (Nat.mul_le_mul (by omega) (by omega))
        have hr_2c2 : r ∣ 2 * (c * c) := by
          have : (c * c - b * b) + (c * c + b * b) = 2 * (c * c) := by omega
          rw [← this]; exact Nat.dvd_add hr1 hr2
        have hr_2b2 : r ∣ 2 * (b * b) := by
          obtain ⟨k1, hk1⟩ := hr1; obtain ⟨k2, hk2⟩ := hr2
          have hle : k1 ≤ k2 := by
            have : r * k1 ≤ r * k2 := by rw [← hk1, ← hk2]; omega
            exact Nat.le_of_mul_le_mul_left this (by have := hr.1; omega)
          refine ⟨k2 - k1, ?_⟩
          have : r * (k2 - k1) + r * k1 = r * k2 := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          rw [← hk1, ← hk2] at this; omega
        by_cases hr2eq : r = 2
        · subst hr2eq
          have hodd : (c * c + b * b) % 2 = 1 := by
            have : (b % 2 = 0 ∧ c % 2 = 1) ∨ (b % 2 = 1 ∧ c % 2 = 0) := by omega
            rcases this with ⟨hb0, hc1⟩ | ⟨hb1, hc0⟩
            · have h1 : b = 2 * (b / 2) := by omega
              have h2 : c = 2 * (c / 2) + 1 := by omega
              rw [h1, h2]; grind
            · have h1 : b = 2 * (b / 2) + 1 := by omega
              have h2 : c = 2 * (c / 2) := by omega
              rw [h1, h2]; grind
          obtain ⟨k, hk⟩ := hr2; omega
        · have hr_not2 : ¬ (r ∣ 2) := fun h => by have := Nat.le_of_dvd (by omega) h; have := hr.1; omega
          have hrc : r ∣ c := prime_dvd_of_dvd_sq hr (by rcases prime_dvd_mul hr hr_2c2 with h | h; exact False.elim (hr_not2 h); exact h)
          have hrb : r ∣ b := prime_dvd_of_dvd_sq hr (by rcases prime_dvd_mul hr hr_2b2 with h | h; exact False.elim (hr_not2 h); exact h)
          have hrg' : r ∣ Nat.gcd b c := Nat.dvd_gcd hrb hrc
          rw [hcop_bc] at hrg'; have := Nat.le_of_dvd (by omega) hrg'; have := hr.1; omega
      -- Deduce a^2 = c^2 + b^2 and d^2 = c^2 - b^2!
      have ha2_eq : c * c + b * b = a * a := by
        have h1 : a * a ∣ c * c + b * b :=
          coprime_dvd_of_dvd_mul_left hcop_ad_sq ⟨c * c - b * b, by rw [← hmain_eq, Nat.mul_comm]⟩
        have h2 : c * c + b * b ∣ a * a :=
          coprime_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hcop_cb_pm)
            ⟨d * d, by rw [Nat.mul_comm (c * c - b * b), hmain_eq, Nat.mul_comm]⟩
        exact Nat.dvd_antisymm h2 h1
      have hd2_eq : c * c - b * b = d * d := by
        apply Nat.mul_left_cancel (Nat.mul_pos hapos hapos)
        rw [hmain_eq, ha2_eq, Nat.mul_comm]
      have hc2_eq : c * c = b * b + d * d := by
        have hsub_cb : c * c - b * b + b * b = c * c := Nat.sub_add_cancel (Nat.mul_le_mul (by omega) (by omega))
        omega
      rcases step_pair_to_quartic6 hapos hbpos hcpos hdpos hc2_eq ha2_eq.symm with
        ⟨M, N, a', hM, hN, ha'le, hnew⟩
      exact ih a' (by omega) M N hM hN hnew
    · -- Case 2: b, c both odd => write c^2 - b^2 = 2*u0, c^2 + b^2 = 2*v0 with gcd(u0, v0) = 1
      -- => c^2 - b^2 = 2*d^2 and c^2 + b^2 = 2*a^2 => c^2 = a^2 + d^2 and a^2 = b^2 + d^2!
      have hboth_odd_bc : b % 2 = 1 ∧ c % 2 = 1 := by
        have hnot_even : ¬ (b % 2 = 0 ∧ c % 2 = 0) := by
          intro ⟨hbe, hce⟩
          have h2g : 2 ∣ Nat.gcd b c := Nat.dvd_gcd ⟨b / 2, by omega⟩ ⟨c / 2, by omega⟩
          rw [hcop_bc] at h2g; have := Nat.le_of_dvd (by omega) h2g; omega
        omega
      have heven_sub : (c * c - b * b) % 2 = 0 := by
        have hb1 : b = 2 * (b / 2) + 1 := by omega
        have hc1 : c = 2 * (c / 2) + 1 := by omega
        have hle : b * b ≤ c * c := Nat.mul_le_mul (by omega) (by omega)
        have hsub : c * c - b * b + b * b = c * c := Nat.sub_add_cancel hle
        have hb2m : (b * b) % 2 = 1 := by rw [hb1]; grind
        have hc2m : (c * c) % 2 = 1 := by rw [hc1]; grind
        omega
      have heven_add : (c * c + b * b) % 2 = 0 := by
        have hb1 : b = 2 * (b / 2) + 1 := by omega
        have hc1 : c = 2 * (c / 2) + 1 := by omega
        rw [hb1, hc1]; grind
      let u0 := (c * c - b * b) / 2
      let v0 := (c * c + b * b) / 2
      have hu0_2 : 2 * u0 = c * c - b * b := by omega
      have hv0_2 : 2 * v0 = c * c + b * b := by omega
      have hsub_cb : c * c - b * b + b * b = c * c := Nat.sub_add_cancel (Nat.mul_le_mul (by omega) (by omega))
      have hu0_pos : u0 > 0 := by
        have : b * b < c * c := Nat.mul_lt_mul_of_lt_of_lt hbc_lt hbc_lt; omega
      have hrel_uv : a * a * u0 = d * d * v0 := by
        apply Nat.mul_left_cancel (show 2 > 0 by omega)
        have hL : 2 * (a * a * u0) = a * a * (c * c - b * b) := by rw [← hu0_2]; grind
        have hR : 2 * (d * d * v0) = d * d * (c * c + b * b) := by rw [← hv0_2]; grind
        rw [hL, hR, hmain_eq]
      have hcop_u0v0 : Nat.gcd u0 v0 = 1 := by
        apply Classical.byContradiction; intro hne
        have hgpos : Nat.gcd u0 v0 > 0 := Nat.gcd_pos_of_pos_left v0 hu0_pos
        rcases exists_prime_dvd_24 (Nat.gcd u0 v0) (by omega) with ⟨r, hr, hrg⟩
        have hru : r ∣ u0 := Nat.dvd_trans hrg (Nat.gcd_dvd_left u0 v0)
        have hrv : r ∣ v0 := Nat.dvd_trans hrg (Nat.gcd_dvd_right u0 v0)
        have hrc2 : r ∣ c * c := by
          have : u0 + v0 = c * c := by omega
          rw [← this]; exact Nat.dvd_add hru hrv
        have hrb2 : r ∣ b * b := by
          obtain ⟨k1, hk1⟩ := hru; obtain ⟨k2, hk2⟩ := hrv
          have hle : k1 ≤ k2 := by
            have : r * k1 ≤ r * k2 := by rw [← hk1, ← hk2]; omega
            exact Nat.le_of_mul_le_mul_left this (by have := hr.1; omega)
          refine ⟨k2 - k1, ?_⟩
          have : r * (k2 - k1) + r * k1 = r * k2 := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          rw [← hk1, ← hk2] at this; omega
        have hrc := prime_dvd_of_dvd_sq hr hrc2
        have hrb := prime_dvd_of_dvd_sq hr hrb2
        have hrg' : r ∣ Nat.gcd b c := Nat.dvd_gcd hrb hrc
        rw [hcop_bc] at hrg'; have := Nat.le_of_dvd (by omega) hrg'; have := hr.1; omega
      have hv0_eq : v0 = a * a := by
        have h1 : a * a ∣ v0 := coprime_dvd_of_dvd_mul_left hcop_ad_sq ⟨u0, by rw [← hrel_uv, Nat.mul_comm]⟩
        have h2 : v0 ∣ a * a := coprime_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hcop_u0v0)
          ⟨d * d, by rw [Nat.mul_comm u0, hrel_uv, Nat.mul_comm]⟩
        exact Nat.dvd_antisymm h2 h1
      have hu0_eq : u0 = d * d := by
        apply Nat.mul_left_cancel (Nat.mul_pos hapos hapos)
        rw [hrel_uv, hv0_eq, Nat.mul_comm]
      have ha2_eq : a * a = d * d + b * b := by omega
      have hc2_eq : c * c = a * a + d * d := by omega
      rcases step_pair_to_quartic6 hcpos hdpos hapos hbpos ha2_eq hc2_eq with
        ⟨M, N, c', hM, hN, hc'le, hnew⟩
      exact ih c' (by omega) M N hM hN hnew
  · -- Non-coprime case: divide (p, q) by g = gcd(p, q) > 1 and z by g^2
    let g := Nat.gcd p q
    have hgpos : g > 0 := Nat.gcd_pos_of_pos_left q hp
    have hgge2 : g ≥ 2 := by omega
    obtain ⟨p1, hp1⟩ := Nat.gcd_dvd_left p q
    obtain ⟨q1, hq1⟩ := Nat.gcd_dvd_right p q
    have hp1pos : p1 > 0 := by rcases Nat.eq_zero_or_pos p1 with rfl | h; simp at hp1; omega; exact h
    have hq1pos : q1 > 0 := by rcases Nat.eq_zero_or_pos q1 with rfl | h; simp at hq1; omega; exact h
    have hg2_dvd_z : g * g ∣ z := by
      apply dvd_of_sq_dvd_sq (Nat.mul_pos hgpos hgpos)
      refine ⟨p1 ^ 4 + 6 * p1 ^ 2 * q1 ^ 2 + q1 ^ 4, ?_⟩
      rw [← Nat.pow_two, ← heq, hp1, hq1]; simp [Nat.pow_succ]; grind
    obtain ⟨z1, hz1⟩ := hg2_dvd_z
    have hz1pos : z1 > 0 := by rcases Nat.eq_zero_or_pos z1 with rfl | h; simp at hz1; omega; exact h
    have hgg : g * g ≥ 4 := Nat.mul_le_mul hgge2 hgge2
    have hz1lt : z1 < z := by
      have : 4 * z1 ≤ (g * g) * z1 := Nat.mul_le_mul_right z1 hgg
      omega
    have hnew : p1 ^ 4 + 6 * p1 ^ 2 * q1 ^ 2 + q1 ^ 4 = z1 ^ 2 := by
      have hg4pos : (g * g) * (g * g) > 0 := Nat.mul_pos (Nat.mul_pos hgpos hgpos) (Nat.mul_pos hgpos hgpos)
      apply Nat.mul_left_cancel hg4pos
      have hL : (g * g) * (g * g) * (p1 ^ 4 + 6 * p1 ^ 2 * q1 ^ 2 + q1 ^ 4) =
          p ^ 4 + 6 * p ^ 2 * q ^ 2 + q ^ 4 := by rw [hp1, hq1]; simp [Nat.pow_succ]; grind
      have hR : (g * g) * (g * g) * z1 ^ 2 = z ^ 2 := by rw [hz1]; simp [Nat.pow_succ]; grind
      rw [hL, hR, heq]
    exact ih z1 hz1lt p1 q1 hp1pos hq1pos hnew

/-- **Euler's Classic Quartic Theorem (`fermat_x4_y4_eq_2z2`):**
    If `x, y, z > 0` satisfy `x^4 + y^4 = 2*z^2`, then `x = y`. -/
theorem fermat_x4_y4_eq_2z2 {x y z : Nat}
    (hx : x > 0) (hy : y > 0) (heq : x ^ 4 + y ^ 4 = 2 * z ^ 2) : x = y := by
  apply Classical.byContradiction; intro hne
  -- Reduce to WLOG x > y and x, y same parity (forced by x^4 + y^4 = 2*z^2!)
  have hsame : x % 2 = y % 2 := by
    have h2 : (x ^ 4 + y ^ 4) % 2 = 0 := by rw [heq]; omega
    have hx4 : (x ^ 4) % 2 = x % 2 := by
      have hcases : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hcases with h | h
      · have hx2 : x = 2 * (x / 2) := by omega
        rw [hx2]; simp [Nat.pow_succ]; grind
      · have hx2 : x = 2 * (x / 2) + 1 := by omega
        rw [hx2]; simp [Nat.pow_succ]; grind
    have hy4 : (y ^ 4) % 2 = y % 2 := by
      have hcases : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hcases with h | h
      · have hy2 : y = 2 * (y / 2) := by omega
        rw [hy2]; simp [Nat.pow_succ]; grind
      · have hy2 : y = 2 * (y / 2) + 1 := by omega
        rw [hy2]; simp [Nat.pow_succ]; grind
    omega
  -- Symmetric step: given a > b > 0 with a%2 = b%2 and a^4 + b^4 = 2*z^2, set p=(a+b)/2, q=(a-b)/2 > 0!
  have kill_gt : ∀ a b : Nat, b > 0 → b < a → a % 2 = b % 2 → a ^ 4 + b ^ 4 = 2 * z ^ 2 → False := by
    intro a b hb hlt hpar hab
    let p := (a + b) / 2
    let q := (a - b) / 2
    have hp : p > 0 := by omega
    have hq : q > 0 := by omega
    have ha_eq : a = p + q := by omega
    have hb_eq : b = p - q := by omega
    have hq_le_p : q ≤ p := by omega
    have hid : a ^ 4 + b ^ 4 = 2 * (p ^ 4 + 6 * p ^ 2 * q ^ 2 + q ^ 4) := by
      have hsub : p - q + q = p := Nat.sub_add_cancel hq_le_p
      rw [ha_eq, hb_eq]
      simp [Nat.pow_succ]; grind
    have hq6 : p ^ 4 + 6 * p ^ 2 * q ^ 2 + q ^ 4 = z ^ 2 := by omega
    exact quartic_6_no_nontrivial_solution z p q hp hq hq6
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact kill_gt y x hx hlt hsame.symm (by omega)
  · exact kill_gt x y hy hgt hsame heq

/-- **Complete Closure of the d = 2 Fiber (`u = v`, Module 24):**
    On the diagonal `u = v > 0` (where `d = sqfree(u^2 + v^2) = 2` and `E1(1,1)` has rank 0),
    ANY solution to `(u^2 + v^2) * (w^4 + 16*u^2*v^2) = G^2` with `w > 0` forces `w = 2*u`
    (degenerate edges `a = b = 0`). Hence NO non-degenerate cuboid exists on the d = 2 fiber. -/
theorem fiber_d2_no_nondegenerate_cuboid {u w G : Nat}
    (hu : u > 0) (hw : w > 0)
    (heq : (u ^ 2 + u ^ 2) * (w ^ 4 + 16 * u ^ 2 * u ^ 2) = G ^ 2) :
    w = 2 * u := by
  have hu_dvd_G : u ∣ G := by
    apply dvd_of_sq_dvd_sq hu
    refine ⟨2 * (w ^ 4 + 16 * u ^ 2 * u ^ 2), ?_⟩
    rw [← Nat.pow_two, ← heq]; simp [Nat.pow_two]; grind
  obtain ⟨G1, hG1⟩ := hu_dvd_G
  have heq1 : 2 * (w ^ 4 + (2 * u) ^ 4) = G1 ^ 2 := by
    apply Nat.mul_left_cancel (Nat.mul_pos hu hu)
    have hL : u * u * (2 * (w ^ 4 + (2 * u) ^ 4)) =
        (u ^ 2 + u ^ 2) * (w ^ 4 + 16 * u ^ 2 * u ^ 2) := by simp [Nat.pow_succ]; grind
    have hR : u * u * G1 ^ 2 = G ^ 2 := by rw [hG1]; simp [Nat.pow_two]; grind
    rw [hL, hR, heq]
  -- 2 ∣ G1^2 => 2 ∣ G1
  have h2G1 : 2 ∣ G1 := by
    have hm : (G1 * G1) % 2 = 0 := by rw [← Nat.pow_two, ← heq1]; omega
    have hG1e : G1 % 2 = 0 := by
      by_cases h0 : G1 % 2 = 0
      · exact h0
      · have h1 : G1 = 2 * (G1 / 2) + 1 := by omega
        rw [h1] at hm; grind
    exact ⟨G1 / 2, by omega⟩
  obtain ⟨z, hz⟩ := h2G1
  have hx4 : w ^ 4 + (2 * u) ^ 4 = 2 * z ^ 2 := by
    have : G1 ^ 2 = 4 * z ^ 2 := by rw [hz]; simp [Nat.pow_two]; grind
    omega
  exact fermat_x4_y4_eq_2z2 hw (by omega) hx4

#print axioms van_luijk_coupled_elliptic_fibration
#print axioms van_luijk_degenerate_sections_and_doubling
#print axioms ZGauss.norm_mul
#print axioms van_luijk_gaussian_norm_factorization
#print axioms fermat_little_prime
#print axioms odd_prime_dvd_sum_sq_mod4
#print axioms even_d_forces_v2_w_eq_1
#print axioms quartic_6_no_nontrivial_solution
#print axioms fermat_x4_y4_eq_2z2
#print axioms fiber_d2_no_nondegenerate_cuboid

end Module24

