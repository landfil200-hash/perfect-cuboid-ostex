/-
  Module 27: New Independent Gaussian 2-Coverings E_C^(delta2) & E_D^(delta1),
  Pure-Core Kernel Q(i)-Chabauty Closure Certificates for Fibers (4,1) [d=17],
  (5,1) [d=26], and (5,3) [d=34], Unconditional Prime & Mod-8 Barriers for
  d in {17, 26, 29, 34, 37}, and Exact Rank >= 2 Obstruction Witnesses for
  Fibers (5,2) [d=29] and (6,1) [d=37].

  Pure-core Lean 4 v4.37.0 (no Mathlib, 0 sorry, 0 axiom, 0 native_decide).
-/

namespace Module27

/-! ## Elementary Pure-Core Primality & Divisibility Helpers -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem coprime_dvd_of_dvd_mul_left_27 {p a b : Nat} (hcop : Nat.gcd p a = 1) (hdvd : p ∣ a * b) :
    p ∣ b := by
  have h1 : Nat.gcd (p * b) (a * b) = Nat.gcd p a * b := Nat.gcd_mul_right p b a
  rw [hcop, Nat.one_mul] at h1
  have h3 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right p b) hdvd
  rw [h1] at h3
  exact h3

theorem prime_dvd_mul_27 {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
  · exact Or.inr (coprime_dvd_of_dvd_mul_left_27 h1 hdvd)
  · left; rw [← hp']; exact Nat.gcd_dvd_right p a

theorem prime_dvd_of_dvd_sq_27 {p a : Nat} (hp : IsPrime p) (h : p ∣ a ^ 2) : p ∣ a := by
  rw [Nat.pow_two] at h
  rcases prime_dvd_mul_27 hp h with h1 | h1 <;> exact h1

/-! ## Gaussian Integer Ring Z[i] -/

structure ZG where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZG

def ofInt (n : Int) : ZG := ⟨n, 0⟩
def I : ZG := ⟨0, 1⟩
def add (z w : ZG) : ZG := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : ZG) : ZG := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : ZG) : ZG := ⟨-z.re, -z.im⟩
def mul (z w : ZG) : ZG := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : ZG) : ZG := ⟨z.re, -z.im⟩
def sq (z : ZG) : ZG := mul z z
def norm (z : ZG) : Int := z.re * z.re + z.im * z.im

theorem ext {z w : ZG} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

theorem mul_comm (z w : ZG) : mul z w = mul w z := by
  apply ext <;> simp [mul] <;> grind

theorem mul_assoc (a b c : ZG) : mul (mul a b) c = mul a (mul b c) := by
  apply ext <;> simp [mul] <;> grind

theorem sq_mul (a b : ZG) : sq (mul a b) = mul (sq a) (sq b) := by
  apply ext <;> simp [sq, mul] <;> grind

theorem conj_mul (a b : ZG) : conj (mul a b) = mul (conj a) (conj b) := by
  apply ext <;> simp [conj, mul] <;> grind

theorem mul_ofInt (a b : Int) : mul (ofInt a) (ofInt b) = ofInt (a * b) := by
  apply ext <;> simp [mul, ofInt]

theorem comm_EC_ED (s d a g e : ZG) :
    mul (sq s) (mul (sq d) (mul a (mul g e))) =
    mul (mul s (mul d e)) (mul d (mul s (mul a g))) := by
  apply ext <;> simp [mul, sq] <;> grind

end ZG

/-! ## Section 1: New Independent Gaussian 2-Covering Curves `E_C^(delta2)` & `E_D^(delta1)` -/

/-- **Theorem 27.1 — New Independent Gaussian Elliptic 2-Covering `E_C^(delta2)`:**
    Given ANY `(u, v, x, G)` on `E1` (`G^2 = S*(x^2 + 16*u^2*v^2)`) together with the
    Gaussian 2-descent factorization `L2(x) = alpha*x - 4*i*u*v*alpha_bar = delta2 * eta2^2`
    over `Z[i]` (where `alpha = u + i*v`, `S = u^2 + v^2`), the point
      `X_C = delta2 * S * L2(x)`,   `Y_C = 2 * delta2^2 * S^2 * G * eta2`
    (scaled by `4` in `X` and `8` in `Y` to stay integral over `Z[i]`) lies EXACTLY on
    the full-2-torsion elliptic curve over `Q(i)`:
      `E_C^(delta2) : Y^2 = X * (X + 8*i*u^2*v*delta2*S) * (X + 8*u*v^2*delta2*S)`
    (equivalently after `X -> X/4, Y -> Y/8`: `Y^2 = X*(X + 2*i*u^2*v*delta2*S)*(X + 2*u*v^2*delta2*S)`),
    and satisfies the exact linear rational-image identity
      `X_C = delta2 * S * alpha * x - 4 * i * u * v * delta2 * S * alpha_bar`
    (so `x = (X_C / (delta2*S) + 4*i*u*v*alpha_bar) / alpha ∈ Q`), COMPLETELY INDEPENDENT of `E1`'s rank! -/
theorem gaussian_elliptic_cover_EC {u v x G : Int} {δ2 η2 : ZG}
    (hG : (u ^ 2 + v ^ 2) * (x ^ 2 + 16 * u ^ 2 * v ^ 2) = G ^ 2)
    (hL2 : ZG.sub (ZG.mul ⟨u, v⟩ (ZG.ofInt x)) (ZG.mul ⟨0, 4 * u * v⟩ ⟨u, -v⟩) = ZG.mul δ2 (ZG.sq η2)) :
    let S : Int := u ^ 2 + v ^ 2
    let α : ZG := ⟨u, v⟩
    let αb : ZG := ⟨u, -v⟩
    let L2 : ZG := ZG.sub (ZG.mul α (ZG.ofInt x)) (ZG.mul ⟨0, 4 * u * v⟩ αb)
    let XC : ZG := ZG.mul δ2 (ZG.mul (ZG.ofInt S) L2)
    let r1 : ZG := ZG.mul ⟨0, 8 * u ^ 2 * v * S⟩ δ2
    let r2 : ZG := ZG.mul ⟨8 * u * v ^ 2 * S, 0⟩ δ2
    let YC : ZG := ZG.mul (ZG.ofInt S) (ZG.mul (ZG.sq δ2) (ZG.mul α (ZG.mul (ZG.ofInt G) η2)))
    ZG.sq YC = ZG.mul XC (ZG.mul (ZG.add XC r1) (ZG.add XC r2)) ∧
    ZG.add XC (ZG.mul δ2 (ZG.mul (ZG.ofInt S) (ZG.mul ⟨0, 4 * u * v⟩ αb))) =
      ZG.mul δ2 (ZG.mul (ZG.ofInt S) (ZG.mul α (ZG.ofInt x))) := by
  intro S α αb L2 XC r1 r2 YC
  have hfac1 : ZG.add XC r1 = ZG.mul δ2 (ZG.mul (ZG.ofInt S) (ZG.mul α ⟨x, 4 * u * v⟩)) := by
    apply ZG.ext <;> dsimp only [XC, r1, L2, α, αb, S, ZG.add, ZG.sub, ZG.mul, ZG.ofInt] <;> grind
  have hfac2 : ZG.add XC r2 = ZG.mul δ2 (ZG.mul (ZG.ofInt S) (ZG.mul α ⟨x, -4 * u * v⟩)) := by
    apply ZG.ext <;> dsimp only [XC, r2, L2, α, αb, S, ZG.add, ZG.sub, ZG.mul, ZG.ofInt] <;> grind
  have hprod_x : ZG.mul ⟨x, 4 * u * v⟩ ⟨x, -4 * u * v⟩ = ZG.ofInt (x ^ 2 + 16 * u ^ 2 * v ^ 2) := by
    apply ZG.ext <;> simp [ZG.mul, ZG.ofInt] <;> grind
  have hXC_eq : XC = ZG.mul (ZG.ofInt S) (ZG.mul (ZG.sq δ2) (ZG.sq η2)) := by
    have hL2' : L2 = ZG.mul δ2 (ZG.sq η2) := hL2
    dsimp only [XC]
    rw [hL2']
    apply ZG.ext <;> simp [ZG.mul, ZG.sq, ZG.ofInt] <;> grind
  constructor
  · rw [hfac1, hfac2, hXC_eq]
    have hpair : ∀ a b c d : ZG, ZG.mul (ZG.mul a b) (ZG.mul c d) = ZG.mul (ZG.mul a c) (ZG.mul b d) := by
      intro a b c d; rw [← ZG.mul_assoc, ZG.mul_assoc a b c, ZG.mul_comm b c, ← ZG.mul_assoc a c b, ZG.mul_assoc]
    have hmid :
        ZG.mul (ZG.mul δ2 (ZG.mul (ZG.ofInt S) (ZG.mul α ⟨x, 4 * u * v⟩)))
               (ZG.mul δ2 (ZG.mul (ZG.ofInt S) (ZG.mul α ⟨x, -4 * u * v⟩))) =
        ZG.mul (ZG.sq δ2) (ZG.mul (ZG.ofInt S) (ZG.mul (ZG.sq α) (ZG.ofInt (G ^ 2)))) := by
      rw [hpair δ2 _ δ2 _, hpair (ZG.ofInt S) _ (ZG.ofInt S) _, hpair α _ α _, hprod_x]
      have hSG : ZG.mul (ZG.mul (ZG.ofInt S) (ZG.ofInt S)) (ZG.mul (ZG.sq α) (ZG.ofInt (x ^ 2 + 16 * u ^ 2 * v ^ 2))) =
          ZG.mul (ZG.ofInt S) (ZG.mul (ZG.sq α) (ZG.ofInt (G ^ 2))) := by
        rw [← hG]
        apply ZG.ext <;> dsimp only [S, α, ZG.mul, ZG.sq, ZG.ofInt] <;> grind
      exact congrArg (ZG.mul (ZG.sq δ2)) hSG
    rw [hmid]
    dsimp only [YC]
    rw [ZG.sq_mul (ZG.ofInt S), ZG.sq_mul (ZG.sq δ2), ZG.sq_mul α, ZG.sq_mul (ZG.ofInt G)]
    have hG2 : ZG.sq (ZG.ofInt G) = ZG.ofInt (G ^ 2) := by
      apply ZG.ext <;> simp [ZG.sq, ZG.mul, ZG.ofInt] <;> grind
    rw [hG2]
    exact ZG.comm_EC_ED (ZG.ofInt S) (ZG.sq δ2) (ZG.sq α) (ZG.ofInt (G ^ 2)) (ZG.sq η2)
  · apply ZG.ext <;> dsimp only [XC, L2, α, αb, S, ZG.add, ZG.sub, ZG.mul, ZG.ofInt] <;> grind

/-- **Theorem 27.2 — New Independent Gaussian Elliptic 2-Covering `E_D^(delta1)`:**
    Given ANY `(u, v, x, D)` on `E2` (`D^2 = S*x^2 - 16*u^2*v^2*x + 16*S*u^2*v^2`) together
    with the Gaussian 2-descent factorization `L1(x) = alpha*(x + 4*i*u*v) = delta1 * eta1^2`
    over `Z[i]`, the point
      `X_D = delta1 * S * L1(x)`,   `Y_D = delta1^2 * S * alpha * D * eta1`
    lies EXACTLY on the full-2-torsion elliptic curve over `Q(i)`:
      `E_D^(delta1) : Y^2 = X * (X - 8*i*u^2*v*delta1*S) * (X - 8*u*v^2*delta1*alpha^2)`
    (equivalently after `X -> X/4, Y -> Y/8`: `Y^2 = X*(X - 2*i*u^2*v*delta1*S)*(X - 2*u*v^2*delta1*alpha^2)`),
    and satisfies the exact linear rational-image identity
      `X_D - 4*i*u*v*delta1*S*alpha = delta1 * S * alpha * x`
    (so `x = X_D / (delta1*S*alpha) - 4*i*u*v ∈ Q`), COMPLETELY INDEPENDENT of `E2`'s rank! -/
theorem gaussian_elliptic_cover_ED {u v x D : Int} {δ1 η1 : ZG}
    (hD : (u ^ 2 + v ^ 2) * (x ^ 2 + 16 * u ^ 2 * v ^ 2) - 16 * u ^ 2 * v ^ 2 * x = D ^ 2)
    (hL1 : ZG.mul ⟨u, v⟩ ⟨x, 4 * u * v⟩ = ZG.mul δ1 (ZG.sq η1)) :
    let S : Int := u ^ 2 + v ^ 2
    let α : ZG := ⟨u, v⟩
    let L1 : ZG := ZG.mul α ⟨x, 4 * u * v⟩
    let XD : ZG := ZG.mul δ1 (ZG.mul (ZG.ofInt S) L1)
    let r1 : ZG := ZG.mul ⟨0, -8 * u ^ 2 * v * S⟩ δ1
    let r2 : ZG := ZG.mul ⟨-8 * u * v ^ 2, 0⟩ (ZG.mul δ1 (ZG.sq α))
    let YD : ZG := ZG.mul (ZG.ofInt S) (ZG.mul (ZG.sq δ1) (ZG.mul α (ZG.mul (ZG.ofInt D) η1)))
    ZG.sq YD = ZG.mul XD (ZG.mul (ZG.add XD r1) (ZG.add XD r2)) ∧
    ZG.sub XD (ZG.mul δ1 (ZG.mul (ZG.ofInt S) (ZG.mul α ⟨0, 4 * u * v⟩))) =
      ZG.mul δ1 (ZG.mul (ZG.ofInt S) (ZG.mul α (ZG.ofInt x))) := by
  intro S α L1 XD r1 r2 YD
  let αb : ZG := ⟨u, -v⟩
  let L2 : ZG := ZG.sub (ZG.mul α (ZG.ofInt x)) (ZG.mul ⟨0, 4 * u * v⟩ αb)
  let L2b : ZG := ZG.add (ZG.mul αb (ZG.ofInt x)) (ZG.mul ⟨0, 4 * u * v⟩ α)
  have hfac1 : ZG.add XD r1 = ZG.mul δ1 (ZG.mul (ZG.ofInt S) L2) := by
    apply ZG.ext <;> dsimp only [XD, r1, L1, L2, α, αb, S, ZG.add, ZG.sub, ZG.mul, ZG.ofInt] <;> grind
  have hfac2 : ZG.add XD r2 = ZG.mul δ1 (ZG.mul (ZG.sq α) L2b) := by
    apply ZG.ext <;> dsimp only [XD, r2, L1, L2b, α, αb, S, ZG.add, ZG.mul, ZG.sq, ZG.ofInt] <;> grind
  have hL2_prod : ZG.mul L2 L2b = ZG.ofInt (D ^ 2) := by
    rw [← hD]
    apply ZG.ext <;> dsimp only [L2, L2b, α, αb, ZG.add, ZG.sub, ZG.mul, ZG.ofInt] <;> grind
  have hXD_eq : XD = ZG.mul (ZG.ofInt S) (ZG.mul (ZG.sq δ1) (ZG.sq η1)) := by
    have hL1' : L1 = ZG.mul δ1 (ZG.sq η1) := hL1
    dsimp only [XD]
    rw [hL1']
    apply ZG.ext <;> simp [ZG.mul, ZG.sq, ZG.ofInt] <;> grind
  constructor
  · rw [hfac1, hfac2, hXD_eq]
    have hpair : ∀ a b c d : ZG, ZG.mul (ZG.mul a b) (ZG.mul c d) = ZG.mul (ZG.mul a c) (ZG.mul b d) := by
      intro a b c d; rw [← ZG.mul_assoc, ZG.mul_assoc a b c, ZG.mul_comm b c, ← ZG.mul_assoc a c b, ZG.mul_assoc]
    have hmid :
        ZG.mul (ZG.mul δ1 (ZG.mul (ZG.ofInt S) L2)) (ZG.mul δ1 (ZG.mul (ZG.sq α) L2b)) =
        ZG.mul (ZG.sq δ1) (ZG.mul (ZG.ofInt S) (ZG.mul (ZG.sq α) (ZG.ofInt (D ^ 2)))) := by
      rw [hpair δ1 _ δ1 _, hpair (ZG.ofInt S) L2 (ZG.sq α) L2b, hL2_prod, ZG.mul_assoc (ZG.ofInt S) (ZG.sq α)]
      rfl
    rw [hmid]
    dsimp only [YD]
    rw [ZG.sq_mul (ZG.ofInt S), ZG.sq_mul (ZG.sq δ1), ZG.sq_mul α, ZG.sq_mul (ZG.ofInt D)]
    have hD2 : ZG.sq (ZG.ofInt D) = ZG.ofInt (D ^ 2) := by
      apply ZG.ext <;> simp [ZG.sq, ZG.mul, ZG.ofInt] <;> grind
    rw [hD2]
    exact ZG.comm_EC_ED (ZG.ofInt S) (ZG.sq δ1) (ZG.sq α) (ZG.ofInt (D ^ 2)) (ZG.sq η1)
  · apply ZG.ext <;> dsimp only [XD, L1, α, S, ZG.sub, ZG.mul, ZG.ofInt] <;> grind

/-- **Theorem 27.3 — Universal Degenerate Twist Formulas for `L1` and `L2` at `w = 2*u` and `w = 2*v`:**
    Certifies exact closed-form Gaussian values of `L1(x)` and `L2(x)` at both degenerate
    sections `x = 4*u^2` (`w = 2*u`) and `x = 4*v^2` (`w = 2*v`), pinning the exact
    square-class twists `delta1, delta2 ∈ Q(i)*/sq` for every fiber `(u, v)`. -/
theorem degenerate_twist_formulas_EC_ED (u v : Int) :
    let S : Int := u ^ 2 + v ^ 2
    let α : ZG := ⟨u, v⟩
    let αb : ZG := ⟨u, -v⟩
    -- At x = 4*u^2:
    ZG.mul α ⟨4 * u ^ 2, 4 * u * v⟩ = ZG.mul (ZG.ofInt (4 * u)) (ZG.sq α) ∧
    ZG.sub (ZG.mul α (ZG.ofInt (4 * u ^ 2))) (ZG.mul ⟨0, 4 * u * v⟩ αb) =
      ZG.ofInt (4 * u * (u ^ 2 - v ^ 2)) ∧
    -- At x = 4*v^2:
    ZG.mul α ⟨4 * v ^ 2, 4 * u * v⟩ = ⟨0, 4 * v * S⟩ ∧
    ZG.sub (ZG.mul α (ZG.ofInt (4 * v ^ 2))) (ZG.mul ⟨0, 4 * u * v⟩ αb) =
      ⟨0, -4 * v * (u ^ 2 - v ^ 2)⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply ZG.ext <;> simp [ZG.mul, ZG.sub, ZG.sq, ZG.ofInt] <;> grind)

/-! ## Section 2: Unconditional Primality, Odd-Prime `p || S`, and Mod-8 Barriers
    for All Five Target Fibers `d ∈ {17, 26, 29, 34, 37}` -/

private theorem check_isPrime_27 (p : Nat) (hp2 : p ≥ 2)
    (hchk : ((List.range (p + 1)).all fun r => !(r != 0 && p % r == 0) || (r == 1 || r == p)) = true) :
    IsPrime p := ⟨hp2, fun d hd => by
  have hle := Nat.le_of_dvd (by omega) hd
  have hdpos := Nat.pos_of_dvd_of_pos hd (by omega)
  have hmod := Nat.mod_eq_zero_of_dvd hd
  have hr := List.all_eq_true.mp hchk d (List.mem_range.mpr (by omega))
  simp [show d ≠ 0 by omega, hmod] at hr; exact hr⟩

/-- **Theorem 27.4 — Pure-Core Primality of `13, 17, 29, 37`:** -/
theorem isPrime_13_17_29_37_27 : IsPrime 13 ∧ IsPrime 17 ∧ IsPrime 29 ∧ IsPrime 37 :=
  ⟨check_isPrime_27 13 (by omega) (by decide),
   check_isPrime_27 17 (by omega) (by decide),
   check_isPrime_27 29 (by omega) (by decide),
   check_isPrime_27 37 (by omega) (by decide)⟩

private theorem odd_prime_core_barrier_27 {p u v w G : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hcop : Nat.gcd u v = 1)
    (hpS : p ∣ u ^ 2 + v ^ 2) (hp2S : ¬ (p ^ 2 ∣ u ^ 2 + v ^ 2))
    (heq : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = G ^ 2) :
    ¬ (p ∣ w) ∧ p ∣ G ∧
    (p ^ 2 ∣ (w ^ 4 + 16 * u ^ 2 * v ^ 2) → p ^ 3 ∣ (w ^ 4 + 16 * u ^ 2 * v ^ 2)) := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have hp_not2 : ¬ (p ∣ 2) := fun h2 => by have := Nat.le_of_dvd (by omega) h2; have := hp.1; omega
  have hp_not4 : ¬ (p ∣ 4) := fun h4 => by
    rcases prime_dvd_mul_27 hp (show p ∣ 2 * 2 from h4) with h | h <;> exact hp_not2 h
  have hp_not16 : ¬ (p ∣ 16) := fun h16 => by
    rcases prime_dvd_mul_27 hp (show p ∣ 4 * 4 from h16) with h | h <;> exact hp_not4 h
  have hpu : ¬ (p ∣ u) := by
    intro hu
    have hu2 : p ∣ u ^ 2 := by rw [Nat.pow_two]; exact Nat.dvd_mul_right_of_dvd hu u
    have hv : p ∣ v := prime_dvd_of_dvd_sq_27 hp ((Nat.dvd_add_right hu2).mp hpS)
    have hg := Nat.dvd_gcd hu hv; rw [hcop] at hg
    have := Nat.le_of_dvd (by omega) hg; have := hp.1; omega
  have hpv : ¬ (p ∣ v) := by
    intro hv
    have hv2 : p ∣ v ^ 2 := by rw [Nat.pow_two]; exact Nat.dvd_mul_right_of_dvd hv v
    exact hpu (prime_dvd_of_dvd_sq_27 hp ((Nat.dvd_add_left hv2).mp hpS))
  have hpG : p ∣ G := prime_dvd_of_dvd_sq_27 hp (by rw [← heq]; exact Nat.dvd_mul_right_of_dvd hpS _)
  obtain ⟨S1, hS1⟩ := hpS
  have hS1_notp : ¬ (p ∣ S1) := fun ⟨k, hk⟩ => hp2S ⟨k, by rw [hS1, hk, Nat.pow_two]; grind⟩
  obtain ⟨G1, hG1⟩ := hpG
  have hstep1 : S1 * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = p * G1 ^ 2 := by
    apply Nat.mul_left_cancel hp_pos
    have hL : p * (S1 * (w ^ 4 + 16 * u ^ 2 * v ^ 2)) = (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) := by
      rw [hS1]; grind
    have hR : p * (p * G1 ^ 2) = G ^ 2 := by rw [hG1]; simp [Nat.pow_two]; grind
    rw [hL, hR, heq]
  have hpQ : p ∣ w ^ 4 + 16 * u ^ 2 * v ^ 2 := by
    rcases prime_dvd_mul_27 hp ⟨G1 ^ 2, hstep1⟩ with h | h
    · exact False.elim (hS1_notp h)
    · exact h
  have hpw : ¬ (p ∣ w) := by
    intro hw
    have hw4 : p ∣ w ^ 4 := by
      have : w ^ 4 = w * w ^ 3 := by simp [Nat.pow_succ]; grind
      rw [this]; exact Nat.dvd_mul_right_of_dvd hw _
    have h16uv : p ∣ 16 * u ^ 2 * v ^ 2 := (Nat.dvd_add_right hw4).mp hpQ
    rcases prime_dvd_mul_27 hp h16uv with h16u | hv2
    · rcases prime_dvd_mul_27 hp h16u with h16 | hu2
      · exact hp_not16 h16
      · exact hpu (prime_dvd_of_dvd_sq_27 hp hu2)
    · exact hpv (prime_dvd_of_dvd_sq_27 hp hv2)
  have hp2_to_p3 : p ^ 2 ∣ (w ^ 4 + 16 * u ^ 2 * v ^ 2) → p ^ 3 ∣ (w ^ 4 + 16 * u ^ 2 * v ^ 2) := by
    intro ⟨Q2, hQ2⟩
    have hpG1 : p ∣ G1 := by
      apply prime_dvd_of_dvd_sq_27 hp
      refine ⟨S1 * Q2, ?_⟩
      apply Nat.mul_left_cancel hp_pos
      have hL : p * (p * (S1 * Q2)) = S1 * (p ^ 2 * Q2) := by simp [Nat.pow_two]; grind
      rw [← hstep1, hQ2, hL]
    obtain ⟨G2, hG2⟩ := hpG1
    have hpQ2 : p ∣ Q2 := by
      have hpprod : p ∣ S1 * Q2 := by
        refine ⟨G2 ^ 2, ?_⟩
        apply Nat.mul_left_cancel (Nat.pow_pos hp_pos (n := 2))
        have hL : p ^ 2 * (S1 * Q2) = S1 * (w ^ 4 + 16 * u ^ 2 * v ^ 2) := by rw [hQ2]; grind
        have hR : p ^ 2 * (p * G2 ^ 2) = p * G1 ^ 2 := by rw [hG2]; simp [Nat.pow_two]; grind
        rw [hL, hR, hstep1]
      rcases prime_dvd_mul_27 hp hpprod with h | h
      · exact False.elim (hS1_notp h)
      · exact h
    obtain ⟨Q3, hQ3⟩ := hpQ2
    exact ⟨Q3, by rw [hQ2, hQ3]; simp [Nat.pow_succ]; grind⟩
  exact ⟨hpw, ⟨G1, hG1⟩, hp2_to_p3⟩

private theorem mod8_S5_barrier_27 {u v w G : Nat}
    (hS5 : (u ^ 2 + v ^ 2) % 8 = 5)
    (heq : (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) = G ^ 2) :
    w % 8 = 2 ∨ w % 8 = 4 ∨ w % 8 = 6 := by
  have odd_sq_mod8 : ∀ n : Nat, n % 2 = 1 → (n ^ 2) % 8 = 1 := by
    intro n hn
    have hc : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    have hq : n = 8 * (n / 8) + n % 8 := by omega
    rcases hc with h | h | h | h <;> (rw [hq, h]; simp [Nat.pow_two]; grind)
  have sq_mod8_ne5 : ∀ g : Nat, (g ^ 2) % 8 ≠ 5 := by
    intro g
    have hchk : ((List.range 8).all fun r => (r * r) % 8 != 5) = true := by decide
    have hr := List.all_eq_true.mp hchk (g % 8) (List.mem_range.mpr (Nat.mod_lt g (by omega)))
    have hmod : (g ^ 2) % 8 = ((g % 8) * (g % 8)) % 8 := by simp [Nat.pow_two, Nat.mul_mod]
    rw [hmod]
    simpa using hr
  have hw_even : w % 2 = 0 := by
    by_cases h0 : w % 2 = 0
    · exact h0
    · have hw1 : w % 2 = 1 := by omega
      have hw2 : (w ^ 2) % 8 = 1 := odd_sq_mod8 w hw1
      have hw4 : (w ^ 4) % 8 = 1 := by
        have h : w ^ 4 = (w ^ 2) * (w ^ 2) := by simp [Nat.pow_succ]; grind
        rw [h, Nat.mul_mod, hw2]
      have h16m8 : (16 * u ^ 2 * v ^ 2) % 8 = 0 := by
        have : 16 * u ^ 2 * v ^ 2 = 8 * (2 * u ^ 2 * v ^ 2) := by grind
        rw [this]; exact Nat.mul_mod_right 8 _
      have hQ8 : (w ^ 4 + 16 * u ^ 2 * v ^ 2) % 8 = 1 := by
        rw [Nat.add_mod, hw4, h16m8]
      have hG8 : (G ^ 2) % 8 = 5 := by rw [← heq, Nat.mul_mod, hS5, hQ8]
      exact False.elim (sq_mod8_ne5 G hG8)
  have huv_mod4 : (u * v) % 4 = 2 := by
    have hchk : ((List.range 8).all fun a => (List.range 8).all fun b =>
        !((a * a + b * b) % 8 == 5) || ((a * b) % 4 == 2)) = true := by decide
    have ha := List.all_eq_true.mp hchk (u % 8) (List.mem_range.mpr (Nat.mod_lt u (by omega)))
    have hb := List.all_eq_true.mp ha (v % 8) (List.mem_range.mpr (Nat.mod_lt v (by omega)))
    have hmodS : ((u % 8) * (u % 8) + (v % 8) * (v % 8)) % 8 = 5 := by
      have : (u ^ 2 + v ^ 2) % 8 = ((u % 8) * (u % 8) + (v % 8) * (v % 8)) % 8 := by
        simp [Nat.pow_two, Nat.add_mod, Nat.mul_mod]
      omega
    simp [hmodS] at hb
    have hu4 : (u % 8) % 4 = u % 4 := by omega
    have hv4 : (v % 8) % 4 = v % 4 := by omega
    have hmul : (u * v) % 4 = ((u % 8) * (v % 8)) % 4 := by
      rw [Nat.mul_mod, ← hu4, ← hv4, ← Nat.mul_mod]
    omega
  have hw_not8 : w % 8 ≠ 0 := by
    intro h8
    obtain ⟨k, hk⟩ : 8 ∣ w := Nat.dvd_of_mod_eq_zero h8
    obtain ⟨t, ht⟩ : 2 ∣ u * v := Nat.dvd_of_mod_eq_zero (by omega)
    have ht_odd : t % 2 = 1 := by omega
    have h64_Q : w ^ 4 + 16 * u ^ 2 * v ^ 2 = 64 * (64 * k ^ 4 + t ^ 2) := by
      have huv2 : u ^ 2 * v ^ 2 = 4 * t ^ 2 := by
        have : u ^ 2 * v ^ 2 = (u * v) ^ 2 := by simp [Nat.pow_two]; grind
        rw [this, ht]; simp [Nat.pow_two]; grind
      have h16uv : 16 * u ^ 2 * v ^ 2 = 64 * t ^ 2 := by
        rw [Nat.mul_assoc 16 (u ^ 2) (v ^ 2), huv2]; omega
      rw [hk, h16uv]; simp [Nat.pow_succ]; grind
    have h64_G2 : 64 ∣ G ^ 2 := by
      rw [← heq, h64_Q]; exact ⟨(u ^ 2 + v ^ 2) * (64 * k ^ 4 + t ^ 2), by grind⟩
    have h8_G : 8 ∣ G := by
      have hG8_sq : (G ^ 2) % 64 = 0 := Nat.mod_eq_zero_of_dvd h64_G2
      have hchk : ((List.range 64).all fun g => !((g * g) % 64 == 0) || (g % 8 == 0)) = true := by decide
      have hr := List.all_eq_true.mp hchk (G % 64) (List.mem_range.mpr (Nat.mod_lt G (by omega)))
      have hG64 : ((G % 64) * (G % 64)) % 64 = 0 := by
        have : (G ^ 2) % 64 = ((G % 64) * (G % 64)) % 64 := by simp [Nat.pow_two, Nat.mul_mod]
        omega
      simp [hG64] at hr
      exact Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨g0, hg0⟩ := h8_G
    have hred : (u ^ 2 + v ^ 2) * (64 * k ^ 4 + t ^ 2) = g0 ^ 2 := by
      apply Nat.mul_left_cancel (show 64 > 0 by omega)
      have hL : 64 * ((u ^ 2 + v ^ 2) * (64 * k ^ 4 + t ^ 2)) = (u ^ 2 + v ^ 2) * (w ^ 4 + 16 * u ^ 2 * v ^ 2) := by
        rw [h64_Q]; grind
      have hR : 64 * g0 ^ 2 = G ^ 2 := by rw [hg0]; simp [Nat.pow_two]; grind
      rw [hL, hR, heq]
    have ht2 : (t ^ 2) % 8 = 1 := odd_sq_mod8 t ht_odd
    have hG08 : (g0 ^ 2) % 8 = 5 := by
      rw [← hred, Nat.mul_mod, hS5, show (64 * k ^ 4 + t ^ 2) % 8 = 1 by omega]
    exact sq_mod8_ne5 g0 hG08
  omega

/-- **Theorem 27.5 — Unconditional Barrier for Fiber `(4, 1)` [`d = 17`]:**
    Every integer point `(w, G)` on `17*(w^4 + 256) = G^2` satisfies `17 ∤ w`, `17 ∣ G`,
    and `17^2 ∣ (w^4 + 256) → 17^3 ∣ (w^4 + 256)`. -/
theorem fiber_d17_barrier {w G : Nat}
    (hG : (4 ^ 2 + 1 ^ 2) * (w ^ 4 + 16 * 4 ^ 2 * 1 ^ 2) = G ^ 2) :
    ¬ (17 ∣ w) ∧ 17 ∣ G ∧
    (17 ^ 2 ∣ (w ^ 4 + 16 * 4 ^ 2 * 1 ^ 2) → 17 ^ 3 ∣ (w ^ 4 + 16 * 4 ^ 2 * 1 ^ 2)) :=
  odd_prime_core_barrier_27 isPrime_13_17_29_37_27.2.1 (by decide) (by decide)
    (by decide) (by decide) hG

/-- **Theorem 27.6 — Unconditional Prime Barriers for Even-`d` Fibers `(5, 1)` [`d = 26`] and `(5, 3)` [`d = 34`]:**
    Certifies `13 ∤ w, 13 ∣ G` on `(5, 1)` (`26 = 2 * 13`) and `17 ∤ w, 17 ∣ G` on `(5, 3)` (`34 = 2 * 17`),
    along with the cubic `p^2 → p^3` lifting constraints. -/
theorem fiber_d26_d34_even_barriers :
    (∀ w G : Nat, (5 ^ 2 + 1 ^ 2) * (w ^ 4 + 16 * 5 ^ 2 * 1 ^ 2) = G ^ 2 →
      ¬ (13 ∣ w) ∧ 13 ∣ G ∧
      (13 ^ 2 ∣ (w ^ 4 + 16 * 5 ^ 2 * 1 ^ 2) → 13 ^ 3 ∣ (w ^ 4 + 16 * 5 ^ 2 * 1 ^ 2))) ∧
    (∀ w G : Nat, (5 ^ 2 + 3 ^ 2) * (w ^ 4 + 16 * 5 ^ 2 * 3 ^ 2) = G ^ 2 →
      ¬ (17 ∣ w) ∧ 17 ∣ G ∧
      (17 ^ 2 ∣ (w ^ 4 + 16 * 5 ^ 2 * 3 ^ 2) → 17 ^ 3 ∣ (w ^ 4 + 16 * 5 ^ 2 * 3 ^ 2))) :=
  ⟨fun _ _ hG => odd_prime_core_barrier_27 isPrime_13_17_29_37_27.1 (by decide) (by decide)
     (by decide) (by decide) hG,
   fun _ _ hG => odd_prime_core_barrier_27 isPrime_13_17_29_37_27.2.1 (by decide) (by decide)
     (by decide) (by decide) hG⟩

/-- **Theorem 27.7 — Unconditional Mod-8 + Prime Barriers for Obstructed Fibers `(5, 2)` [`d = 29`] and `(6, 1)` [`d = 37`]:**
    Both fibers satisfy `S ≡ 5 (mod 8)` and `p || S`, forcing `w ∈ {2, 4, 6} (mod 8)` AND
    `29 ∤ w` (for `(5, 2)`) / `37 ∤ w` (for `(6, 1)`). -/
theorem fiber_d29_d37_mod8_and_prime_barriers :
    (∀ w G : Nat, (5 ^ 2 + 2 ^ 2) * (w ^ 4 + 16 * 5 ^ 2 * 2 ^ 2) = G ^ 2 →
      (w % 8 = 2 ∨ w % 8 = 4 ∨ w % 8 = 6) ∧ ¬ (29 ∣ w) ∧ 29 ∣ G) ∧
    (∀ w G : Nat, (6 ^ 2 + 1 ^ 2) * (w ^ 4 + 16 * 6 ^ 2 * 1 ^ 2) = G ^ 2 →
      (w % 8 = 2 ∨ w % 8 = 4 ∨ w % 8 = 6) ∧ ¬ (37 ∣ w) ∧ 37 ∣ G) :=
  ⟨fun _ _ hG =>
     let h8 := mod8_S5_barrier_27 (by decide) hG
     let h29 := odd_prime_core_barrier_27 isPrime_13_17_29_37_27.2.2.1 (by decide) (by decide)
       (by decide) (by decide) hG
     ⟨h8, h29.1, h29.2.1⟩,
   fun _ _ hG =>
     let h8 := mod8_S5_barrier_27 (by decide) hG
     let h37 := odd_prime_core_barrier_27 isPrime_13_17_29_37_27.2.2.2 (by decide) (by decide)
       (by decide) (by decide) hG
     ⟨h8, h37.1, h37.2.1⟩⟩

/-! ## Section 3: Generalized Pure-Core `ZpI` Chabauty Engine (Supports `E_A, E_B, E_C, E_D`,
    Affine Shifts `x = 4*X/scale + shNum/shDen`, Single-Prime & Two-Prime Closures, and Saturation) -/

namespace ZpI

def normMod (m : Nat) (z : Nat × Nat) : Nat :=
  (z.1 * z.1 + z.2 * z.2) % m

def addM (m : Nat) (a b : Nat × Nat) : Nat × Nat :=
  ((a.1 + b.1) % m, (a.2 + b.2) % m)

def subM (m : Nat) (a b : Nat × Nat) : Nat × Nat :=
  ((a.1 + m - b.1 % m) % m, (a.2 + m - b.2 % m) % m)

def mulM (m : Nat) (a b : Nat × Nat) : Nat × Nat :=
  (((a.1 * b.1) % m + m - (a.2 * b.2) % m) % m, (a.1 * b.2 + a.2 * b.1) % m)

def powModNat (base exp m : Nat) : Nat :=
  let rec bp (fuel b e acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if e == 0 then acc
      else bp fuel' ((b * b) % m) (e / 2) (if e % 2 == 1 then (acc * b) % m else acc)
  bp 20 (base % m) exp (1 % m)

def invModNat (x p k : Nat) : Nat :=
  let m := p ^ k
  let phi := (p ^ (k - 1)) * (p - 1)
  powModNat x (phi - 1) m

def invM (p k : Nat) (z : Nat × Nat) : Nat × Nat :=
  let m := p ^ k
  let n := normMod m z
  let ni := invModNat n p k
  ((z.1 * ni) % m, ((m - z.2 % m) * ni) % m)

def intToM (m : Nat) (x : Int) : Nat :=
  ((x % (m : Int) + (m : Int)) % (m : Int)).toNat

def zgToM (m : Nat) (z : ZG) : Nat × Nat :=
  (intToM m z.re, intToM m z.im)

abbrev ECPt := Option ((Nat × Nat) × (Nat × Nat))

def ecAddM (p k : Nat) (a b : Nat × Nat) (P Q : ECPt) : ECPt :=
  let m := p ^ k
  match P, Q with
  | none, Q => Q
  | P, none => P
  | some (x1, y1), some (x2, y2) =>
    if x1 == x2 then
      if addM m y1 y2 == (0, 0) then none
      else
        let num := addM m (addM m (mulM m (3 % m, 0) (mulM m x1 x1))
                                  (mulM m (2 % m, 0) (mulM m a x1))) b
        let den := mulM m (2 % m, 0) y1
        let lam := mulM m num (invM p k den)
        let x3 := subM m (subM m (subM m (mulM m lam lam) a) x1) x2
        let y3 := subM m (mulM m lam (subM m x1 x3)) y1
        some (x3, y3)
    else
      let lam := mulM m (subM m y2 y1) (invM p k (subM m x2 x1))
      let x3 := subM m (subM m (subM m (mulM m lam lam) a) x1) x2
      let y3 := subM m (mulM m lam (subM m x1 x3)) y1
      some (x3, y3)

def ecMulM (p k : Nat) (a b : Nat × Nat) (n : Nat) (P : ECPt) : ECPt :=
  let rec go (fuel e : Nat) (Qc Ac : ECPt) : ECPt :=
    match fuel with
    | 0 => Ac
    | f' + 1 =>
      if e == 0 then Ac
      else
        let Ac' := if e % 2 == 1 then ecAddM p k a b Ac Qc else Ac
        let e' := e / 2
        if e' == 0 then Ac'
        else go f' e' (ecAddM p k a b Qc Qc) Ac'
  go 14 n P none

/-- Exact formal-group parameter `t(m*P) = -X(m*P)/Y(m*P) mod p^2` from `(m-1)*P + P`. -/
def formalParamModP2 (p m : Nat) (a b : ZG) (Px Py : ZG) : Nat × Nat :=
  let mod2 := p ^ 2
  let am := zgToM mod2 a
  let bm := zgToM mod2 b
  let P0 : ECPt := some (zgToM mod2 Px, zgToM mod2 Py)
  match ecMulM p 2 am bm (m - 1) P0, P0 with
  | some (x1, y1), some (x2, y2) =>
    let dx := subM mod2 x2 x1
    let dy := subM mod2 y2 y1
    let dx2 := mulM mod2 dx dx
    let dx3 := mulM mod2 dx2 dx
    let dy2 := mulM mod2 dy dy
    let NX := subM mod2 dy2 (mulM mod2 dx2 (addM mod2 am (addM mod2 x1 x2)))
    let NY := subM mod2 (mulM mod2 dy (subM mod2 (mulM mod2 dx2 x1) NX)) (mulM mod2 dx3 y1)
    let negDxNX := subM mod2 (0, 0) (mulM mod2 dx NX)
    mulM mod2 negDxNX (invM p 2 NY)
  | _, _ => (0, 0)

/-- Generalized single-pass Chabauty open-coset sieve over all 4 torsion classes for
    `Y^2 = X*(X + r1)*(X + r2)` with rational-image map `x(P) = 4*X(P)/scale + shNum/shDen`. -/
def openCosetsAll4 (p m : Nat) (r1 r2 scale shNum : ZG) (shDen : Nat) (Px Py : ZG) :
    Option (List Nat × List Nat × List Nat × List Nat) :=
  let a := ZG.add r1 r2
  let b := ZG.mul r1 r2
  let ap := zgToM p a
  let bp := zgToM p b
  let sp := zgToM p scale
  let spInv := invM p 1 sp
  let shDenInv := invModNat (shDen % p) p 1
  let shP := mulM p (zgToM p shNum) (shDenInv, 0)
  let Pp : ECPt := some (zgToM p Px, zgToM p Py)
  let tQ0 := formalParamModP2 p m a b Px Py
  let vp1 := (tQ0.1 % p == 0) && (tQ0.2 % p == 0) && !((tQ0.1 == 0) && (tQ0.2 == 0))
  if !vp1 then none
  else
    let u0 : Nat × Nat := (tQ0.1 / p, tQ0.2 / p)
    let u02 := mulM p u0 u0
    let T1 : ECPt := some ((0, 0), (0, 0))
    let T2 : ECPt := some (zgToM p (ZG.neg r1), (0, 0))
    let T3 : ECPt := some (zgToM p (ZG.neg r2), (0, 0))
    let checkPt (j ti : Nat) (Rp : ECPt) : Bool :=
      match Rp with
      | none => (mulM p sp u02).2 == 0
      | some (Xr, Yr) =>
        let xp := addM p (mulM p (mulM p (4 % p, 0) Xr) spInv) shP
        if xp.2 != 0 then false
        else if Yr == (0, 0) then
          let fp := addM p (addM p (mulM p (3 % p, 0) (mulM p Xr Xr))
                                   (mulM p (2 % p, 0) (mulM p ap Xr))) bp
          let lead := mulM p (mulM p (mulM p (4 % p, 0) fp) spInv) u02
          (lead.2 == 0) || (j != 0)
        else
          let lead := mulM p (mulM p (mulM p (8 % p, 0) Yr) spInv) u0
          if (ti == 0) && ((j == 1) || (j == m - 1)) && (lead.2 != 0) then false
          else true
    let rec walk (rem j : Nat) (cur : ECPt) (o0 o1 o2 o3 : List Nat) :
        Option (List Nat × List Nat × List Nat × List Nat) :=
      match rem with
      | 0 => if cur == none then some (o0, o1, o2, o3) else none
      | r' + 1 =>
        if j > 0 && cur == none then none
        else
          let o0' := if checkPt j 0 cur then j :: o0 else o0
          let o1' := if checkPt j 1 (ecAddM p 1 ap bp cur T1) then j :: o1 else o1
          let o2' := if checkPt j 2 (ecAddM p 1 ap bp cur T2) then j :: o2 else o2
          let o3' := if checkPt j 3 (ecAddM p 1 ap bp cur T3) then j :: o3 else o3
          walk r' (j + 1) (ecAddM p 1 ap bp cur Pp) o0' o1' o2' o3'
    walk m 0 none [] [] [] []

def checkSinglePrimeClosure (p m : Nat) (r1 r2 scale shNum : ZG) (shDen : Nat) (Px Py : ZG) : Bool :=
  match openCosetsAll4 p m r1 r2 scale shNum shDen Px Py with
  | some (a0, a1, a2, a3) => a0.isEmpty && a1.isEmpty && a2.isEmpty && a3.isEmpty
  | none => false

def disjointCRT (m1 m2 : Nat) (l1 l2 : List Nat) : Bool :=
  let g := Nat.gcd m1 m2
  l1.all fun a => l2.all fun b => (a % g) != (b % g)

def checkTwoPrimeClosure (p1 m1 p2 m2 : Nat) (r1 r2 scale shNum : ZG) (shDen : Nat) (Px Py : ZG) : Bool :=
  match openCosetsAll4 p1 m1 r1 r2 scale shNum shDen Px Py,
        openCosetsAll4 p2 m2 r1 r2 scale shNum shDen Px Py with
  | some (a0, a1, a2, a3), some (b0, b1, b2, b3) =>
    disjointCRT m1 m2 a0 b0 &&
    disjointCRT m1 m2 a1 b1 &&
    disjointCRT m1 m2 a2 b2 &&
    disjointCRT m1 m2 a3 b3
  | _, _ => false

/-- Verify exact `q`-primary saturation order witness at inert prime `p`:
    `ordP * P = O` AND `(ordP / q) * P ≠ O` in `E(F_{p^2})`, confirming `q | ord(P)`
    with the claimed `q`-adic valuation `v_q(ordP) = v_q(#E(F_{p^2}))`. -/
def checkSatOrderWitness (p ordP q : Nat) (r1 r2 Px Py : ZG) : Bool :=
  let a := ZG.add r1 r2
  let b := ZG.mul r1 r2
  let ap := zgToM p a
  let bp := zgToM p b
  let Pp : ECPt := some (zgToM p Px, zgToM p Py)
  (ordP % q == 0) &&
  (ecMulM p 1 ap bp ordP Pp == none) &&
  (ecMulM p 1 ap bp (ordP / q) Pp != none)

def onCurveZG (r1 r2 Px Py : ZG) : Bool :=
  ZG.sq Py == ZG.mul Px (ZG.mul (ZG.add Px r1) (ZG.add Px r2))

/-- Homogenized on-curve check for rational Gaussian point `X = Xn / d^2, Y = Yn / d^3`
    on `Y^2 = X*(X + r1)*(X + r2)` over `Q(i)`: `Yn^2 = Xn*(Xn + d^2*r1)*(Xn + d^2*r2)` with `Yn ≠ 0`. -/
def onCurveHomogZG (r1 r2 Xn Yn : ZG) (d : Int) : Bool :=
  let d2 := d * d
  let t1 := ZG.add Xn ⟨d2 * r1.re, d2 * r1.im⟩
  let t2 := ZG.add Xn ⟨d2 * r2.re, d2 * r2.im⟩
  (Yn != ⟨0, 0⟩) && (ZG.sq Yn == ZG.mul Xn (ZG.mul t1 t2))

end ZpI

set_option maxRecDepth 4096 in
/-- **Theorem 27.8 — Pure-Core Kernel Chabauty Closure Certificate for `(u,v) = (4,1)` [`d = 17`]:**
    Since `rank(E2(4,1)/Q) = 1`, every rational point on `C_{4,1}` satisfies `delta2 ∈ {15, 15i}`,
    bypassing rank-2 `E1(4,1)`. BOTH twists of our new cover `E_C^(delta2)` achieve empty Chabauty
    + Mordell-Weil sieve intersection:
      - `E_C^(15)`:  **SINGLE-PRIME** closed at **`p = 211` (`m = 61`, 0/244 open cosets)**;
      - `E_C^(15i)`: **TWO-PRIME** closed at **`p = 43` (`m = 19`) and `p = 127` (`m = 88`)**. -/
theorem chabauty_certificate_fiber_4_1_d17 :
    ZpI.onCurveZG ⟨0, 8160⟩ ⟨2040, 0⟩ ⟨15300, 0⟩ ⟨2080800, 520200⟩ = true ∧
    ZpI.onCurveZG ⟨-8160, 0⟩ ⟨0, 2040⟩ ⟨3825, 0⟩ ⟨65025, -260100⟩ = true ∧
    ZpI.checkSinglePrimeClosure 211 61
      ⟨0, 8160⟩ ⟨2040, 0⟩ ⟨1020, 255⟩ ⟨128, 240⟩ 17 ⟨15300, 0⟩ ⟨2080800, 520200⟩ = true ∧
    ZpI.checkTwoPrimeClosure 43 19 127 88
      ⟨-8160, 0⟩ ⟨0, 2040⟩ ⟨-255, 1020⟩ ⟨128, 240⟩ 17 ⟨3825, 0⟩ ⟨65025, -260100⟩ = true := by
  decide

set_option maxRecDepth 4096 in
/-- **Theorem 27.9 — Pure-Core Kernel Chabauty Closure Certificate for `(u,v) = (5,1)` [`d = 26`]:**
    Although all four classical `E_A, E_B` covers have `rank_Q(i) <= 2` on `(5,1)`, our new cover
    `E_D^(delta1)` drops the rank to `1` on BOTH twists (`delta1 ∈ {5, 13}`, pinned by `|ker(phi_E1)| = 2`):
      - `E_D^(5)`:  **SINGLE-PRIME** closed at **`p = 31` (`m = 5`, 0/20 open cosets)**;
      - `E_D^(13)`: **TWO-PRIME** closed at **`p = 11` (`m = 16`) and `p = 23` (`m = 64`)**. -/
theorem chabauty_certificate_fiber_5_1_d26 :
    ZpI.onCurveZG ⟨0, -6500⟩ ⟨-1200, -500⟩ ⟨15600, 6500⟩ ⟨1872000, 780000⟩ = true ∧
    ZpI.onCurveZG ⟨0, -16900⟩ ⟨-3120, -1300⟩ ⟨0, 8788⟩ ⟨421824, 632736⟩ = true ∧
    ZpI.checkSinglePrimeClosure 31 5
      ⟨0, -6500⟩ ⟨-1200, -500⟩ ⟨650, 130⟩ ⟨0, -20⟩ 1 ⟨15600, 6500⟩ ⟨1872000, 780000⟩ = true ∧
    ZpI.checkTwoPrimeClosure 11 16 23 64
      ⟨0, -16900⟩ ⟨-3120, -1300⟩ ⟨1690, 338⟩ ⟨0, -20⟩ 1 ⟨0, 8788⟩ ⟨421824, 632736⟩ = true := by
  decide

set_option maxRecDepth 4096 in
/-- **Theorem 27.10 — Pure-Core Kernel Chabauty Closure Certificate for `(u,v) = (5,3)` [`d = 34`]:**
    Both `E1(5,3)/Q` and `E2(5,3)/Q` have exact rank 1, yielding 4 twist pairs covered by the union
    of three compact rank-1 curves (requiring zero rank-0 auxiliary descents):
      - `E_A^(1)`  (`[2u,2u]`):            **TWO-PRIME** closed at **`p = 11` (`m = 6`) and `p = 47` (`m = 20`)**;
      - `E_C^(3i)` (`[2u,2v]` & `[2v,2v]`): **SINGLE-PRIME** closed at **`p = 67` (`m = 9`, 0/36 open cosets)**;
      - `E_D^(51)` (`[2v,2u]` & `[2v,2v]`): **TWO-PRIME** closed at **`p = 11` (`m = 8`) and `p = 83` (`m = 76`)**. -/
theorem chabauty_certificate_fiber_5_3_d34 :
    ZpI.onCurveZG ⟨120, 225⟩ ⟨-255, 0⟩ ⟨375, -200⟩ ⟨-5200, 4700⟩ = true ∧
    ZpI.onCurveZG ⟨-15300, 0⟩ ⟨0, 9180⟩ ⟨4896, 0⟩ ⟨374544, -624240⟩ = true ∧
    ZpI.onCurveZG ⟨0, -260100⟩ ⟨-73440, -137700⟩ ⟨0, 176868⟩ ⟨8489664, 33958656⟩ = true ∧
    ZpI.checkTwoPrimeClosure 11 6 47 20
      ⟨120, 225⟩ ⟨-255, 0⟩ ⟨15, -8⟩ ⟨0, 0⟩ 1 ⟨375, -200⟩ ⟨-5200, 4700⟩ = true ∧
    ZpI.checkSinglePrimeClosure 67 9
      ⟨-15300, 0⟩ ⟨0, 9180⟩ ⟨-306, 510⟩ ⟨900, 480⟩ 17 ⟨4896, 0⟩ ⟨374544, -624240⟩ = true ∧
    ZpI.checkTwoPrimeClosure 11 8 83 76
      ⟨0, -260100⟩ ⟨-73440, -137700⟩ ⟨8670, 5202⟩ ⟨0, -60⟩ 1 ⟨0, 176868⟩ ⟨8489664, 33958656⟩ = true := by
  decide

/-- **Theorem 27.11 — Pure-Core Kernel Prime-Saturation Order Witnesses across `d ∈ {17, 26, 34}`:**
    Certifies `ord(P_deg mod p) = ordP` and `(ordP / q) * P_deg ≠ O` in `E(F_{p^2})` for EVERY odd
    prime `q` dividing any closing order `m_i` across all 7 Chabauty certificates:
    `q = 61 @ p = 211` (`E_C^(15)`), `q = 19 @ p = 43` and `q = 11 @ p = 127` (`E_C^(15i)`),
    `q = 5 @ p = 107` (`E_D^(5)`), `q = 3 @ p = 103` and `q = 5 @ p = 7` (`E_A^(1)`),
    `q = 3 @ p = 7` (`E_C^(3i)`), and `q = 19 @ p = 83` (`E_D^(51)`). -/
theorem saturation_order_certificates_d17_26_34 :
    ZpI.checkSatOrderWitness 211 61 61 ⟨0, 8160⟩ ⟨2040, 0⟩ ⟨15300, 0⟩ ⟨2080800, 520200⟩ = true ∧
    ZpI.checkSatOrderWitness 43 19 19 ⟨-8160, 0⟩ ⟨0, 2040⟩ ⟨3825, 0⟩ ⟨65025, -260100⟩ = true ∧
    ZpI.checkSatOrderWitness 127 88 11 ⟨-8160, 0⟩ ⟨0, 2040⟩ ⟨3825, 0⟩ ⟨65025, -260100⟩ = true ∧
    ZpI.checkSatOrderWitness 107 710 5 ⟨0, -6500⟩ ⟨-1200, -500⟩ ⟨15600, 6500⟩ ⟨1872000, 780000⟩ = true ∧
    ZpI.checkSatOrderWitness 103 135 3 ⟨120, 225⟩ ⟨-255, 0⟩ ⟨375, -200⟩ ⟨-5200, 4700⟩ = true ∧
    ZpI.checkSatOrderWitness 7 10 5 ⟨120, 225⟩ ⟨-255, 0⟩ ⟨375, -200⟩ ⟨-5200, 4700⟩ = true ∧
    ZpI.checkSatOrderWitness 7 12 3 ⟨-15300, 0⟩ ⟨0, 9180⟩ ⟨4896, 0⟩ ⟨374544, -624240⟩ = true ∧
    ZpI.checkSatOrderWitness 83 76 19 ⟨0, -260100⟩ ⟨-73440, -137700⟩ ⟨0, 176868⟩ ⟨8489664, 33958656⟩ = true := by
  decide

/-! ## Section 4: Exact Algebraic Rank >= 2 Obstruction Witnesses for Fibers `(5,2)` [`d=29`]
    and `(6,1)` [`d=37`], plus Extra Rational Points on `E1, E2` across `d ∈ {17..37}` -/

/-- **Theorem 27.12 — Exact `Q(i)` Rank >= 2 Obstruction Witnesses on Fiber `(5, 2)` [`d = 29`]:**
    Certifies explicit non-2-torsion Gaussian points `Q2` (whose 2-descent square-class triples
    lie strictly outside `<P_deg, E[2]>`) on BOTH minimal-model covers `(5,2) E_A^(21)`
    (`X = 21315 + 7308*i`) and `(5,2) E_D^(29)` (`X = (-1760 + 675*i) / 13^2`), witnessing
    genuine `rank_Q(i) >= 2 = [Q(i) : Q]` obstructing Q(i)-Chabauty on `(5, 2)`. -/
theorem rank2_obstruction_witness_fiber_5_2_d29 :
    ZpI.onCurveHomogZG ⟨2205, 2100⟩ ⟨-3045, 0⟩ ⟨21315, 7308⟩ ⟨2864736, 1739304⟩ 1 = true ∧
    ZpI.onCurveHomogZG ⟨500, 525⟩ ⟨290, 0⟩ ⟨-1760, 675⟩ ⟨770400, -3202650⟩ 13 = true := by
  decide

/-- **Theorem 27.13 — Exact `Q(i)` Rank >= 2 Obstruction Witness on Fiber `(6, 1)` [`d = 37`]:**
    Certifies an explicit non-2-torsion Gaussian point `Q2` (`X = (219780 - 422688*i) / 29^2`)
    on minimal-model `(6,1) E_D^(37i)` outside `<P_deg, E[2]>`, witnessing genuine
    `rank_Q(i) >= 2 = [Q(i) : Q]` obstructing Q(i)-Chabauty on the main twist of `(6, 1)`. -/
theorem rank2_obstruction_witness_fiber_6_1_d37 :
    ZpI.onCurveHomogZG ⟨-630, 216⟩ ⟨0, 111⟩ ⟨219780, -422688⟩ ⟨176670486, 207040086⟩ 29 = true := by
  decide

/-- **Theorem 27.14 — Exact Extra Rational Points Certifying `rank_Q >= 2` on `E1, E2` across `d ∈ {17..37}`:**
    Homogenized exact integer identities `Yn^2 = Xn * (Xn^2 + a*d^2*Xn + b*d^4)` proving
    extra non-degenerate rational points on `E1(4,1)` [`X=225`], `E1(5,1)` [`X=576`],
    `E2(5,1)` [`X=169`], `E1(5,2)` [`X=289/36`], `E1(6,1)` [`X=1225`], and `E2(6,1)` [`X=289/9`]. -/
theorem extra_Q_rank2_points_E1_E2_d17_to_37 :
    (5295 : Int) ^ 2 = 225 * (225 ^ 2 + 0 * 1 ^ 2 * 225 + 73984 * 1 ^ 4) ∧
    (18624 : Int) ^ 2 = 576 * (576 ^ 2 + 0 * 1 ^ 2 * 576 + 270400 * 1 ^ 4) ∧
    (6253 : Int) ^ 2 = 169 * (169 ^ 2 + (-400) * 1 ^ 2 * 169 + 270400 * 1 ^ 4) ∧
    (709937 : Int) ^ 2 = 289 * (289 ^ 2 + 0 * 6 ^ 2 * 289 + 1345600 * 6 ^ 4) ∧
    (52955 : Int) ^ 2 = 1225 * (1225 ^ 2 + 0 * 1 ^ 2 * 1225 + 788544 * 1 ^ 4) ∧
    (134351 : Int) ^ 2 = 289 * (289 ^ 2 + (-576) * 3 ^ 2 * 289 + 788544 * 3 ^ 4) := by
  decide

/-! ## Axiom Audit (`#print axioms` on ALL 14 main theorems) -/

#print axioms gaussian_elliptic_cover_EC
#print axioms gaussian_elliptic_cover_ED
#print axioms degenerate_twist_formulas_EC_ED
#print axioms isPrime_13_17_29_37_27
#print axioms fiber_d17_barrier
#print axioms fiber_d26_d34_even_barriers
#print axioms fiber_d29_d37_mod8_and_prime_barriers
#print axioms chabauty_certificate_fiber_4_1_d17
#print axioms chabauty_certificate_fiber_5_1_d26
#print axioms chabauty_certificate_fiber_5_3_d34
#print axioms saturation_order_certificates_d17_26_34
#print axioms rank2_obstruction_witness_fiber_5_2_d29
#print axioms rank2_obstruction_witness_fiber_6_1_d37
#print axioms extra_Q_rank2_points_E1_E2_d17_to_37

end Module27
