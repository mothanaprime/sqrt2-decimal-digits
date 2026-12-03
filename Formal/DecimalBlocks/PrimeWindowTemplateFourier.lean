import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowTemplateFourier

open Finset

/-- Quotient blocks and the permuted residue bound a finite set of lag tags. -/
theorem tag_card_bound {r s q : ℕ} (hc : s.Coprime q) (A T : Finset ℕ)
    (bound : ∀ t ∈ T, t < r) (hit : ∀ t ∈ T, (q*t) % s ∈ A) :
    T.card ≤ (r / s + 1) * A.card := by
  classical
  let code (t : ℕ) := (t / s, (q*t) % s)
  have count : T.card ≤ ((range (r/s+1)) ×ˢ A).card := by
    apply card_le_card_of_injOn code
    · intro t ht
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.le_of_lt (bound t ht)))), hit t ht⟩
    · intro t _ u _ eq
      have e₁ : t / s = u / s := congrArg Prod.fst eq
      have e₂ : q*t ≡ q*u [MOD s] := congrArg Prod.snd eq
      have e₃ : t % s = u % s := e₂.cancel_left_of_coprime hc
      calc
        t = t % s + s * (t / s) := (Nat.mod_add_div t s).symm
        _ = u % s + s * (u / s) := by rw [e₁,e₃]
        _ = u := Nat.mod_add_div u s
  simpa using count

/-- Expansion of the squared modulus, written in real and imaginary coordinates. -/
theorem kernel_sq_expansion {ι : Type*} (S : Finset ι) (u v : ι → ℝ) :
    (∑ j ∈ S, u j)^2 + (∑ j ∈ S, v j)^2 =
    ∑ j ∈ S, ∑ l ∈ S, (u j * u l + v j * v l) := by
  simp [sq, sum_mul, mul_sum, sum_add_distrib, mul_comm]

/-- Diagonal and off-diagonal bounds on the real parts of character products
control the total squared kernel. -/
theorem kernel_moment {ι α : Type*} [DecidableEq ι]
    (S : Finset ι) (T : Finset α) (u v : ι → α → ℝ) (E : ℝ)
    (corr : ∀ j ∈ S, ∀ l ∈ S,
      ∑ x ∈ T, (u j x * u l x + v j x * v l x) ≤
        (if j = l then 1 else 0 : ℝ) * T.card + T.card * E) :
    ∑ x ∈ T, ((∑ j ∈ S, u j x)^2 + (∑ j ∈ S, v j x)^2) ≤
       (T.card : ℝ) * (S.card + S.card^2 * E) := by
  simp_rw [kernel_sq_expansion S]
  rw [sum_comm]
  calc
    _ = ∑ j ∈ S, ∑ l ∈ S, ∑ x ∈ T, (u j x * u l x + v j x * v l x) := by
      apply sum_congr rfl
      intro j hj
      rw [sum_comm]
    _ ≤ ∑ j ∈ S, ∑ l ∈ S, ((if j = l then 1 else 0 : ℝ) * T.card + T.card * E) :=
      sum_le_sum (fun j hj => sum_le_sum (corr j hj))
    _ = _ := by
      simp [sum_add_distrib, ← sum_mul, eq_comm]
      ring

/-- On the small arc the real parts alone force a kernel of size at least
one quarter of the square of the number of frequencies. -/
theorem kernel_on_arc {ι : Type*} (S : Finset ι) (u v : ι → ℝ)
    (inArc : ∀ j ∈ S, 1/2 ≤ u j) :
    (S.card : ℝ)^2 / 4 ≤ (∑ j ∈ S, u j)^2 + (∑ j ∈ S, v j)^2 := by
  have h := sum_le_sum inArc
  simp only [sum_const, nsmul_eq_mul] at h
  have c : 0 ≤ (S.card : ℝ) := by positivity
  nlinarith [sq_nonneg (∑ j ∈ S, v j),
    mul_nonneg (by linarith : 0 ≤ (∑ j ∈ S, u j) - S.card/2)
      (by linarith : 0 ≤ (∑ j ∈ S, u j) + S.card/2)]

/-- A lower bound on each hit and an upper bound on the total second moment give
the normalized arc-mass inequality used with the squared character sum. -/
theorem arc_mass_of_second_moment {ι : Type*} [DecidableEq ι]
    (A T : Finset ι) (sub : A ⊆ T) (F : ι → ℝ) (hF : ∀ x ∈ T, 0 ≤ F x)
    {J E : ℝ} (hJ : 0 < J)
    (inside : ∀ x ∈ A, J^2/4 ≤ F x)
    (moment : ∑ x ∈ T, F x ≤ T.card * (J + J^2*E)) :
    (A.card : ℝ) ≤ 4 * T.card * (1/J + E) := by
  have h₁ : ∑ x ∈ A, J^2/4 ≤ ∑ x ∈ T, F x :=
    (sum_le_sum inside).trans (sum_le_sum_of_subset_of_nonneg sub (fun x hx _ => hF x hx))
  simp only [sum_const, nsmul_eq_mul] at h₁
  have h₂ := h₁.trans moment
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hJ)).mp
  have eq : 4 * (T.card : ℝ) * (1/J + E) * J^2 =
      4 * T.card * (J + E * J^2) := by field_simp; ring
  rw [eq]
  nlinarith

/-- Clearing the rational template leaves only the prime 3 as a possible
common divisor of the numerator and the unshifted physical denominator. -/
theorem model_coprime {p Q a b : ℕ} (clear : b*p + 9 = a*Q) (h₃ : ¬ 3 ∣ p) :
    p.Coprime Q := by
  have d₁ := (Nat.gcd_dvd_left p Q).trans (dvd_mul_left p b)
  have d₂ : p.gcd Q ∣ b*p + 9 := clear ▸ (Nat.gcd_dvd_right p Q).trans (dvd_mul_left Q a)
  have d₃ : p.gcd Q ∣ 9 := (Nat.dvd_add_iff_right d₁).mpr d₂
  have cp : p.Coprime 9 := by
    exact ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h₃).symm.pow_right 2
  exact Nat.eq_one_of_dvd_coprimes cp (Nat.gcd_dvd_left p Q) d₃

/-- For a fixed sign and phase pair the numerator increment is constant
modulo each divisor of the repunit, even beyond the observed rows. -/
theorem sieve_step {p p₁ A D J R ℓ : ℤ} (hℓ : ℓ ∣ R)
    (cleared : R*p - A*D = J) (step : p₁-p = 9*A*D) :
    ℓ ∣ p₁-p + 9*J := by
  obtain ⟨u,hu⟩ := hℓ
  use 9*u*p
  rw [step, ← cleared, hu]
  ring

/-- Over a split residue field there are exactly two forbidden parameters
for a nonconstant affine progression in the first coordinate. -/
theorem split_norm_roots {K : Type*} [Field K] {τ a c Q : K}
    (hτ : τ^2 = 2) (hc : c ≠ 0) (hroots : τ*Q ≠ -(τ*Q)) :
    (τ*Q-a)/c ≠ (-(τ*Q)-a)/c ∧
    ∀ n : K, (a+n*c)^2 - 2*Q^2 = 0 ↔
       n = (τ*Q-a)/c ∨ n = (-(τ*Q)-a)/c := by
  constructor
  · intro h
    have h' := congrArg (fun x : K => x*c) h
    simp only [div_mul_cancel₀ _ hc] at h'
    apply hroots
    linear_combination h'
  · intro n
    have fac : (a+n*c)^2-2*Q^2 = (a+n*c-τ*Q)*(a+n*c+τ*Q) := by
      rw [← hτ]
      ring
    rw [fac, mul_eq_zero, eq_div_iff hc, eq_div_iff hc]
    constructor <;> intro h
    · rcases h with h|h
      · left; linear_combination h
      · right; linear_combination h
    · rcases h with h|h
      · left; linear_combination h
      · right; linear_combination h

end DecimalBlocks.PrimeWindowTemplateFourier
