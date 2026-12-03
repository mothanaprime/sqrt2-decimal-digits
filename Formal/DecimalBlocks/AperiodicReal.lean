import DecimalBlocks.RealDigits
import Mathlib.Data.Real.Irrational

namespace DecimalBlocks

/-- The fractional remainder after the first n decimal digits. -/
private noncomputable def tailRemainder (x : ℝ) (n : ℕ) : ℝ :=
  (10 : ℝ)^n*x - decimalPrefix x n

private theorem tailRemainder_bounds {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ tailRemainder x n ∧ tailRemainder x n < 1 := by
  unfold tailRemainder decimalPrefix
  constructor
  · exact sub_nonneg.mpr (Nat.floor_le (by positivity))
  · linarith only [Nat.lt_floor_add_one ((10 : ℝ)^n*x)]

private theorem tailRemainder_step (x : ℝ) (n : ℕ) :
    tailRemainder x (n+1) = 10 * tailRemainder x n - decimalDigit x n := by
  have h : decimalPrefix x (n+1) = 10*decimalPrefix x n + decimalDigit x n := by
    have hdiv := decimalPrefix_succ_div x n
    unfold decimalDigit
    omega
  have hcast : (decimalPrefix x (n+1) : ℝ) =
      10*(decimalPrefix x n : ℝ) + (decimalDigit x n : ℝ) := by exact_mod_cast h
  unfold tailRemainder
  rw [hcast, pow_succ]
  ring

/-- Identical digit tails give identical fractional remainders. -/
private theorem tailRemainder_eq_of_equal_digits {x : ℝ} (hx : 0 ≤ x)
    (u v : ℕ) (same : ∀ j, decimalDigit x (u+j) = decimalDigit x (v+j)) :
    tailRemainder x u = tailRemainder x v := by
  let D := tailRemainder x u - tailRemainder x v
  have scale (j : ℕ) :
      tailRemainder x (u+j) - tailRemainder x (v+j) = (10 : ℝ)^j*D := by
    induction j with
    | zero => simp [D]
    | succ j ih =>
      rw [Nat.add_succ, Nat.add_succ, tailRemainder_step, tailRemainder_step,
        same j, pow_succ]
      linarith only [ih]
  have bounded (j : ℕ) : |(10 : ℝ)^j*D| < 1 := by
    rw [← scale j, abs_lt]
    obtain ⟨hu,hu'⟩ := tailRemainder_bounds hx (u+j)
    obtain ⟨hv,hv'⟩ := tailRemainder_bounds hx (v+j)
    constructor <;> linarith
  by_contra h
  have hD : 0 < |D| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1 / |D|) (by norm_num : (1:ℝ) < 10)
  have large := (div_lt_iff₀ hD).mp hj
  have small := bounded j
  rw [abs_mul, abs_of_pos (pow_pos (by norm_num : (0:ℝ) < 10) j)] at small
  linarith only [large, small]

/-- A nonnegative real with an eventually periodic decimal expansion is rational. -/
theorem not_irrational_of_eventuallyPeriodic_decimalDigit {x : ℝ} (hx : 0 ≤ x)
    (periodic : ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, decimalDigit x (n+p) = decimalDigit x n) :
    ¬ Irrational x := by
  obtain ⟨N,p,hp,period⟩ := periodic
  have tails : tailRemainder x (N+p) = tailRemainder x N := by
    apply tailRemainder_eq_of_equal_digits hx
    intro j
    simpa only [Nat.add_right_comm N p j] using period (N+j) (by omega)
  have hden : (10 : ℝ)^(N+p) - 10^N ≠ 0 := by
    exact sub_ne_zero_of_ne (ne_of_gt (pow_lt_pow_right₀ (by norm_num) (by omega)))
  intro hirr
  apply (irrational_iff_ne_rational x).mp hirr
    ((decimalPrefix x (N+p) : ℤ) - (decimalPrefix x N : ℤ))
    ((10 : ℤ)^(N+p) - (10 : ℤ)^N)
  push_cast
  apply (eq_div_iff hden).2
  unfold tailRemainder at tails
  linarith only [tails]

theorem not_irrational_of_eventuallyConstant_decimalDigit {x : ℝ} (hx : 0 ≤ x)
    (constant : ∃ N d : ℕ, ∀ n ≥ N, decimalDigit x n = d) :
    ¬ Irrational x := by
  obtain ⟨N,d,h⟩ := constant
  apply not_irrational_of_eventuallyPeriodic_decimalDigit hx
  exact ⟨N,1,by decide,fun n hn => (h (n+1) (by omega)).trans (h n hn).symm⟩

end DecimalBlocks
