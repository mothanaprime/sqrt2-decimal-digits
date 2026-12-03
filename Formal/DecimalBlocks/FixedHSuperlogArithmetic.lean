import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

namespace DecimalBlocks.FixedHSuperlogArithmetic

/-- On a residue class mod q the fractional part has constant signed step
d until its lifted trajectory crosses the next integer n. -/
theorem phase_on_segment (x θ d : ℝ) (q m : ℕ) (p n : ℤ)
    (step : (q:ℝ)*θ=p+d) (lo : (n:ℝ)≤x+m*d) (hi : x+m*d<n+1) :
    Int.fract (x+(m*q:ℕ)*θ)=x+m*d-n := by
  have decomp : x+(m*q:ℕ)*θ=x+m*d+(m*p:ℤ) := by
    push_cast
    linear_combination (m:ℝ)*step
  rw [decomp, Int.fract_add_intCast, Int.fract, Int.floor_eq_iff.mpr ⟨lo,hi⟩]

/-- Integer translation of the smooth phase into the interval [X,2X]. -/
theorem translated_exponential (a u x d n X m : ℝ) :
    a*Real.exp (u*(x+m*d-n)) =
      (a*Real.exp (u*(x-n-X*d)))*Real.exp ((u*d)*(X+m)) := by
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The exponential phase on a no-wrap segment has a single shape at every
derivative order, even when the arithmetic progression has negative slope. -/
theorem exponential_derivative (a c x : ℝ) (k : ℕ) :
    x^k * |iteratedDeriv k (fun t : ℝ => a * Real.exp (c*t)) x| =
      |a * Real.exp (c*x)| * (x*|c|)^k := by
  have smooth : ContDiffAt ℝ k (fun t : ℝ => Real.exp (c*t)) x := by fun_prop
  rw [iteratedDeriv_const_mul smooth a, iteratedDeriv_exp_const_mul,
    abs_mul, abs_mul, abs_mul, abs_pow, mul_pow]
  ring

theorem factorial_envelope (k : ℕ) (A : ℝ) (ha : 2 ≤ A) :
    (k.factorial : ℝ) ≤ A^(k^2) := by
  have h : k.factorial ≤ (2^k)^k :=
    k.factorial_le_pow.trans (Nat.pow_le_pow_left (Nat.le_of_lt k.lt_two_pow_self) k)
  have r : (k.factorial : ℝ) ≤ ((2:ℝ)^k)^k := by exact_mod_cast h
  rw [← pow_mul, ← pow_two] at r
  exact r.trans (pow_le_pow_left₀ (by norm_num) ha _)

/-- Parameters in Lemma 4.1 of Matomäki et al. are uniform in k:
A is a fixed bound for the first normalized derivative and for the phase
amplitude, and A² is a single envelope for all derivative orders. -/
theorem uniform_shape (k : ℕ) (hk : 0 < k) (A u z : ℝ) (ha : 2 ≤ A)
    (hu : 0 ≤ u) (hlo : 1 ≤ A*u) (hhi : u ≤ A)
    (hz : 1 ≤ z) (hz' : z ≤ A) :
    1/(A^2)^(k^3) ≤ z*u^k/k.factorial ∧
      z*u^k/k.factorial ≤ (A^2)^(k^3) := by
  have a1 : 1 ≤ A := by linarith
  have f1 : (1:ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
  have fp : (0:ℝ) < k.factorial := by linarith
  have a0 : 0 < A := by linarith
  have up : 0 ≤ u^k := pow_nonneg hu _
  have ex1 : k^2+k ≤ 2*k^3 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    nlinarith
  have ex2 : 1+k ≤ 2*k^3 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    nlinarith
  have big : k.factorial * A^k ≤ (A^2)^(k^3) := by
    rw [← pow_mul]
    calc
      _ ≤ A^(k^2)*A^k := mul_le_mul_of_nonneg_right (factorial_envelope k A ha) (by positivity)
      _ = A^(k^2+k) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ a1 ex1
  constructor
  · rw [div_le_div_iff₀ (by positivity) fp, one_mul]
    have hu1 := one_le_pow₀ hlo (n := k)
    rw [mul_pow] at hu1
    calc
      (k.factorial : ℝ) ≤ k.factorial * (A^k*u^k) := by
        simpa using mul_le_mul_of_nonneg_left hu1 fp.le
      _ = (k.factorial*A^k)*u^k := by ring
      _ ≤ (A^2)^(k^3)*u^k := mul_le_mul_of_nonneg_right big up
      _ ≤ z*u^k*(A^2)^(k^3) := by
        nlinarith [mul_le_mul_of_nonneg_right hz (show 0 ≤ (A^2)^(k^3)*u^k by positivity)]
  · rw [div_le_iff₀ fp]
    calc
      z*u^k ≤ A*A^k := mul_le_mul hz' (pow_le_pow_left₀ hu hhi _) up a0.le
      _ = A^(1+k) := by rw [pow_add,pow_one]
      _ ≤ (A^2)^(k^3) := by rw [← pow_mul]; exact pow_le_pow_right₀ a1 ex2
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left f1 (show 0 ≤ (A^2)^(k^3) by positivity)

end DecimalBlocks.FixedHSuperlogArithmetic
