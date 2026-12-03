import Mathlib.Data.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

namespace DecimalBlocks.SparseCarry

open Filter

/-- An explicit additive loss after taking square roots of a quadratic budget. -/
theorem sqrt_budget_finite (L B C n A : ℕ) (budget : L*n ≤ A^2+B*A+C) :
    Real.sqrt L * Real.sqrt n ≤ (A:ℝ) + (B:ℝ)/2 + Real.sqrt C := by
  rw [←Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have h : (L:ℝ)*n ≤ (A:ℝ)^2+B*A+C := by exact_mod_cast budget
  have hs := Real.sq_sqrt (Nat.cast_nonneg C : (0:ℝ) ≤ C)
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg _
  have hA : (0:ℝ) ≤ A := Nat.cast_nonneg _
  have hC := Real.sqrt_nonneg (C:ℝ)
  nlinarith only [h, hs, sq_nonneg (B:ℝ), mul_nonneg hA hC, mul_nonneg hB hC]

/-- The coefficient in front of n is retained asymptotically, even when
the finite budget holds only for sufficiently large n. -/
theorem eventually_sqrt_mul_le_of_budget (a : ℕ → ℕ) (L B C : ℕ)
    (budget : ∀ᶠ n in atTop, L*n ≤ (a n)^2+B*(a n)+C)
    (c : ℝ) (hc : c < Real.sqrt L) :
    ∀ᶠ n : ℕ in atTop, c * Real.sqrt n ≤ a n := by
  let d : ℝ := Real.sqrt L-c
  let K : ℝ := (B:ℝ)/2+Real.sqrt C
  have hd : 0<d := sub_pos.mpr hc
  obtain ⟨N,hr⟩ := exists_nat_ge ((K/d)^2)
  filter_upwards [eventually_ge_atTop N,budget] with n hn hnBudget
  have threshold : K/d ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (hr.trans (Nat.cast_le.mpr hn))
  have room := (div_le_iff₀ hd).mp threshold
  have counted := sqrt_budget_finite L B C n (a n) hnBudget
  dsimp [d,K] at room
  linarith only [room, counted]

/-- A fixed look-ahead in the index changes only the finite additive cost. -/
theorem eventually_sqrt_mul_le_of_shifted_budget (a : ℕ → ℕ) (L B C s : ℕ)
    (budget : ∀ n, L*n ≤ (a (n+s))^2+B*(a (n+s))+C)
    (c : ℝ) (hc : c < Real.sqrt L) :
    ∀ᶠ n : ℕ in atTop, c * Real.sqrt n ≤ a n := by
  apply eventually_sqrt_mul_le_of_budget a L B (C+L*s) _ c hc
  filter_upwards [eventually_ge_atTop s] with n hn
  have h := budget (n-s)
  rw [Nat.sub_add_cancel hn] at h
  have e : L*n = L*(n-s)+L*s := by rw [← Nat.mul_add,Nat.sub_add_cancel hn]
  omega

end DecimalBlocks.SparseCarry
