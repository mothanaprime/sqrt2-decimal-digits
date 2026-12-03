import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace DecimalBlocks.ShortLagReplicaLaw

open Finset

/-- At a periodic orbit, every short forward image of an exit has left
the target radius, provided the expanding branch is still the same. -/
theorem exit_stays_outside {b e radius : ℝ} (hb : 1 ≤ b) (he : 0 ≤ e)
    (hout : radius ≤ b * e) {j : ℕ} (hj : 1 ≤ j) :
    radius ≤ b ^ j * e := by
  apply hout.trans
  apply mul_le_mul_of_nonneg_right _ he
  simpa using (pow_le_pow_right₀ hb hj)

/-- Truncate the exit intensity by the multiple of a primitive period.
Regrouping by that multiple replaces primitive counts by fixed-point counts. -/
theorem regroup_period_masses (L : ℕ) (n : ℕ → ℝ) (b z : ℝ)
    (hfixed : ∀ s ∈ Icc 1 L,
      (∑ g ∈ Icc 1 L, if g ∣ s then n g else 0) = b ^ s - 1) :
    (∑ g ∈ Icc 1 L, n g * ∑ s ∈ Icc 1 L, if g ∣ s then z ^ s else 0)
      = ∑ s ∈ Icc 1 L, z ^ s * (b ^ s - 1) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro s hs
  rw [← hfixed s hs, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro g _
  by_cases hd : g ∣ s <;> simp [hd, mul_comm]

private theorem reciprocal_geometric (y : ℝ) (hy : 1 < y) :
    HasSum (fun n : ℕ => (1 / y) ^ (n+1)) (1/(y-1)) := by
  have h₀ : 0 ≤ 1 / y := by positivity
  have h₁ : 1 / y < 1 := by
    rw [div_lt_one (by linarith : 0 < y)]
    exact hy
  have h := (hasSum_geometric_of_lt_one h₀ h₁).mul_left (1 / y)
  convert h using 1
  · ext n
    rw [pow_succ, mul_comm]
  · have hy0 : y ≠ 0 := by linarith
    have hy1 : y-1 ≠ 0 := by linarith
    have hden : 1- 1/y ≠ 0 := by linarith
    field_simp

/-- After the finite regrouping, the two reciprocal powers sum exactly.
In the period law B and C are the powers of the base at a-1 and a. -/
theorem grouped_geometric (B C : ℝ) (hb : 1 < B) (hc : 1 < C) :
    HasSum (fun n : ℕ => (1 / B) ^ (n+1) - (1 / C) ^ (n+1))
      (1 / (B - 1) - 1 / (C - 1)) :=
  (reciprocal_geometric B hb).sub (reciprocal_geometric C hc)

/-- The closed-form intensity after summing the two geometric series. -/
theorem exit_intensity {b : ℝ} (hb : 1 < b) :
    2 * (1 - 1 / b) * (1 / (b-1) - 1 / (b^2-1)) = 2 / (b+1) := by
  have h₀ : b ≠ 0 := by linarith
  have h₁ : b-1 ≠ 0 := by linarith
  have h₂ : b+1 ≠ 0 := by linarith
  have h₃ : b^2-1 ≠ 0 := by
    rw [show b^2-1=(b-1)*(b+1) by ring]
    exact mul_ne_zero h₁ h₂
  field_simp
  ring

end DecimalBlocks.ShortLagReplicaLaw
