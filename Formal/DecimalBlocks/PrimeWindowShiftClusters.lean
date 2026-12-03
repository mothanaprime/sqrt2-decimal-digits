import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowShiftClusters

/-- An exact rational relation, anchored at the second supported time,
forces the first integer carry to vanish once all later errors are small. -/
theorem relation_forces_carry_zero {ι : Type*} (s : Finset ι) (c err : ι → ℝ)
    (w carry : ℤ) (hw : w ≠ 0)
    (relation : (w : ℝ) * carry = ∑ j ∈ s, c j * err j)
    (small : ∑ j ∈ s, |c j| * |err j| < 1) : carry = 0 := by
  have h : |((w * carry : ℤ) : ℝ)| < 1 := by
    rw [Int.cast_mul, relation]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    simpa only [abs_mul] using small
  have hz : |w * carry| < (1 : ℤ) := by exact_mod_cast h
  have hz' := abs_lt.mp hz
  exact (mul_eq_zero.mp (by omega : w * carry = 0)).resolve_left hw

/-- All integer numerators between two exactly proportional endpoints also
agree with the earlier endpoint, provided the scaled errors sum to <1. -/
theorem intermediate_numerator {u v a : ℤ} {scale anchor eps : ℝ}
    (near : |(u : ℝ) - anchor| ≤ eps)
    (far : |anchor - scale * v| ≤ eps) (integral : scale * v = (a : ℝ))
    (small : 2 * eps < 1) : u = a := by
  have bound := abs_add_le ((u : ℝ) - anchor) (anchor - scale * v)
  rw [sub_add_sub_cancel, integral] at bound
  rw [integral] at far
  have h : |((u - a : ℤ) : ℝ)| < 1 := by
    rw [Int.cast_sub]
    linarith
  have hz : |u - a| < (1 : ℤ) := by exact_mod_cast h
  have hz' := abs_lt.mp hz
  omega

/-- Using the first point of a cluster gains the entire span in precision. -/
theorem cluster_first_error {x a b D e : ℝ} (hD : 0 < D)
    (last : |D * x - D * (a/b)| ≤ e) : |x - a/b| ≤ e/D := by
  apply (le_div_iff₀ hD).mpr
  rwa [← mul_sub, abs_mul, abs_of_pos hD, mul_comm] at last

/-- Minimum over cuts: an uncut gap contributes its length; cutting it
contributes L-g. At the root both choices dominate the pointwise minimum. -/
theorem partition_budget {ι : Type*} (s : Finset ι) (gap cost : ι → ℝ)
    {g L : ℝ} (balance : 2*g = L + ∑ j ∈ s, min (gap j) (L-g))
    (choices : ∀ j ∈ s, cost j = gap j ∨ cost j = L-g) :
    2*g ≤ L + ∑ j ∈ s, cost j := by
  rw [balance]
  apply add_le_add_left
  refine Finset.sum_le_sum fun j hj => ?_
  rcases choices j hj with h | h
  · rw [h]; apply min_le_left
  · rw [h]; apply min_le_right

/-- The partition minimizing at the first depth controls the increment
when the minimum of the affine partition costs is taken at two depths. -/
theorem envelope_increment {g₁ g₂ s m L₁ L₂ C : ℝ} (hs : 0 ≤ s)
    (hm : s ≤ m) (depth : L₁ ≤ L₂) (attains : (s+1)*g₁ = s*L₁+C)
    (competes : (s+1)*g₂ ≤ s*L₂+C) :
    (m+1)*(g₂-g₁) ≤ m*(L₂-L₁) := by
  have bound : (s+1)*(g₂-g₁) ≤ s*(L₂-L₁) := by linarith
  have h := mul_le_mul_of_nonneg_left bound (by linarith : 0 ≤ m+1)
  have aux := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr depth)
  apply le_of_mul_le_mul_left (a := s+1) _ (by linarith)
  nlinarith

/-- Rectangular Dirichlet approximation at a padded depth cannot lose
more than (m+1) times the uniform lower-bound error. -/
theorem rectangular_loss {m deficit A : ℝ}
    (slope : (m+1) * (deficit-A) ≤ m * deficit) : deficit ≤ (m+1)*A := by
  nlinarith

/-- The two-tail prediction for a given lag has its transition at L=3d. -/
theorem pair_transition (d L : ℝ) :
    (min (2*L/3) ((L+d)/2) = if L ≤ 3*d then 2*L/3 else (L+d)/2) := by
  split_ifs with h
  · exact min_eq_left (by linarith)
  · exact min_eq_right (by linarith)

end DecimalBlocks.PrimeWindowShiftClusters
