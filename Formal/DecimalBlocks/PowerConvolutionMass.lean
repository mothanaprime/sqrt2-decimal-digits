import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace DecimalBlocks.PowerConvolutionMass

/-- Adjacent moments bound the square of their middle moment, with the same
nonnegative frequency weights in all three sums. -/
theorem adjacent_moment_cauchy {ι : Type*} (s : Finset ι) (w p : ι → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hp : ∀ j ∈ s, 0 ≤ p j) (m : ℕ) :
    (∑ j ∈ s, w j * p j ^ (m+1)) ^ 2 ≤
      (∑ j ∈ s, w j * p j ^ m) * ∑ j ∈ s, w j * p j ^ (m+2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · intro j hj
    exact mul_nonneg (hw j hj) (pow_nonneg (hp j hj) _)
  · intro j hj
    exact mul_nonneg (hw j hj) (pow_nonneg (hp j hj) _)
  · intro j _
    simp only [pow_succ]
    ring

/-- The rational bounds enclose the cubic root at the trial excess. -/
theorem cubic_root_bracket :
    (417525 / 1000000 : ℚ)^3 < 157 / 2157 ∧
      (157 / 2157 : ℚ) < (417526 / 1000000 : ℚ)^3 := by
  norm_num

/-- The adjacent-moment test gives a strict contradiction at excess 0.0785.
Here the two real cube-root factors have already been enlarged to the
rational endpoints from cubic_root_bracket. -/
theorem odd_mass_rational_margin :
    let e : ℚ := 157 / 2000
    let t : ℚ := 157 / 2157
    let l : ℚ := 417525 / 1000000
    let u : ℚ := 417526 / 1000000
    let c : ℚ := 4640638225695128 / 20146851725
    0 < c - 346940*e ∧
      (1+e)^2 * (139250 + 513859*t/l) * (139250 + 513859*t*u)
        < (c - 346940*e)^2 := by
  norm_num

/-- The digit integers in the list encode a weight, an endpoint with
denominator 10000, a lower reciprocal-root bound with denominator 100000,
and the target contribution. The final inequality is cross-multiplied. -/
private def endpointOK (d upper : ℕ) (row : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (weight, x, lower, target) := row
  decide (100000 ≤ lower ∧ x * lower ^ d ≤ 10000 * 100000 ^ d ∧
    10000 * target * (upper - 100000) ≤ weight * x * (lower - 100000))

/-- Bounds for all endpoints at order three, and for the five order-five
endpoints above t. At the one remaining endpoint x<t, the ratio is at
least one, so no fifth root bound is needed. -/
theorem low_odd_frequency_endpoints :
    109105 * 100000 ^ 3 ≤ 9105 * 228835 ^ 3 ∧
    109105 * 100000 ^ 5 ≤ 9105 * 164329 ^ 5 ∧
    [(267503, 5000, 125992, 19990), (267503, 6673, 114435, 19990),
     (192999, 1110, 208077, 17960), (192999, 2781, 153202, 17960),
     (97959, 332, 311138, 5320), (97959, 2003, 170912, 5320)].all
      (endpointOK 3 228835) = true ∧
    [(267503, 5000, 114869, 23370), (267503, 6673, 108426, 23370),
     (192999, 1110, 155215, 18370), (192999, 2781, 129169, 18370),
     (97959, 2003, 137931, 3250)].all (endpointOK 5 164329) = true ∧
    3250 * 10000 ≤ 97959 * 332 ∧
    513859 * 9105 < (19990 + 17960 + 5320) * 109105 ∧
    513859 * 9105 < (23370 + 18370 + 3250) * 109105 := by
  decide

/-- Dividing by a positive dilation takes the scaled closed window back to
the original window, including both endpoints. -/
theorem mem_scaled_window_iff {a b x c : ℝ} (hc : 0 < c) :
    x ∈ Set.Icc (c * a) (c * b) ↔ x / c ∈ Set.Icc a b := by
  simp only [Set.mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc, mul_comm c]

/-- The scaled copies of the unit shell cover every positive point up to 1.
Powers lying on the common boundary can be assigned to either closed shell. -/
theorem geometric_shell_cover {η x : ℝ} (hη : 0 < η) (hη₁ : η < 1)
    (hx : 0 < x) (hx₁ : x ≤ 1) :
    ∃ k : ℕ, x ∈ Set.Icc (η ^ (k + 1)) (η ^ k) ∧ x / η ^ k ∈ Set.Icc η 1 := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near_of_lt_one hx hx₁ hη hη₁
  refine ⟨k, ⟨hk.le, hk'⟩, (mem_scaled_window_iff (pow_pos hη k)).mp ?_⟩
  simpa only [pow_succ, mul_one, Set.mem_Icc] using And.intro hk.le hk'

/-- Bounds on the missing fraction of mass give the stated two-sided budget. -/
theorem shell_mass_budget {g M r : ℝ} (hr : r < 1) (hlo : g ≤ M)
    (hcost : (1 - r) * M ≤ g) : M ∈ Set.Icc g (g / (1 - r)) := by
  exact ⟨hlo, (le_div_iff₀ (sub_pos.mpr hr)).2 (by simpa only [mul_comm] using hcost)⟩

/-- Copies of initial mass g with geometric ratio r have this total mass. -/
theorem geometric_shell_mass {g r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    HasSum (fun k : ℕ => g * r ^ k) (g / (1 - r)) := by
  simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr₀ hr₁).mul_left g

end DecimalBlocks.PowerConvolutionMass
