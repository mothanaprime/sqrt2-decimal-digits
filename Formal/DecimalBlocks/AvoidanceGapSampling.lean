import DecimalBlocks.PrimeStrideMoments
import Mathlib.Tactic

namespace DecimalBlocks.AvoidanceGapSampling

/-- A rational approximation may replace the actual rotation at a given grid
scale and time. In the application c is the product of grid denominator and
positive time. The comparison also holds for approximations from above. -/
theorem rotation_floor {c : ℤ} (hc : 0 < c) {v : ℝ}
    (h : 4 * (c : ℝ)^2 * |(Real.sqrt 2 - 1) - v| < 1) :
    ⌊(c : ℝ) * v⌋ = ⌊(c : ℝ) * (Real.sqrt 2 - 1)⌋ := by
  let x := (c : ℝ) * (Real.sqrt 2 - 1)
  let y := (c : ℝ) * v
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have weight : 0 < 4 * (c : ℝ) := by positivity
  have err : 4 * (c : ℝ) * |x-y| < 1 := by
    dsimp [x,y]
    rw [← mul_sub, abs_mul, abs_of_pos hc']
    nlinarith only [h]
  have gap (m : ℤ) : 1 ≤ 4 * (c : ℝ) * |x-(m:ℝ)| := by
    have bound := PrimeStrideMoments.sqrt_two_gap (-(c+m)) c hc.ne'
    push_cast at bound
    rw [abs_of_pos hc'] at bound
    convert bound using 3
    dsimp [x]
    ring
  have lower := Int.floor_le x
  have upper := Int.lt_floor_add_one x
  apply Int.floor_eq_iff.mpr
  constructor
  · by_contra! hy
    have hg := gap ⌊x⌋
    rw [abs_of_nonneg (sub_nonneg.mpr lower)] at hg
    rw [abs_of_nonneg (sub_nonneg.mpr (le_trans hy.le lower))] at err
    nlinarith only [hg, err, mul_pos weight (sub_pos.mpr hy)]
  · by_contra! hy
    have hg := gap (⌊x⌋ + 1)
    push_cast at hg
    rw [abs_of_neg (sub_neg.mpr upper)] at hg
    rw [abs_of_nonpos (sub_nonpos.mpr (le_trans upper.le hy))] at err
    nlinarith only [hg, err, mul_nonneg weight.le (sub_nonneg.mpr hy)]

/-- Every genuine hit is found among the integer coarse-grid residues
enumerated by the interval algorithm. The signed lift accounts for wrapping. -/
theorem candidate_window {x g lo hi ε : ℝ}
    (hit₁ : lo ≤ x) (hit₂ : x ≤ hi) (mesh : |x-g| ≤ ε) :
    lo - ε ≤ g ∧ g ≤ hi + ε := by
  rw [abs_le] at mesh
  constructor <;> linarith

end DecimalBlocks.AvoidanceGapSampling
