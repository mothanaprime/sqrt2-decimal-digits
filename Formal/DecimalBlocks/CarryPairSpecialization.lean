import Mathlib

namespace DecimalBlocks.CarryPairSpecialization

/-- Each early crossing value is far below the shared rational offset. -/
theorem balanced (x y c : ℝ) (hc : 0 < c)
    (hx : 0 ≤ x ∧ x ≤ c/4) (hy : 0 ≤ y ∧ y ≤ c/4)
    (a b : ℝ) (he : a*(x-c)+b*(y-c)=0) :
    |a| ≤ 2*|b| ∧ |b| ≤ 2*|a| := by
  have h : |a| *(c-x) = |b| *(c-y) := by
    have aux : a*(c-x) = -(b*(c-y)) := by linarith
    have e := congrArg abs aux
    simpa [abs_mul, abs_of_pos (show 0 < c-x by linarith),
      abs_of_pos (show 0 < c-y by linarith)] using e
  have ax := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg a)
  have ay := mul_nonneg (abs_nonneg a) hx.1
  have bx := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg b)
  have byy := mul_nonneg (abs_nonneg b) hy.1
  constructor
  · apply le_of_mul_le_mul_right _ hc
    nlinarith [mul_nonneg (abs_nonneg b) hc.le]
  · apply le_of_mul_le_mul_right _ hc
    nlinarith [mul_nonneg (abs_nonneg a) hc.le]

/-- Once the first active symbol has size at least half of the maximum,
    the geometric tail cannot erase it. -/
theorem no_cancel (a b M : ℝ) (hm : 0 < M)
    (ha : M ≤ 2*|a|) (hb : |b| ≤ M/99) : a + b ≠ 0 := by
  intro e
  have h : a = -b := by linarith
  rw [h, abs_neg] at ha
  linarith

end DecimalBlocks.CarryPairSpecialization
