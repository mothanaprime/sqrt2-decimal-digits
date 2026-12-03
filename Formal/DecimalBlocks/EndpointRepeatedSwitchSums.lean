import Mathlib.Tactic

namespace DecimalBlocks.EndpointRepeatedSwitchSums

/-- Remove the diagonal before halving the signed carry recurrence. -/
theorem strip (s t b c z y w h : ℤ)
    (hs : s = 2*z+b) (ht : t = 2*y+c) (hr : t = 10*s+c+2*w+2*h) :
    y-10*z = w+h+5*b := by omega

/-- A nonzero integer pays for discarding eight representations. -/
theorem contraction (z y w h r : ℤ) (hr : |w| ≤ r)
    (hy : y-10*z = w+h) :
    2*|z| ≤ |y| + max (r-8) 0 + |h| := by
  have hz := abs_add_le w h
  have hsum := abs_sub y (w+h)
  have heq : y-(w+h) = 10*z := by omega
  rw [heq, abs_mul, show |(10:ℤ)|=10 by norm_num] at hsum
  have hy0 := abs_nonneg y
  have hh0 := abs_nonneg h
  by_cases h0 : z = 0
  · rw [h0, abs_zero]; omega
  · have h1 : 1 ≤ |z| := by
      rw [le_abs]
      omega
    omega

private theorem jumpPos (x y : ℤ) (hx : 1 ≤ x) (hy : y < x) :
    x*(x-y) ≤ (max (|y-10*x|-9) 0)^2 := by
  have h : |y-10*x| = -(y-10*x) := abs_of_nonpos (by omega)
  have h₁ : x ≤ max (|y-10*x|-9) 0 := by omega
  have h₂ : x-y ≤ max (|y-10*x|-9) 0 := by omega
  rw [sq]
  exact mul_le_mul h₁ h₂ (by omega) (by omega)

/-- Unlike the absolute carry bound, the difference costs nothing
on long runs at the critical value nine. -/
theorem jump (x y : ℤ) :
    (y-x)^2 ≤ y^2-x^2+2*(max (|y-10*x|-9) 0)^2 := by
  by_cases h : x*(x-y) ≤ 0
  · nlinarith [sq_nonneg (max (|y-10*x|-9) 0)]
  rcases mul_pos_iff.mp (lt_of_not_ge h) with h'|h'
  · nlinarith [jumpPos x y (by omega) (by omega)]
  · have a := jumpPos (-x) (-y) (by omega) (by omega)
    rw [show -y-10*(-x) = -(y-10*x) by ring, abs_neg] at a
    linarith

/-- Account for pairs with one endpoint beyond the truncation. -/
theorem tail (t r : ℝ) (ht : 0 ≤ t) (hr : t ≤ r) :
    t ≤ Real.sqrt (9*t) + max (r-9) 0 := by
  have hsq := Real.sq_sqrt (show 0 ≤ 9*t by positivity)
  have hpos := Real.sqrt_nonneg (9*t)
  have hm := le_max_left (r-9) (0:ℝ)
  have hp := le_max_right (r-9) (0:ℝ)
  by_cases h : t ≤ 9
  · nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
  · nlinarith

end DecimalBlocks.EndpointRepeatedSwitchSums
