import Mathlib.Tactic

/-! Real inequalities used after taking base-ten logarithms of a
two-tail approximation. The quantitative Ridout theorem is used on paper. -/

namespace DecimalBlocks.LagRidoutAnnuli

/-- Local exponents after fixing the real and the two finite places.
`qSmooth` is the logarithm of the 2,5 part of q; `mulSmooth` is
the corresponding term for the multiplier. -/
theorem local_surplus (degreePrecision lag start q mul qSmooth mulSmooth height : ℝ)
    (height_eq : height = start + q + mul) :
    (height + degreePrecision * lag - q) + (start + qSmooth + mulSmooth)
        - 2 * height =
      degreePrecision * lag - mul - q - (q - qSmooth) + mulSmooth := by
  rw [height_eq]
  ring

/-- Rounding three local exponents down in a multiplicative band
costs at most three times the common mesh. -/
theorem rounded_surplus (r s t r' s' t' e w : ℝ)
    (total : 2 + e * w ≤ r + s + t)
    (hr : r ≤ r' + e * w / 6) (hs : s ≤ s' + e * w / 6)
    (ht : t ≤ t' + e * w / 6) :
    2 + e * w / 2 ≤ r' + s' + t' := by linarith

/-- On one rational line, Liouville compares the logarithmic heights.
Within a factor-two band for lag/height this compares the lags as well. -/
theorem same_line_lag_spread (v L₀ L₁ d₀ d₁ degree loss : ℝ)
    (hv : 0 ≤ v) (hdegree : 0 ≤ degree) (hL : L₁ ≤ degree * L₀ + loss)
    (lower : v * L₀ ≤ d₀) (upper : d₁ ≤ 2 * v * L₁) :
    d₁ ≤ 2 * degree * d₀ + 2 * v * loss := by
  calc
    d₁ ≤ 2 * v * L₁ := upper
    _ ≤ 2 * v * (degree * L₀ + loss) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    _ = 2 * degree * (v * L₀) + 2 * v * loss := by ring
    _ ≤ 2 * degree * d₀ + 2 * v * loss := by gcongr

/-- A quadratic norm bounds the lag by the starting position for
unrestricted denominators q no larger than 10^(τd). -/
theorem quadratic_position (β τ d j c q L : ℝ)
    (q_bound : q ≤ τ * d) (height : L ≤ j + d + q + c)
    (norm : j + (β + 1) * d ≤ 2 * L + c) :
    (β - 1 - 2 * τ) * d ≤ j + 3 * c := by nlinarith

/-- Two rows in one exceptional plane eliminate the second rational coefficient.
This is the step used even when the target accuracy is 10^(-c d) for small c. -/
theorem plane_slope_bound (x r t u v E : ℝ)
    (h₁ : |(x-r)*u+(x-t)| ≤ E) (h₂ : |(x-r)*v+(x-t)| ≤ E) :
    |x-r| * |v-u| ≤ 2*E := by
  rw [← abs_mul]
  have heq : (x-r)*(v-u) = ((x-r)*v+(x-t))-((x-r)*u+(x-t)) := by ring
  rw [heq]
  calc
    _ ≤ |(x-r)*v+(x-t)| + |(x-r)*u+(x-t)| := abs_sub _ _
    _ ≤ 2*E := by linarith

/-- In a narrow band the uncancelled archimedean and finite-place
exponents are the band width minus the saving at the real place. -/
theorem three_coordinate_exponents (v κ : ℝ) :
    1 + (1-v) - κ*v - 1 - (1-(1+κ/2)*v) = -(κ*v/2) := by ring

end DecimalBlocks.LagRidoutAnnuli
