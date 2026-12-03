import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic

namespace DecimalBlocks.PrimeWindowShortSideHeights

/-- Either square root of the norm gives a nonzero linear form
when the target and the integer approximation are distinct. -/
theorem split_ne_target {K : Type*} [Field K] [CharZero K] {p t z : K}
    (hz : z^2 = p^2-t^2) (ht : t ≠ 0) (hp : p ≠ t) : p+z ≠ t := by
  intro he
  have hzero : (2*t)*(p-t) = 0 := by
    have hzt : z = t-p := by rw [← he]; ring
    rw [hzt] at hz
    linear_combination -hz
  exact hp (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) ht)))

/-- The Archimedean numerator in the logarithmic form is small for both
signs of the norm, including an imaginary square root. -/
theorem split_complex_bound {p t z : ℂ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hz : z^2 = p^2-t^2) (he : ‖p-t‖ ≤ 1) (hs : ‖p+t‖ ≤ 4*Q) :
    ‖p+z-t‖ ≤ 1 + Real.sqrt (4*Q) := by
  have hnorm : ‖z‖^2 = ‖p-t‖*‖p+t‖ := by
    rw [← norm_pow, hz, ← norm_mul]
    congr 1
    ring
  have hsq : ‖z‖^2 ≤ 4*Q := by
    rw [hnorm]
    calc
      ‖p-t‖*‖p+t‖ ≤ 1*(4*Q) := mul_le_mul he hs (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hzsmall : ‖z‖ ≤ Real.sqrt (4*Q) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 4*Q by positivity), Real.sqrt_nonneg (4*Q), norm_nonneg z]
  calc
    ‖p+z-t‖ = ‖(p-t)+z‖ := by congr 1; ring
    _ ≤ ‖p-t‖ + ‖z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add he hzsmall

/-- Invert the two terms of the height budget without selecting a
dominant term beforehand. L represents the logarithmic factor. -/
theorem kernel_min_bound {X S U L C : ℝ}
    (hX : 0 ≤ X) (hS : 0 ≤ S) (hU : 0 < U) (hL : 0 < L) (hC : 0 < C)
    (budget : X ≤ C*(S*L^3 + U*Real.sqrt S*L^2)) :
    min (X/(2*C*L^3)) (X^2/(2*C*U*L^2)^2) ≤ S := by
  by_cases h : X ≤ (2*C*L^3)*S
  · apply le_trans (min_le_left _ _)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · apply le_trans (min_le_right _ _)
    have h' : X ≤ (2*C*U*L^2)*Real.sqrt S := by nlinarith only [budget, h]
    have hsquared := mul_self_le_mul_self hX h'
    have hres : X^2 ≤ (2*C*U*L^2)^2 * S := by
      calc
        X^2 ≤ ((2*C*U*L^2)*Real.sqrt S)^2 := by simpa [pow_two] using hsquared
        _ = _ := by rw [mul_pow, Real.sq_sqrt hS]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- A more accurate witness with larger denominator controls the other
chord, regardless of which side of the rectangle the witness lies on. -/
theorem transfer {x r p Q W e : ℝ} (hQ : 0 ≤ Q) (hW : Q ≤ W)
    (hfirst : |p-Q*x| < e) (hwitness : W*|x-r| ≤ e) :
    |p-Q*r| < 2*e := by
  have h₂ := mul_le_mul_of_nonneg_right hW (abs_nonneg (x-r))
  calc
    |p-Q*r| = |(p-Q*x)+Q*(x-r)| := by congr 1; ring
    _ ≤ |p-Q*x| + |Q*(x-r)| := abs_add_le _ _
    _ = |p-Q*x| + Q*|x-r| := by rw [abs_mul, abs_of_nonneg hQ]
    _ < _ := by linarith

theorem rounded_exact {p a : ℤ} {d N : ℕ}
    (hd : 0 < d) (cap : 2*d ≤ N) (close : |(p:ℝ)-(a:ℝ)/d| < 2/(N:ℝ)) :
    p*(d:ℤ) = a := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcap : 2*(d:ℝ) ≤ N := by exact_mod_cast cap
  by_contra h
  have hlarge : (1:ℝ) ≤ |(p:ℝ)*d-a| := by
    exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr h))
  have he : (p:ℝ)*d-a = (p-a/d)*d := by field_simp
  rw [he, abs_mul, abs_of_pos hd'] at hlarge
  have hh := mul_lt_mul_of_pos_right close hd'
  have hb : 2 / (N:ℝ) * d ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    linarith
  linarith

end DecimalBlocks.PrimeWindowShortSideHeights
