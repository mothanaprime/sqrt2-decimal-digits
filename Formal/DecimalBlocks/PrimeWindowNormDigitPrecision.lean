import Mathlib.Tactic
import Mathlib.Data.Real.Irrational

namespace DecimalBlocks.PrimeWindowNormDigitPrecision

/-- Clearing denominators in the three-variable linear form recovers the
signed approximation to the actual quadratic norm and its square error. -/
theorem three_coordinate_identity (s B U P b a t σ D : ℝ)
    (root : s^2 = 2) (hB : B ≠ 0) (signed : σ * D = P^2-2*(B*U)^2) :
    2*s*B*(b*P*U-s*(b*B*U^2)-(σ*a*t/B)/(2*s)) =
      σ*(b*D-a*t)-b*(P-s*B*U)^2 := by
  have hs : s ≠ 0 := by intro h; rw [h] at root; norm_num at root
  rw [show σ*(b*D-a*t) = b*(σ*D)-σ*a*t by ring, signed]
  field_simp
  linear_combination -2*B^3*U^2*s*b * root

/-- The powers of ten cancel in the sum of nominal local means. -/
theorem total_mean (g i j L w₂ w₅ : ℝ) (places : w₂+w₅=1) :
    ((g+j-L-i)+(g+i)+g)/3 +
    (-i*w₂+(i-j)*w₂)/3 + (-i*w₅+(i-j)*w₅)/3 = g-L/3 := by
  linear_combination -j/3 * places

/-- The normalized third coordinate is the only possible rational
hyperplane through the limiting projective point. -/
theorem relation_at_limit {s : ℝ} (irr : Irrational s) (u v : ℚ)
    (atLimit : (u : ℝ)*s+(v : ℝ)=0) : u=0 ∧ v=0 := by
  by_cases hu : u=0
  · subst u
    simpa using atLimit
  · have hr : (u : ℝ) ≠ 0 := by exact_mod_cast hu
    exfalso
    apply irr
    refine ⟨-v/u, ?_⟩
    push_cast
    apply (div_eq_iff hr).mpr
    linarith

end DecimalBlocks.PrimeWindowNormDigitPrecision
