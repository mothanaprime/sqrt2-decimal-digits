import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Ring

namespace DecimalBlocks.BeattyPrefixBranches

/-- Recover the remainder of kα from its integer part, provided α is larger
than one. This also works at remainder zero. -/
theorem reciprocal_remainder (a : ℝ) (k p : ℤ) (u : ℝ)
    (ha : 1 < a) (hu : 0 ≤ u) (hu' : u < 1) (hk : (k : ℝ)*a = p + u) :
    a * Int.fract (-(p : ℝ)/a) = u := by
  have ha' : 0 < a := by linarith
  have hx : -(p : ℝ)/a = u/a - (k : ℝ) := by
    apply (div_eq_iff ha'.ne').2
    rw [sub_mul, div_mul_cancel₀ _ ha'.ne']
    linarith
  rw [hx, Int.fract_sub_intCast, Int.fract_eq_self.2
    ⟨div_nonneg hu ha'.le, (div_lt_one ha').2 (lt_trans hu' ha)⟩]
  field_simp

/-- If eight consecutive translates of √2 are in a decimal decade, the
sixth term has digit 7. -/
theorem seven_in_eight (a u : ℝ) (ha : 0 < a) (hs : a^2 = 2)
    (hu : 0 ≤ u) (h : u + 7*a < 10) : ⌊u+5*a⌋ = (7 : ℤ) := by
  have hlow : (7:ℝ)/5 < a := by nlinarith
  have hlarge : 1 < a := by linarith
  apply Int.floor_eq_iff.mpr
  norm_num
  constructor <;> linarith

/-- A decimal decade contains at most eight such translates. -/
theorem eight_steps_too_far (a u : ℝ) (ha : 0 < a) (hs : a^2 = 2)
    (hu : 0 ≤ u) : 10 ≤ u + 8*a := by
  have hlow : (7:ℝ)/5 < a := by nlinarith
  linarith

/-- Affine circle phase for a specified residue class of the multiplier. -/
theorem residue_class_phase (a u : ℝ) (Q : ℕ) (k p r t : ℤ)
    (ha : 0 < a) (hq : 0 < Q) (hk : k = r + (Q : ℤ) * t)
    (hu : (k : ℝ) * a = p + u) :
    Int.fract (-(p : ℝ)/(a*Q)) = Int.fract ((u/a-r)/Q) := by
  have hQ : (0:ℝ) < Q := by exact_mod_cast hq
  have hkr : (k : ℝ) = (r : ℝ) + (Q : ℝ) * (t : ℝ) := by exact_mod_cast hk
  have heq : -(p : ℝ)/(a*Q) = (u/a-r)/Q - (t : ℝ) := by
    rw [hkr] at hu
    have hp : (p : ℝ) = a*r + a*Q*t - u := by nlinarith
    rw [hp]
    field_simp [ha.ne', hQ.ne']
    ring
  rw [heq, Int.fract_sub_intCast]

end DecimalBlocks.BeattyPrefixBranches
