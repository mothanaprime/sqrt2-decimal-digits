import DecimalBlocks.UnitWindowJointSieve
import Mathlib.Tactic

namespace DecimalBlocks.SpecificSquareTargets

/-- Scaling the error at a true cut gives a two-coordinate linear form. -/
theorem candidate_error (X A p v w : ℤ) (hw : 0 < w) :
    (w:ℝ) * (((X:ℝ)*√2-A)-((p:ℝ)+v*√2)/w) =
      ((w*X-v:ℤ):ℝ)*√2-((w*A+p:ℤ):ℝ) := by
  have hn : (w:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  push_cast
  field_simp
  ring

/-- The actual tail gives the specified square value at every cut. -/
theorem specified_square (X A z : ℝ) :
    3*(A+z)^2-6*X^2 = 3*(z-(X*√2-A))*(2*A+z+(X*√2-A)) := by
  have hs : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination 3*X^2*hs

theorem norm_product (m b : ℤ) :
    |(m:ℝ)^2-2*(b:ℝ)^2| = |(b:ℝ)*√2-m| * |(m:ℝ)+b*√2| := by
  have hs : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [← abs_mul, ← abs_neg ((m:ℝ)^2-2*(b:ℝ)^2)]
  congr 1
  linear_combination -(b:ℝ)^2*hs

/-- The norm lower bound applies also when the large coordinate vanishes. -/
theorem norm_at_least_one (m b : ℤ) (hne : m ≠ 0 ∨ b ≠ 0) :
    (1:ℝ) ≤ |(m:ℝ)^2-2*(b:ℝ)^2| := by
  have hn : m^2-2*b^2 ≠ 0 := by
    intro h
    have hsmall : |m^2-2*b^2| < (1:ℤ)^2 := by rw [h]; norm_num
    obtain ⟨hm,hb⟩ := DecimalBlocks.UnitWindowJointSieve.rigid_seed
      (one_dvd m) (one_dvd b) hsmall
    exact hne.elim (· hm) (· hb)
  exact_mod_cast Int.one_le_abs hn

/-- The finite product that yields the large-height obstruction. -/
theorem height_product (X A p v w : ℤ) (hw : 0 < w)
    (hne : w*A+p ≠ 0 ∨ w*X-v ≠ 0) :
    1 ≤ (w:ℝ) * |((X:ℝ)*√2-A)-((p:ℝ)+v*√2)/w| *
      |((w*A+p:ℤ):ℝ)+((w*X-v:ℤ):ℝ)*√2| := by
  have h := norm_at_least_one (w*A+p) (w*X-v) hne
  rw [norm_product, ← candidate_error X A p v w hw, abs_mul,
      abs_of_pos (by exact_mod_cast hw : (0:ℝ) < w)] at h
  exact h

/-- Equality used in the high precision construction from a chosen Pell approximant. -/
theorem pell_transfer (X A b m w : ℤ) (hw : 0 < w) :
    |((X:ℝ)*√2-A)-(((m-w*A:ℤ):ℝ)+((w*X-b:ℤ):ℝ)*√2)/w| =
      |(b:ℝ)*√2-m|/(w:ℝ) := by
  have e := candidate_error X A (m-w*A) (w*X-b) w hw
  simp only [sub_sub_cancel, add_sub_cancel] at e
  have e' : w*A+(m-w*A)=m := by ring
  try rw [e'] at e
  have h := congrArg abs e
  rw [abs_mul, abs_of_pos (by exact_mod_cast hw : (0:ℝ) < w)] at h
  rw [eq_div_iff (by exact_mod_cast hw.ne' : (w:ℝ) ≠ 0), mul_comm]
  exact h

/-- Application of the multiplicative separation inequality to a height budget. -/
theorem small_height_budget {e w s v t H : ℝ} (hw : 0 ≤ w)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hsep : 1 ≤ e*s*v) (herr : e ≤ w*t)
    (hwH : w ≤ H) (hsH : s ≤ H) (hvH : v ≤ H) :
    1 ≤ H^3*t := by
  have h0 : 0 ≤ H := hw.trans hwH
  calc
    1 ≤ e*s*v := hsep
    _ ≤ (w*t)*s*v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right herr hs) hv
    _ ≤ (H*t)*H*H :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hwH ht) hsH hs
        (mul_nonneg h0 ht)) hvH hv (mul_nonneg (mul_nonneg h0 ht) h0)
    _ = H^3*t := by ring

end DecimalBlocks.SpecificSquareTargets
