import Mathlib

namespace DecimalBlocks.ReflectedWordRenewal

/-- Eliminate the two-state renewal system, split into the same and opposite
colour components. The determinant hypotheses are the pole exclusions. -/
theorem survival_fraction {z c d tail fs fc : ℝ}
    (H : (1-10*z)*(c+d)+2*tail ≠ 0) (A : c-d ≠ 0)
    (hs : fs+fc=1-(1-10*z)/((1-10*z)*(c+d)+2*tail))
    (ha : fs-fc=1-1/(c-d)) :
    1-fs=((1-10*z)*c+tail)/(((1-10*z)*(c+d)+2*tail)*(c-d)) := by
  have h : 2*(1-fs) =
      (1-10*z)/((1-10*z)*(c+d)+2*tail)+1/(c-d) := by linarith
  field_simp [H,A] at h ⊢
  nlinarith only [h]

/-- Removing the common factors in the long-word limiting equation. -/
theorem scale_equation {c d u e : ℝ}
    (hc : 0<c) (hs : 0<c+d) (hm : 0<c-d) (hz : 0<2-(c+d)*u)
    (he : (1-c*u)/((2-(c+d)*u)*(c-d)) =
      e/((c+d)^2*(2/(c+d)-u))) :
    1/c-u=(c-d)/(c*(c+d))*e := by
  have hne : 2/(c+d)-u ≠ 0 := by
    intro h
    have hh : 2/(c+d)=u := sub_eq_zero.mp h
    have hh' := (div_eq_iff hs.ne').mp hh
    nlinarith
  field_simp [hs.ne',hm.ne',hne,hz.ne'] at he
  have base : (1-c*u)*(c+d) = (c-d)*e := by
    apply mul_right_cancel₀ (mul_ne_zero hs.ne' hz.ne')
    linear_combination he
  field_simp [hc.ne',hs.ne']
  linear_combination c * base

/-- The scalar residual increases by at least the change in its argument. -/
theorem scale_residual_lower {a g t u v : ℝ} (ha : 0≤a) (ht : 0≤t) (huv : u≤v) :
    v-u ≤ (v+a*Real.exp ((v-g)*t)) - (u+a*Real.exp ((u-g)*t)) := by
  have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (sub_le_sub_right huv g) ht)) ha
  linarith

end DecimalBlocks.ReflectedWordRenewal
