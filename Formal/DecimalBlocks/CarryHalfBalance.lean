import Mathlib
namespace DecimalBlocks.CarryHalfBalance

def m (a b : ℕ) : ℤ :=
  10*(a:ℤ)+b+24-(if 8 ≤ a then 99 else 0)

def inside (x y : ℤ) : Prop :=
  19*x+8*y ≥ 351 ∧ 8*x+19*y ≥ 351 ∧ 10*y-x ≥ 18 ∧
  10*x-y ≤ 909 ∧ 23*x+y ≤ 2160 ∧ x+23*y ≤ 2160 ∧
  10*y-x ≤ 909 ∧ 10*x-y ≥ 18

instance (x y : ℤ) : Decidable (inside x y) := by unfold inside; infer_instance

theorem digits : ∀ a b : Fin 10, a.val ≠ 7 → b.val ≠ 7 →
    inside (m a b) (m b a) := by decide +kernel

theorem extrema (x y : ℤ) (h : inside x y) :
    5 ≤ x ∧ x ≤ 93 ∧ 5 ≤ y ∧ y ≤ 93 ∧ 26 ≤ x+y ∧ x+y ≤ 180 := by
  unfold inside at h
  omega

theorem upperBias (x r : ℝ) (hx : 13 ≤ x) (hr : 1/3 ≤ r) :
    19602*(4-r*x) ≤ -6534 := by nlinarith

theorem lowerBias (x r : ℝ) (hl : 0 ≤ x) (hx : x ≤ 90) (hr : r ≤ 1/24) :
    19602*(4-r*x) ≥ 4900.5 := by nlinarith

theorem rearrange (u v f j z : ℝ) :
    (v-u)*f + 4*z*(u+v)*j + (1-100*z)/2*(u^2+v^2) =
    8*z*v*j + (v-u)*(f-4*z*j+4*z*u) +
      (1/2-46*z)*u^2 + (1/2-50*z)*v^2 - 4*z*u*v := by ring

theorem backward (a b h c : ℝ) (hh : 0 ≤ h)
    (he : -c ≤ -h + b/2 - 46*a) : 92*a ≤ b+2*c := by linarith
end DecimalBlocks.CarryHalfBalance

namespace DecimalBlocks.CarryHalfBalance

theorem mirror_average (m q : ℝ) :
    (99-m)*(4-q*m)+m*(4+q*(99-m)) = 99*4 := by ring

theorem mirror_peak (m q : ℝ) (hm : 0 ≤ m) (hM : m ≤ 99) :
    78408 ≤ 19602*(4-q*m) ∨ 78408 ≤ 19602*(4+q*(99-m)) := by
  rcases le_total q 0 with h|h
  · left
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hm]
  · right
    nlinarith [mul_nonneg h (sub_nonneg.mpr hM)]
end DecimalBlocks.CarryHalfBalance
