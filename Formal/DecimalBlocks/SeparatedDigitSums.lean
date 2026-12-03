import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic.Linarith

namespace DecimalBlocks.SeparatedDigitSums

open scoped Pointwise

/-- The all-sums version of Ruzsa's triangle inequality permits different
left and right sets. Empty finite sets are allowed. -/
theorem mixed_sumset_square (X Y : Finset ℤ) :
    (Y + Y).card * X.card ≤ (X + Y).card ^ 2 := by
  simpa only [add_comm Y X, pow_two] using
    Finset.ruzsa_triangle_inequality_add_add_add Y X Y

/-- Cross-sums of two chosen position strips stay in the target interval,
and the summands are more than one twentieth of the window length apart.
Endpoints are expressed on the grid scaled by forty. -/
theorem separated_cross_sum {u h loX hiX loY hiY x y : ℤ}
    (hx₁ : loX < 40*x) (hx₂ : 40*x ≤ hiX)
    (hy₁ : loY < 40*y) (hy₂ : 40*y ≤ hiY)
    (hleft : 40*u ≤ loX+loY) (hright : hiX+hiY ≤ 40*(u+h))
    (hgap : hiX + 2*h ≤ loY) :
    u < x+y ∧ x+y ≤ u+h ∧ h < 20*(y-x) := by
  constructor
  · linarith
  constructor <;> linarith

/-- For the two closed strips used for nonzero decimal positions, the sum
lies in the middle fifth of the window and the gap is at least 3h/20. -/
theorem middle_strips {u h x y : ℤ}
    (hx₁ : 20*u + 3*h ≤ 40*x) (hx₂ : 40*x ≤ 20*u + 7*h)
    (hy₁ : 20*u + 13*h ≤ 40*y) (hy₂ : 40*y ≤ 20*u + 17*h) :
    5*u + 2*h ≤ 5*(x+y) ∧ 5*(x+y) ≤ 5*u + 3*h ∧ 3*h ≤ 20*(y-x) := by
  constructor
  · linarith
  constructor <;> linarith

theorem middle_strips_in_window {u h x y : ℤ} (hh : 0 < h)
    (hx₁ : 20*u + 3*h ≤ 40*x) (hx₂ : 40*x ≤ 20*u + 7*h)
    (hy₁ : 20*u + 13*h ≤ 40*y) (hy₂ : 40*y ≤ 20*u + 17*h) :
    u < x+y ∧ x+y ≤ u+h ∧ h ≤ 20*(y-x) := by
  obtain ⟨ls, rs, gap⟩ := middle_strips hx₁ hx₂ hy₁ hy₂
  constructor
  · linarith
  constructor <;> linarith

end DecimalBlocks.SeparatedDigitSums
