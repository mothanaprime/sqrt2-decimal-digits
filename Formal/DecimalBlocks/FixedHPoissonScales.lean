import Mathlib.Tactic

namespace DecimalBlocks.FixedHPoissonScales

/-- Membership is expressed in the mark coordinates of the initial scale. -/
theorem rectangle_test {Q L f l e τ : ℝ} (qp : 0<Q) (lp : 0<L) (fp : 0<f) :
    (0<l ∧ l<Q*f ∧ |e| ≤ τ/(Q*f*L)) ↔
      (0<l/Q ∧ l/Q<f ∧ |Q*L*e| ≤ τ/f) := by
  have pq : 0<Q*f*L := by positivity
  rw [div_pos_iff_of_pos_right qp, div_lt_iff₀ qp,
    abs_mul, abs_of_pos (mul_pos qp lp), le_div_iff₀ pq, le_div_iff₀ fp]
  ring_nf

/-- An atom cannot leave and then re-enter as the width grows and the
vertical error threshold falls. -/
theorem no_reentry {x y a b c τ : ℝ} (pa : 0<a) (ab : a≤b) (bc : b≤c) (pt : 0≤τ)
    (early : x<a) (late : |y|≤τ/c) : x<b ∧ |y|≤τ/b := by
  exact ⟨lt_of_lt_of_le early ab, late.trans (div_le_div_of_nonneg_left pt
    (lt_of_lt_of_le pa ab) bc)⟩

/-- The areas common to an old rectangle and a later one, and the
newly entered area. The expansion factor f is 10^d in the scale process. -/
theorem overlap_and_arrivals {a f τ : ℝ} (pa : 0<a) (pf : 0<f) :
    a*(2*τ/(a*f))=2*τ/f ∧
    (a*f-a)*(2*τ/(a*f))=2*τ*(1-1/f) := by
  constructor <;> field_simp <;> ring

theorem one_step_means (μ : ℝ) :
    μ/10+9*μ/10=μ ∧ μ*(1-1/10)=9*μ/10 := by constructor <;> ring

end DecimalBlocks.FixedHPoissonScales
