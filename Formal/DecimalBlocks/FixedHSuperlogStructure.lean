import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace DecimalBlocks.FixedHSuperlogStructure

open Finset

/-- Multiply the number of children by the finest interval length. -/
theorem one_refinement {parents children C v oldWidth newWidth : ℝ}
    (hw : 0 < oldWidth) (hw' : 0 < newWidth)
    (bound : children ≤ parents * C * (1 + v * oldWidth / newWidth)) :
    children * newWidth ≤
      (parents * oldWidth) * (C * (v + newWidth / oldWidth)) := by
  calc
    _ ≤ (parents * C * (1 + v * oldWidth / newWidth)) * newWidth :=
      mul_le_mul_of_nonneg_right bound hw'.le
    _ = _ := by field_simp; ring

/-- Iterate the interval-counting estimate over a prescribed sorted row list. -/
theorem joint_refinements (cells width : ℕ → ℝ) (C v : ℝ) (n : ℕ)
    (hc : 0 ≤ C) (hv : 0 ≤ v) (hw : ∀ i, 0 < width i)
    (start : cells 0 * width 0 ≤ C * v)
    (children : ∀ i, cells (i+1) ≤ cells i * C * (1+v*width i/width (i+1))) :
    cells n * width n ≤ C * v * ∏ i ∈ range n, (C * (v+width (i+1)/width i)) := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    calc
      _ ≤ (cells n*width n)*(C*(v+width (n+1)/width n)) :=
        one_refinement (hw n) (hw (n+1)) (children n)
      _ ≤ _ := by
        simpa only [prod_range_succ, mul_assoc] using
          mul_le_mul_of_nonneg_right ih (mul_nonneg hc
            (add_nonneg hv (div_nonneg (hw (n+1)).le (hw n).le)))

/-- Weighted sum of all gap lists when their individual gaps range over S. -/
theorem all_gap_lists (S : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) :
    (∑ p ∈ Fintype.piFinset (fun _ : Fin m => S), ∏ i, w (p i)) =
      (∑ k ∈ S, w k)^m := by
  exact (sum_pow' S w m).symm

/-- Dropping the lists with no short gap costs at most a union bound across
the m positions. Here b is the retained one-gap mass and a the full mass. -/
theorem one_short_gap {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (m : ℕ) :
    a^(m+1) - b^(m+1) ≤ (m+1:ℕ) * a^m * (a-b) := by
  have ha := hb.trans hba
  induction m with
  | zero => simp
  | succ m ih =>
    have bd := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hb hba (m+1)) (sub_nonneg.mpr hba)
    calc
      _ = (a^(m+1)-b^(m+1))*a + b^(m+1)*(a-b) := by
        rw [pow_succ a (m+1), pow_succ b (m+1)]
        ring
      _ ≤ ((m+1:ℕ) * a^m * (a-b))*a + a^(m+1)*(a-b) :=
        add_le_add (mul_le_mul_of_nonneg_right ih ha) bd
      _ = _ := by push_cast; rw [pow_succ a m]; ring

/-- The raw Poisson moments up to degree four give the centered bound used
to control the modulus of the partial-count path. -/
theorem poisson_centered_fourth (t : ℝ) :
    (t^4+6*t^3+7*t^2+t) - 4*t*(t^3+3*t^2+t) +
      6*t^2*(t^2+t) - 4*t^3*t + t^4 = 3*t^2+t := by ring

/-- At the mesh scale mean increment at least one, the normalized Poisson
fourth moment is bounded by four times the square of time. -/
theorem fourth_moment_on_mesh {mu dt : ℝ} (h : 1 ≤ mu*dt) :
    3*mu^2*dt^2 + mu*dt ≤ 4*mu^2*dt^2 := by
  have hn : 0 ≤ mu*dt := by linarith
  nlinarith only [mul_nonneg hn (sub_nonneg.mpr h)]

end DecimalBlocks.FixedHSuperlogStructure
