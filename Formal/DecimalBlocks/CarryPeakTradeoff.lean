import Mathlib

namespace DecimalBlocks.CarryPeakTradeoff
open Finset

/-- Gain from replacing a convex combination by the larger reading. -/
theorem gain (x y t w u : ℝ) (lo : 1/20 ≤ t) (hi : t ≤ 19/20)
    (diff : x-y = 7200*w-8000*u) :
    (1-t)*x+t*y+360*|w|-400*|u| ≤ max x y := by
  have h : 360*|w|-400*|u| ≤ |x-y|/20 := by
    have s := abs_add_le (x-y) (8000*u)
    rw [show x-y+8000*u = 7200*w by linarith, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<7200), abs_of_pos (by norm_num : (0:ℝ)<8000)] at s
    linarith
  rcases le_total x y with hxy|hxy
  · rw [max_eq_right hxy]
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hxy)]
  · rw [max_eq_left hxy]
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hxy)]

/-- Abel comparison for decreasing nonnegative weights, with signed summands. -/
theorem abel (f w : ℕ → ℝ) (hw : Antitone w) (hn : ∀ i, 0 ≤ w i)
    (h : ∀ k, 0 ≤ ∑ i ∈ range k, f i) (n : ℕ) :
    0 ≤ ∑ i ∈ range n, w i * f i := by
  have aux : ∀ k, w k * (∑ i ∈ range k, f i) ≤ ∑ i ∈ range k, w i * f i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ]
      have s := mul_le_mul_of_nonneg_right (hw (Nat.le_succ k)) (h (k+1))
      rw [sum_range_succ] at s
      linarith
  exact (mul_nonneg (hn n) (h n)).trans (aux n)

/-- Pair fee summed by the larger ordinal. -/
theorem ordinal (i j k : ℝ) (hi : 0 < i) (hik : i ≤ k) (hjk : j ≤ k) :
    1/k ≤ 1/max i j := by
  exact one_div_le_one_div_of_le (hi.trans_le (le_max_left _ _)) (max_le hik hjk)

theorem trade (r k n e : ℝ)
    (h : 360*n ≤ 3960*r+6000*k+e) :
    n ≤ 11*r+(50/3)*k+e/360 := by linarith

theorem alternative (r k : ℝ) (h : 0.997 ≤ 11*r+(50/3)*k) :
    0.045 ≤ r ∨ 0.03 ≤ k := by by_contra! he; linarith

end DecimalBlocks.CarryPeakTradeoff
