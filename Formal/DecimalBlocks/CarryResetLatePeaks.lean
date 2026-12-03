import Mathlib

namespace DecimalBlocks.CarryResetLatePeaks
open Finset

/-- An ordinary late decimal digit has no cost below zero after
removing the adjacent carry difference. Equality picks 8 or 6. -/
theorem digit_slack (d : ℤ) (hd : 0 ≤ d) (hu : d ≤ 9) (h : d ≠ 7) :
    (if d = 8 then 0 else 1) ≤ d - 9 * (if 8 ≤ d then 1 else 0) + 1 ∧
    (if d = 6 then 0 else 1) ≤ 6 - (d - 9 * (if 8 ≤ d then 1 else 0)) := by
  split_ifs <;> omega

/-- For both orientations, a positive excess is at least one step. -/
theorem lattice_step (k w j z : ℤ)
    (h : (0 ≤ w ∧ j = 360*k + 40*(25*w + 20*z)) ∨
         (w < 0 ∧ j = 360*k + 40*(15*(-w) + 20*z)))
    (hp : 360*k + 1000*max w 0 + 600*max (-w) 0 < j) :
    360*(k+|w|) + 800 ≤ j := by
  rw [abs_eq_max_neg]
  omega

/-- On any interval outside the positive set, a lower sum bound
limits the number of nonzero integer entries. -/
theorem negative_count (s : Finset ℕ) (a : ℕ → ℤ) (B : ℤ)
    (h : ∀ i ∈ s, a i ≤ 0) (hb : -B ≤ ∑ i ∈ s, a i) :
    ((s.filter fun i => a i ≠ 0).card : ℤ) ≤ B := by
  have h' : (∑ i ∈ s, (if a i ≠ 0 then (1 : ℤ) else 0)) ≤ ∑ i ∈ s, -(a i) := by
    apply sum_le_sum
    intro i hi
    have := h i hi
    split <;> omega
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, sum_neg_distrib] at h'
  omega

/-- Moving from M to 2M multiplies the old normalised squared charge by 1/4.
The total across scales is at most 4/3 of all new charges. -/
theorem dyadic_charge (v u : ℕ → ℝ) (n : ℕ) (h0 : v 0 = 0)
    (hn : 0 ≤ v n) (hs : ∀ j < n, v (j+1) ≤ v j/4 + u j) :
    3*(∑ j ∈ range n, v (j+1)) ≤ 4*(∑ j ∈ range n, u j) := by
  have h := sum_le_sum (s := range n) (fun j hj => hs j (mem_range.mp hj))
  rw [sum_add_distrib, ← sum_div] at h
  have ht := sum_range_succ' v n
  rw [sum_range_succ, h0] at ht
  linarith

end DecimalBlocks.CarryResetLatePeaks
