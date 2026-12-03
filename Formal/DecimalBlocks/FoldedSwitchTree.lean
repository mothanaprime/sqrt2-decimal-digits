import Mathlib.Tactic

namespace DecimalBlocks.FoldedSwitchTree

/-- At two possible future switch times the two denominators have a
common decimal factor. Cancelling it preserves a full factor h. -/
theorem shared_factor (a b h k q r : ℤ) (hh : 0 < h)
    (hne : a * (h*k*r) ≠ b * (h*q)) :
    h ≤ |a * (h*k*r) - b * (h*q)| := by
  have h0 : a * (k*r) - b*q ≠ 0 := by
    intro he
    apply hne
    linear_combination h * he
  have h1 : 1 ≤ |a * (k*r) - b*q| := by
    rcases lt_or_gt_of_ne h0 with hl | hl
    · exact le_trans (by omega : 1 ≤ -(a*(k*r)-b*q)) (neg_le_abs _)
    · exact le_trans (by omega : 1 ≤ a*(k*r)-b*q) (le_abs_self _)
  rw [show a*(h*k*r)-b*(h*q) = h*(a*(k*r)-b*q) by ring,
    abs_mul, abs_of_pos hh]
  simpa using mul_le_mul_of_nonneg_left h1 hh.le

/-- If distinct candidate times are close in a shell, they must belong
to a bounded neighbourhood when the previous switch is far away. -/
theorem close_times (n m l N C : ℕ)
    (far : N ≤ 4*(m-n)) (close : 16*(l-m) ≤ N)
    (large : 16*C < N)
    (alt : l ≤ m+C ∨ m-n ≤ 2*(l-m)+C) :
    l ≤ m+C := by omega

/-- Successive switches within one dyadic shell separated by the
cross-cluster factor 3/2 cannot give three such gaps at large scale. -/
theorem bounded_jumps (N C a b c : ℕ) (ha : N ≤ a)
    (hc : c ≤ 2*N) (hab : 3*a ≤ 2*b+C) (hbc : 3*b ≤ 2*c+C)
    (hN : 5*C < N) : False := by omega

end DecimalBlocks.FoldedSwitchTree
