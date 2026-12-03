import Mathlib

namespace DecimalBlocks.CarrySignedPairDigits

/-- Distance from an incoming signed carry to the two harmless carries. -/
def cost (m : ℤ) : ℤ := max 0 (max m (-m-1))

/-- A column containing k signed base-100 digits can pay for an interior
output digit and any increase in the carry cost. -/
theorem charge (m c k : ℤ) (hk : 0 ≤ k) (lo : -99*k ≤ c) (hi : c ≤ 99*k) :
    cost ((m+c)/100) + (if 1 ≤ (m+c)%100 ∧ (m+c)%100 ≤ 98 then 1 else 0)
      ≤ cost m + k := by
  unfold cost
  split <;> omega

/-- Sum the column inequality, moving from the right edge to the left. -/
theorem sweep (p a k : ℕ → ℤ)
    (h : ∀ i, p (i+1) + a i ≤ p i + k i) (n : ℕ) :
    p n + ∑ i ∈ Finset.range n, a i ≤ p 0 + ∑ i ∈ Finset.range n, k i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := h n
    omega

end DecimalBlocks.CarrySignedPairDigits
