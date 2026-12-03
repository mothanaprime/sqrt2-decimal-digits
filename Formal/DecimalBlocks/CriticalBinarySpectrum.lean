import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace DecimalBlocks.CriticalBinarySpectrum

/-- The endpoint contribution when a finite sum is shifted by one place. -/
private theorem shifted_sum (f : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ Finset.range n, f (j + 1)) + f 0 =
      (∑ j ∈ Finset.range n, f j) + f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    linarith

/-- The mean signed deviation of the carries is determined by the coefficient
sum and the two boundary carries. -/
theorem carry_signed_sum (c T : ℕ → ℤ)
    (recurr : ∀ j, c (j + 1) + T (j + 1) = 2 * T j) (n : ℕ) :
    (∑ j ∈ Finset.range n, (T j - 2)) =
      (∑ j ∈ Finset.range n, (c (j + 1) - 2)) + T n - T 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    linarith [recurr n]

/-- For positive integer carries only the value 1 contributes a negative
deviation from 2. The correction is twice the number of exceptional carries. -/
theorem carry_abs_sum (T : ℕ → ℤ) (hpos : ∀ j, 1 ≤ T j) (n : ℕ) :
    (∑ j ∈ Finset.range n, |T j - 2|) =
      (∑ j ∈ Finset.range n, (T j - 2)) +
        2 * ∑ j ∈ Finset.range n, (if T j = 1 then (1 : ℤ) else 0) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : T j = 1
  · norm_num [h]
  · have ht : 0 ≤ T j - 2 := by have := hpos j; omega
    simp [h, abs_of_nonneg ht]

/-- Under the binary carry recurrence, absolute coefficient deviations are
controlled by absolute carry deviations, with the boundary correction shown. -/
theorem coefficient_abs_sum_le (c T : ℕ → ℤ)
    (recurr : ∀ j, c (j + 1) + T (j + 1) = 2 * T j) (n : ℕ) :
    (∑ j ∈ Finset.range n, |c (j + 1) - 2|) ≤
      3 * (∑ j ∈ Finset.range n, |T j - 2|) + |T n - 2| - |T 0 - 2| := by
  have hpoint (j : ℕ) : |c (j + 1) - 2| ≤ 2 * |T j - 2| + |T (j + 1) - 2| := by
    have h : c (j + 1) - 2 = 2 * (T j - 2) - (T (j + 1) - 2) := by linarith [recurr j]
    rw [h]
    simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      using abs_sub (2 * (T j - 2)) (T (j + 1) - 2)
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun j _ => hpoint j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hshift := shifted_sum (fun j => |T j - 2|) n
  linarith

/-- Two ordered pairs come from each unordered representation except for the
diagonal. A possible carry deficiency is charged at this same index. -/
theorem unordered_surplus_row {u c prev curr diag bad : ℤ}
    (hdiag : 0 ≤ diag) (hbad : 0 ≤ bad) (hordered : 2 * u - diag ≤ c)
    (hcurr : 2 - bad ≤ curr) (hrec : c + curr = 2 * prev) :
    2 * max (u - 1) 0 ≤ 2 * max (prev - 2) 0 + diag + bad := by
  omega

/-- Summation over coefficient indices 1 through n uses the previous carries
at indices 0 through n-1. Only diagonal pairs and deficient carries are lost. -/
theorem unordered_surplus_sum (u c T diag bad : ℕ → ℤ) (n : ℕ)
    (hdiag : ∀ i, 0 ≤ diag i) (hbad : ∀ i, 0 ≤ bad i)
    (hordered : ∀ i, 2 * u i - diag i ≤ c i) (hcurr : ∀ i, 2 - bad i ≤ T i)
    (hrec : ∀ j, c (j + 1) + T (j + 1) = 2 * T j) :
    2 * (∑ j ∈ Finset.range n, max (u (j+1) - 1) 0) ≤
      2 * (∑ j ∈ Finset.range n, max (T j - 2) 0) +
        (∑ j ∈ Finset.range n, diag (j+1)) + ∑ j ∈ Finset.range n, bad (j+1) := by
  have h := Finset.sum_le_sum (s := Finset.range n) (fun j _ =>
    unordered_surplus_row (hdiag (j+1)) (hbad (j+1)) (hordered (j+1))
      (hcurr (j+1)) (hrec j))
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h

/-- For positive integer carries, the positive carry surplus equals the
coefficient surplus with exact corrections for the last carry and for ones. -/
theorem positive_carry_surplus (c T : ℕ → ℤ) (n : ℕ) (hpos : ∀ j, 1 ≤ T j)
    (hrec : ∀ j, c (j+1) + T (j+1) = 2 * T j) :
    (∑ j ∈ Finset.range n, max (T j - 2) 0) =
      (∑ j ∈ Finset.range n, (c (j+1) - 2)) + T n - T 0 +
        ∑ j ∈ Finset.range n, (if T j = 1 then (1 : ℤ) else 0) := by
  rw [← carry_signed_sum c T hrec n, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have := hpos j
  split_ifs <;> omega

end DecimalBlocks.CriticalBinarySpectrum
