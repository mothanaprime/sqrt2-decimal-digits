import Mathlib.Tactic

namespace DecimalBlocks.CoefficientDifferences

/-- Forward differences, so that every displayed index is a natural number. -/
def diff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f => f
  | m + 1, f => fun j => diff m f (j+1) - diff m f j

/-- Differencing preserves the carry equation, including at the left endpoint. -/
theorem carry_diff (b : ℤ) (u c : ℕ → ℤ)
    (carry : ∀ j, b * u j = c j + u (j+1)) (m j : ℕ) :
    b * diff m u j = diff m c j + diff m u (j+1) := by
  induction m generalizing j with
  | zero => exact carry j
  | succ k ih =>
    simp only [diff, mul_sub, ih]
    ring

/-- A strict exit from either sign gives a lower bound for the signed coefficient. -/
theorem signed_exit {b g p q c : ℤ} (hb : 0 ≤ b) (carry : b*p = c+q) :
    (g ≤ p → q ≤ 0 → b*g ≤ c) ∧ (p ≤ -g → 0 ≤ q → c ≤ -(b*g)) := by
  constructor
  · intro hp hq
    have hprod := mul_le_mul_of_nonneg_left hp hb
    omega
  · intro hp hq
    have hprod := mul_le_mul_of_nonneg_left hp hb
    rw [mul_neg] at hprod
    omega

/-- The total variation is the net rise plus twice the downward variation. -/
theorem variation_drop (u : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range n, |u (j+1) - u j| =
      u n - u 0 + 2 * ∑ j ∈ Finset.range n, max 0 (u j - u (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rcases le_total (u n) (u (n+1)) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
      ring

private theorem parity_step {x y : ℤ} (h : x % 2 ≠ y % 2) : 1 ≤ |x-y| := by
  have hne : x ≠ y := fun e => h (congrArg (fun z => z % 2) e)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    omega
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    omega

/-- In a sequence with even values at odd indices, every odd value at an
interior even index contributes at least two units of variation. -/
theorem odd_peaks_variation (u : ℕ → ℤ) (evenOddIndex : ∀ k, u (2*k+1) % 2 = 0)
    (n : ℕ) :
    2 * ∑ j ∈ Finset.range n, (if u (2*j+2) % 2 = 1 then (1:ℤ) else 0)
      ≤ ∑ j ∈ Finset.range (2*n), |u (j+2) - u (j+1)| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := 2*n+1),
      Finset.sum_range_succ (n := 2*n)]
    have hpair : 2 * (if u (2*n+2) % 2 = 1 then (1:ℤ) else 0) ≤
        |u (2*n+2) - u (2*n+1)| + |u (2*n+3) - u (2*n+2)| := by
      split_ifs with h
      · have h1 : u (2*n+2) % 2 ≠ u (2*n+1) % 2 := by rw [h, evenOddIndex n]; decide
        have hend : u (2*n+3) % 2 = 0 := by simpa [Nat.mul_succ] using evenOddIndex (n+1)
        have h2 : u (2*n+3) % 2 ≠ u (2*n+2) % 2 := by rw [hend, h]; decide
        linarith [parity_step h1, parity_step h2]
      · positivity
    linarith

/-- Finite version of the lower bound used both for the binary expansion and
for a decimal prefix halved after an even integer part. -/
theorem height_from_odd_peaks (u : ℕ → ℤ) (evenOddIndex : ∀ k, u (2*k+1) % 2 = 0)
    (n : ℕ) :
    u 1 + 2 * (∑ j ∈ Finset.range n, if u (2*j+2) % 2 = 1 then (1:ℤ) else 0)
      - 2 * (∑ j ∈ Finset.range (2*n), max 0 (u (j+1)-u (j+2))) ≤ u (2*n+1) := by
  have h := odd_peaks_variation u evenOddIndex n
  have v := variation_drop (fun j => u (j+1)) (2*n)
  dsimp at v
  linarith

end DecimalBlocks.CoefficientDifferences
