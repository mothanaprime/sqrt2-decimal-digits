import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowShortLabels

open Finset

private theorem square_eq_pairs (n : ℕ) : n ^ 2 = 2 * n.choose 2 + n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    nlinarith

/-- In buckets of mean occupancy at least two, the square of total
occupancy is at most four times the bucket count times the pair count. -/
theorem bucket_pairs {ι : Type*} (bins : Finset ι) (n : ι → ℕ)
    (dense : 2 * bins.card ≤ ∑ c ∈ bins, n c) :
    (∑ c ∈ bins, n c) ^ 2 ≤
      4 * bins.card * ∑ c ∈ bins, (n c).choose 2 := by
  have cs := sq_sum_le_card_mul_sum_sq (s := bins) (f := n)
  have sumsq : ∑ c ∈ bins, (n c) ^ 2 =
      2 * (∑ c ∈ bins, (n c).choose 2) + ∑ c ∈ bins, n c := by
    simp_rw [square_eq_pairs, sum_add_distrib, mul_sum]
  rw [sumsq] at cs
  nlinarith [Nat.mul_le_mul_right (∑ c ∈ bins, n c) dense]

/-- The threshold and constants used when the right endpoints are
partitioned into time blocks, error intervals and numerator classes.
`B` counts all buckets, and `C` counts their unordered pairs. -/
theorem short_label_pair_bound {P N T W S B C : ℝ}
    (hP : 0 ≤ P) (hT : 0 < T) (hC : 0 ≤ C)
    (retained : P ≤ 8 * S) (buckets : B * T ≤ 2 * N * W)
    (threshold : 32 * N * W ≤ T * P)
    (pairs : 2 * B ≤ S → S ^ 2 ≤ 4 * B * C) :
    T * P ^ 2 ≤ 512 * N * W * C := by
  have dense : 2 * B ≤ S := by
    apply le_of_mul_le_mul_right (a := T) _ hT
    nlinarith [mul_le_mul_of_nonneg_right retained hT.le]
  calc
    T * P ^ 2 ≤ T * (8 * S) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hP retained]) hT.le
    _ = (64 * T) * S ^ 2 := by ring
    _ ≤ (64 * T) * (4 * B * C) :=
      mul_le_mul_of_nonneg_left (pairs dense) (by positivity)
    _ = (256 * C) * (B * T) := by ring
    _ ≤ (256 * C) * (2 * N * W) :=
      mul_le_mul_of_nonneg_left buckets (by positivity)
    _ = _ := by ring

/-- A common left endpoint cancels, and two errors in the same half-open
interval produce a strictly smaller error than the interval length. -/
theorem difference_hit {x a h : ℝ} (p₀ p₁ Q₀ Q₁ : ℤ)
    (lo₀ : a ≤ p₀ - x * Q₀) (hi₀ : p₀ - x * Q₀ < a + h)
    (lo₁ : a ≤ p₁ - x * Q₁) (hi₁ : p₁ - x * Q₁ < a + h) :
    |((p₁ - p₀ : ℤ) : ℝ) - x * ((Q₁ - Q₀ : ℤ) : ℝ)| < h := by
  push_cast
  rw [abs_lt]
  constructor <;> linarith

/-- Two odd numerators with even denominator difference force a Pell
norm divisible by four at the new time pair. -/
theorem difference_norm_four (p₀ p₁ Q : ℤ)
    (hp₀ : Odd p₀) (hp₁ : Odd p₁) (hQ : Even Q) :
    4 ∣ (p₁ - p₀) ^ 2 - 2 * Q ^ 2 := by
  obtain ⟨a, ha⟩ := hp₀
  obtain ⟨b, hb⟩ := hp₁
  obtain ⟨c, hc⟩ := hQ
  refine ⟨(b - a) ^ 2 - 2 * c ^ 2, ?_⟩
  rw [ha, hb, hc]
  ring

end DecimalBlocks.PrimeWindowShortLabels
