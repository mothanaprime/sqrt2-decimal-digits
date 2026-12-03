import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Basic

namespace DecimalBlocks.TailPade

open Finset PowerSeries

/-- Twice the size of one shifted triangular layer. -/
theorem layer (d h : ℕ) :
    2 * (∑ i ∈ range h, (d+i+1)) = h*(2*d+h+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

/-- The number of distinct multiplier pivots, without rounding. -/
theorem pivots (h : ℕ) :
    2 * (∑ i ∈ range h, (i+1)) = h*(h+1) := by
  simpa using layer 0 h

theorem pivot_count (h : ℕ) :
    (∑ i ∈ range h, (i+1)) = h*(h+1)/2 := by
  have := pivots h
  omega

/-- The rectangular family with k+1 input layers and h multiplier layers. -/
theorem rectangle (k h : ℕ) :
    2 * (∑ d ∈ range (k+1), ∑ i ∈ range h, (d+i+1)) =
      (k+1)*h*(k+h+1) := by
  induction k with
  | zero => simpa using layer 0 h
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, layer]
    ring

/-- Two rational coordinates for each coefficient over the quadratic field. -/
theorem amplified_dimension (h : ℕ) :
    2 * (∑ d ∈ range (h+1), ∑ i ∈ range h, (d+i+1)) =
      h*(h+1)*(2*h+1) := by
  rw [rectangle]
  ring

/-- Cancelling 1-bX preserves every vanishing coefficient through N,
including the last one. Set b = 10 for the decimal specialization. -/
theorem strip_factor {R : Type*} [CommRing R] (b : R) (B : PowerSeries R)
    (N : ℕ)
    (vanish : ∀ i ≤ N, coeff R i ((1 - C R b * X) * B) = 0) :
    ∀ i ≤ N, coeff R i B = 0 := by
  intro i
  induction i with
  | zero =>
    intro hi
    have hz := vanish 0 hi
    rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_zero_X_mul,
        mul_zero, sub_zero] at hz
    exact hz
  | succ i ih =>
    intro hi
    have hs := vanish (i+1) hi
    rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul,
        ih (by omega), mul_zero, sub_zero] at hs
    exact hs

end DecimalBlocks.TailPade
