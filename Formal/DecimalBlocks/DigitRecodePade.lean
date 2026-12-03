import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace DecimalBlocks.DigitRecodePade

open Finset Matrix

variable {R : Type*} [CommRing R]

/-- In particular R may be the truncated ring C[z]/(z^(n+1)).
The linear relation for the mask M may have a nonunit coefficient B. -/
theorem clear_mask (X M t A B : R) (q : ℕ → R) (k : ℕ)
    (h : A + B*M = 0) :
    (∑ i ∈ range (k+1), q i * B^(k-i) * (B*X - t*A)^i) =
      B^k * ∑ i ∈ range (k+1), q i * (X+t*M)^i := by
  have he : B*X - t*A = B*(X+t*M) := by linear_combination -t*h
  rw [he, mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hle : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [mul_pow]
  calc
    _ = (B^(k-i) * B^i) * (q i * (X+t*M)^i) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hle]

/-- Local divisibility after taking powers of one vanishing relation. -/
theorem local_power (w Q C : R) (r : ℕ) (h : w ∣ Q) :
    w^r ∣ C * Q^r :=
  dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h r) _

/-- Count all column factors in a minor simultaneously, including
repeated copies of the same factor. Take R = C[w] for local orders. -/
theorem det_column_orders {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (w : R) (r : ι → ℕ)
    (h : ∀ i j, w ^ r j ∣ A i j) :
    w ^ (∑ j, r j) ∣ A.det := by
  choose B hB using h
  have he : A.transpose =
      Matrix.of (fun i j => w ^ r i * (Matrix.of B).transpose i j) := by
    ext i j
    exact hB j i
  rw [← det_transpose A, he, det_mul_column, prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

end DecimalBlocks.DigitRecodePade
