import Mathlib

namespace DecimalBlocks.CarryFilterRoots

open Matrix

/-- Replacing the exponent-zero column by the residual vector cannot make
the determinant smaller when that column has a nonzero integer weight. -/
theorem four_columns (A : Matrix (Fin 4) (Fin 4) ℂ) (b : Fin 4 → ℂ)
    (hb : 1 ≤ ‖b 0‖) (s : ℝ)
    (large : s ≤ ‖A.det‖)
    (small : ‖(A.updateCol 0 (fun k => ∑ i, b i • A k i)).det‖ < s) : False := by
  rw [det_updateCol_sum, smul_eq_mul, norm_mul] at small
  have h := mul_le_mul_of_nonneg_right hb (norm_nonneg A.det)
  rw [one_mul] at h
  exact (not_lt_of_ge (large.trans h)) small

/-- The finite-state potential at a root vanishes after a silent interval
if the nonzero norm lower bound is larger than the discounted tail. -/
theorem silence (a u v : ℂ) (L : ℕ) (K eps : ℝ) (ha : a ≠ 0)
    (link : u = a^L*v) (gap : u ≠ 0 → eps ≤ ‖u‖)
    (bound : ‖v‖ ≤ K) (cost : ‖a‖^L*K < eps) : v = 0 := by
  by_contra hv
  have nz : u ≠ 0 := link.symm ▸ mul_ne_zero (pow_ne_zero L ha) hv
  have h := gap nz
  rw [link, norm_mul, norm_pow] at h
  exact (not_lt_of_ge (h.trans (mul_le_mul_of_nonneg_left bound
    (pow_nonneg (norm_nonneg a) L)))) cost

end DecimalBlocks.CarryFilterRoots
