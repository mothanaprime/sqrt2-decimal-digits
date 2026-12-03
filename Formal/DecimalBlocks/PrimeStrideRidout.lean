import DecimalBlocks.RidoutWindows
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace DecimalBlocks.PrimeStrideRidout

/-- The actual signed return for a multiple of the stride survives a common
translation after its nearest-integer witness is translated as well. -/
theorem translate_error (x : ℝ) (i q c : ℕ) (a p : ℤ)
    (hq : 0 < q) :
    (10:ℝ)^i * ((10:ℝ)^q-1) * c * (x + a/((10:ℝ)^q-1)) -
      ((p:ℝ) + (10:ℝ)^i*c*a) =
    (10:ℝ)^i * ((10:ℝ)^q-1) * c * x - p := by
  have h : (10:ℝ)^q - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
  field_simp
  ring

/-- The geometric factor 1+B+...+B^(t-1) has residue t modulo
any divisor of B-1. -/
theorem geometric_residue (B m : ℕ) (h : Nat.ModEq m B 1) (t : ℕ) :
    Nat.ModEq m (∑ j ∈ Finset.range t, B^j) t := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    simpa using ih.add (h.pow t)

/-- Logarithmic lower bound for the reduced Pell norm, using the
denominator form of Ridout as a hypothesis. Here n=N*10^i and u=10^d-1. -/
theorem norm_log_lower (a b n u C e : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hn : 0 < n) (hu : 0 < u) (hC : 0 < C)
    (he : 0 ≤ e) (he1 : e ≤ 1)
    (hit : |Real.sqrt 2-a/b| * (n*u) < 1)
    (rid : C ≤ |Real.sqrt 2-a/b| * b^(1+e) * u) :
    (1-e)*Real.log n + 2*Real.log C ≤
      (1+e)*(Real.log |a^2-2*b^2| + Real.log u) := by
  let E := |Real.sqrt 2-a/b|
  change E*(n*u) < 1 at hit
  change C ≤ E*b^(1+e)*u at rid
  have hE : 0 < E := by
    by_contra! bad
    have h0 : E = 0 := le_antisymm bad (abs_nonneg _)
    rw [h0] at rid
    linarith
  have hs : (1:ℝ) ≤ Real.sqrt 2 := by norm_num
  have hab : 0 ≤ a/b := div_nonneg ha hb.le
  have huv : 0 < Real.sqrt 2+a/b := by linarith
  have heq : |a^2-2*b^2| = E*b^2*(Real.sqrt 2+a/b) := by
    have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have heq' : a^2-2*b^2 = -((Real.sqrt 2-a/b)*b^2*(Real.sqrt 2+a/b)) := by
      field_simp
      nlinarith only [congrArg (fun z : ℝ => z*b^4) hsq]
    rw [heq', abs_neg, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hb), abs_of_pos huv]
  have hlogHit := Real.log_le_log (mul_pos hE (mul_pos hn hu)) hit.le
  rw [Real.log_one, Real.log_mul hE.ne' (mul_pos hn hu).ne', Real.log_mul hn.ne' hu.ne'] at hlogHit
  have hbe := Real.rpow_pos_of_pos hb (1+e)
  have hlogRid := Real.log_le_log hC rid
  rw [Real.log_mul (mul_pos hE hbe).ne' hu.ne', Real.log_mul hE.ne' hbe.ne',
    Real.log_rpow hb] at hlogRid
  have hfactor : 0 ≤ Real.log (Real.sqrt 2+a/b) := Real.log_nonneg (by linarith)
  rw [heq, Real.log_mul (mul_pos hE (sq_pos_of_pos hb)).ne' huv.ne',
      Real.log_mul hE.ne' (sq_pos_of_pos hb).ne', Real.log_pow]
  push_cast
  have hbound : Real.log n + Real.log C ≤ (1+e)*Real.log b := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hbound) (sub_nonneg.mpr he1),
    mul_nonneg (sub_nonneg.mpr hlogRid) (show 0 ≤ 1+e by linarith),
    mul_nonneg hfactor (show 0 ≤ 1+e by linarith)]

end DecimalBlocks.PrimeStrideRidout
