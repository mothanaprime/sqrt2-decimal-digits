import DecimalBlocks.ShiftedNormPrimePowerRuns
import Mathlib.LinearAlgebra.Vandermonde

namespace DecimalBlocks.ShiftedNormCappedMass

open Polynomial
open scoped BigOperators

/-- A common modulus caps the product of the divisors of polynomial values at
distinct points. At a common quadratic denominator the modulus costs two copies. -/
theorem product_dvd_vandermonde {d m : ℕ} (f : ℤ[X]) (hf : f.Monic)
    (degree : f.natDegree = d) (U : ℤ) (v g : Fin (d+m) → ℤ)
    (modulus : ∀ i, g i ∣ U) (values : ∀ i, g i ∣ f.eval (v i)) :
    (∏ i, g i) ∣ U^d * ∏ i, ∏ j ∈ Finset.Ioi i, (v j-v i) := by
  classical
  let p (j : Fin (d+m)) : ℤ[X] := if j.val<d then X^j.val else f*X^(j.val-d)
  let scale (j : Fin (d+m)) : ℤ := if j.val<d then U else 1
  let A : Matrix (Fin (d+m)) (Fin (d+m)) ℤ := Matrix.of fun i j => (p j).eval (v i)
  have hd (j) : (p j).natDegree = j.val := by
    dsimp [p]
    split_ifs with h
    · simp
    · rw [natDegree_mul hf.ne_zero (pow_ne_zero _ X_ne_zero), degree, natDegree_X_pow]
      omega
  have hm (j) : (p j).Monic := by
    dsimp [p]
    split_ifs
    · exact monic_X_pow _
    · exact hf.mul (monic_X_pow _)
  have detA : (Matrix.vandermonde v).det = A.det :=
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v p hd hm
  have scales : (∏ j, scale j) = U^d := by
    rw [Fin.prod_univ_add]
    simp [scale, Fin.castAdd, Fin.natAdd]
  have entry (i j) : g i ∣ scale j*A i j := by
    dsimp [scale,A,p]
    split_ifs with h
    · exact dvd_mul_of_dvd_left (modulus i) _
    · simp only [one_mul, eval_mul, eval_pow, eval_X]
      exact dvd_mul_of_dvd_left (values i) _
  choose B hB using entry
  have decomp : (Matrix.of fun i j => scale j*A i j) =
      Matrix.of fun i j => g i*B i j := Matrix.ext fun i j => hB i j
  refine ⟨(Matrix.of B).det, ?_⟩
  rw [← Matrix.det_vandermonde, detA, ← scales, ← Matrix.det_mul_row, decomp]
  exact Matrix.det_mul_column g (Matrix.of B)

/-- Multiplication to a common decimal denominator preserves every original norm divisor. -/
theorem scaled_value (g u Q T : ℤ) (h : g ∣ u^2-2*Q^2) :
    g ∣ (T*u)^2-2*(T*Q)^2 := by
  convert dvd_mul_of_dvd_right h (T^2) using 1
  ring

/-- The quadratic case applied directly to rows before denominator normalization. -/
theorem quadratic_rows {m : ℕ} (U commonQ : ℤ) (u Q T g : Fin (2+m) → ℤ)
    (modulus : ∀ i, g i ∣ U) (norms : ∀ i, g i ∣ (u i)^2-2*(Q i)^2)
    (same : ∀ i, T i*Q i = commonQ) :
    (∏ i, g i) ∣ U^2 * ∏ i, ∏ j ∈ Finset.Ioi i, (T j*u j-T i*u i) := by
  let f : ℤ[X] := X^2 - C (2*commonQ^2)
  apply product_dvd_vandermonde f (monic_X_pow_sub_C _ (by decide : 2≠0))
    (show f.natDegree = 2 from natDegree_X_pow_sub_C) U (fun i => T i*u i) g modulus
  intro i
  simp only [f, eval_sub, eval_pow, eval_X, eval_C]
  rw [←same i]
  exact scaled_value _ _ _ _ (norms i)

/-- The constant-size contradiction used after selecting a subset of exceptional rows. -/
theorem packing_contradiction {m ε H J B : ℝ} (jp : 0<J)
    (budget : 4*B < ε*m*J) (short : 2*H*J ≤ ε*m)
    (det : ε*m*J ≤ 2*B + H*J^2) : False := by
  nlinarith only [budget, det, mul_le_mul_of_nonneg_right short jp.le]

/-- A crossing with a small endpoint touches a boundary of a small run, independent
of the length of the run. The edge at s represents decimal digit s+1. -/
theorem small_run_boundary (M : ℕ → ℕ) (change : ℕ → Prop) {n d Y : ℕ}
    (keep : ∀ s, ¬change s → M (s+1)=M s)
    (cross : ∃ s, n≤s ∧ s<n+d ∧ change s)
    (small : M n≤Y ∨ M (n+d)≤Y) :
    ∃ s, n≤s ∧ s<n+d ∧ change s ∧ (M s≤Y ∨ M (s+1)≤Y) := by
  by_contra h
  have clear (s) (hs : n≤s) (ht : s<n+d) (hc : change s) : Y<M s ∧ Y<M (s+1) := by
    have hh : ¬(M s≤Y ∨ M (s+1)≤Y) := fun hh => h ⟨s,hs,ht,hc,hh⟩
    omega
  have same (r : ℕ) (hr : r≤d) : M (n+r)≤Y ↔ M n≤Y := by
    induction r with
    | zero => simp
    | succ r ih =>
      have prev := ih (show r≤d by omega)
      by_cases hc : change (n+r)
      · have hg := clear (n+r) (by omega) (by omega) hc
        change M (n+r+1)≤Y ↔ M n≤Y
        omega
      · change M (n+r+1)≤Y ↔ M n≤Y
        rw [keep _ hc]; exact prev
  have start := small.elim id (same d le_rfl).mp
  obtain ⟨s,hs,ht,hc⟩ := cross
  have low := (same (s-n) (by omega)).mpr start
  rw [Nat.add_sub_of_le hs] at low
  exact (not_le_of_gt (clear s hs ht hc).1) low

end DecimalBlocks.ShiftedNormCappedMass
