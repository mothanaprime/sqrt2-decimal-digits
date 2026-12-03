import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots

namespace DecimalBlocks.PrimeWindowAlgebraicNormSeparation

open Polynomial
open scoped BigOperators

/-- Coefficient bound for the absolute value on the closed real unit interval. -/
def coefficientMass (p : ℝ[X]) : ℝ :=
  ∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j|

theorem coefficientMass_nonneg (p : ℝ[X]) : 0 ≤ coefficientMass p := by
  unfold coefficientMass
  positivity

theorem abs_eval_le_coefficientMass (p : ℝ[X]) {t : ℝ} (ht : |t| ≤ 1) :
    |p.eval t| ≤ coefficientMass p := by
  rw [eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)

/-- Shift the coefficient sequence down by the number of retained terms. -/
noncomputable def tailAfter (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p
  | m+1 => (tailAfter p m).divX

theorem coeff_tailAfter (p : ℝ[X]) (m j : ℕ) :
    (tailAfter p m).coeff j = p.coeff (m+j) := by
  induction m generalizing j with
  | zero => simp [tailAfter]
  | succ m ih => simp [tailAfter, coeff_divX, ih, Nat.add_comm, Nat.add_left_comm]

/-- Exact finite Taylor truncation, including all orders beyond the degree. -/
theorem eval_taylor_truncation (f : ℝ[X]) (α t : ℝ) (m : ℕ) :
    f.eval (α+t) =
      (∑ j ∈ Finset.range m, (taylor α f).coeff j * t^j) +
        t^m*(tailAfter (taylor α f) m).eval t := by
  rw [add_comm α t, ← taylor_eval]
  generalize taylor α f = p
  induction m with
  | zero => simp [tailAfter]
  | succ m ih =>
    have h := congrArg (fun q : ℝ[X] => q.eval t) (divX_mul_X_add (tailAfter p m))
    simp only [eval_add, eval_mul, eval_X, eval_C, coeff_tailAfter, Nat.add_zero] at h
    rw [Finset.sum_range_succ, pow_succ, tailAfter]
    linear_combination ih - t^m*h

/-- A quantitative homogeneous Taylor estimate at every order, with explicit
constant.  The homogeneity exponent is m+k; no simplicity or root assumption
is needed at this stage. -/
theorem homogeneous_truncation_bound (f : ℝ[X]) (α : ℝ) (m k : ℕ) {P Q : ℝ}
    (hQ : 1 ≤ Q) (he : |P-α*Q| ≤ 1) :
    |Q^(k+m)*f.eval (P/Q) -
      Q^(k+m)*(∑ j ∈ Finset.range m, (taylor α f).coeff j*((P-α*Q)/Q)^j)| ≤
    coefficientMass (tailAfter (taylor α f) m)*Q^k*|P-α*Q|^m := by
  let e := P-α*Q
  have qpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have frac : P/Q = α+e/Q := by dsimp [e]; field_simp
  have small : |e/Q| ≤ 1 := by
    rw [abs_div, abs_of_pos qpos, div_le_one qpos]
    exact he.trans hQ
  have scale : Q^(k+m)*(e/Q)^m = Q^k*e^m := by
    rw [pow_add, div_pow]
    field_simp
    ring
  have eq : Q^(k+m)*f.eval (P/Q) -
      Q^(k+m)*(∑ j ∈ Finset.range m, (taylor α f).coeff j*(e/Q)^j) =
      (Q^k*e^m)*(tailAfter (taylor α f) m).eval (e/Q) := by
    rw [frac, eval_taylor_truncation f α (e/Q) m, ← scale]
    ring
  change |Q^(k+m)*f.eval (P/Q) - _| ≤ _*Q^k*|e|^m
  rw [eq, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos qpos]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left (abs_eval_le_coefficientMass _ small)
      (show 0 ≤ Q^k*|e|^m by positivity)

/-- First-order approximation at a root with a constant depending only on
the real polynomial, uniformly over all its real roots and all k. -/
theorem root_bound_uniform (f : ℝ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ), f.eval α = 0 → ∀ (k : ℕ) (P Q : ℝ),
      1 ≤ Q → |P-α*Q| ≤ 1 →
      |Q^(k+2)*f.eval (P/Q)-f.derivative.eval α*Q^(k+1)*(P-α*Q)| ≤
        C*Q^k*(P-α*Q)^2 := by
  classical
  by_cases hz : f = 0
  · subst f
    exact ⟨0, le_rfl, by simp⟩
  let bound := fun α => coefficientMass (tailAfter (taylor α f) 2)
  refine ⟨∑ α ∈ f.roots.toFinset, bound α, Finset.sum_nonneg
    (fun _ _ => coefficientMass_nonneg _), ?_⟩
  intro α ha k P Q hQ he
  have qpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have member : α ∈ f.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hz).mpr ha)
  have hc := Finset.single_le_sum (f := bound) (fun α _ => coefficientMass_nonneg _) member
  have h := homogeneous_truncation_bound f α 2 k hQ he
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, taylor_coeff_zero,
    ha, zero_mul, taylor_coeff_one, pow_one] at h
  have scale : Q^(k+2)*(f.derivative.eval α*((P-α*Q)/Q)) =
      f.derivative.eval α*Q^(k+1)*(P-α*Q) := by
    rw [pow_succ Q (k+1)]
    field_simp
    ring
  rw [scale, sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (sq_nonneg _))

/-- Applied in the polynomial's actual degree, including integer
numerators and all positive integer denominators. -/
theorem integer_polynomial_root_bound (f : ℤ[X]) (degree : 2 ≤ f.natDegree) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ), (f.map (Int.castRingHom ℝ)).eval α = 0 →
      ∀ (P : ℤ) (Q : ℕ), 0 < Q → |(P:ℝ)-α*Q| ≤ 1 →
      |(Q:ℝ)^f.natDegree*(f.map (Int.castRingHom ℝ)).eval ((P:ℝ)/Q) -
        (f.map (Int.castRingHom ℝ)).derivative.eval α*(Q:ℝ)^(f.natDegree-1)*((P:ℝ)-α*Q)| ≤
      C*(Q:ℝ)^(f.natDegree-2)*((P:ℝ)-α*Q)^2 := by
  obtain ⟨C,hC,h⟩ := root_bound_uniform (f.map (Int.castRingHom ℝ))
  refine ⟨C,hC,?_⟩
  intro α hα P Q hQ he
  have row := h α hα (f.natDegree-2) P Q (by exact_mod_cast hQ) he
  rwa [show f.natDegree-2+2=f.natDegree by omega,
    show f.natDegree-2+1=f.natDegree-1 by omega] at row

/-- In degrees at most one the Taylor remainder vanishes identically. -/
theorem linear_root_exact {f : ℝ[X]} (degree : f.natDegree ≤ 1) {α P Q : ℝ}
    (root : f.eval α = 0) (hQ : Q ≠ 0) :
    Q*f.eval (P/Q) = f.derivative.eval α*(P-α*Q) := by
  obtain ⟨a,c,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one degree
  simp at root ⊢
  field_simp
  linear_combination Q*root

/-- The homogeneous evaluation is an actual integer, with its coefficients
displayed even when the rational input is not reduced. -/
theorem homogeneous_integer_evaluation (f : ℤ[X]) (P : ℤ) {Q : ℕ} (hQ : 0 < Q) :
    (Q:ℝ)^f.natDegree*(f.map (Int.castRingHom ℝ)).eval ((P:ℝ)/Q) =
    ((∑ j ∈ Finset.range (f.natDegree+1), f.coeff j*P^j*(Q:ℤ)^(f.natDegree-j) : ℤ) : ℝ) := by
  have qpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  rw [eval_map, eval₂_eq_sum_range, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ f.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hpow : (Q:ℝ)^f.natDegree = (Q:ℝ)^(f.natDegree-j)*(Q:ℝ)^j := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, div_pow]
  field_simp
  ring

end DecimalBlocks.PrimeWindowAlgebraicNormSeparation
