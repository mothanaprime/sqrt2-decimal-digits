import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowPeriodicGaps

open Polynomial

abbrev Step := ℕ × ℤ

/-- A step with gap k+h multiplies p by 10^h times the variable X=10^k. -/
noncomputable def multiplier : List Step → ℤ[X]
  | [] => 1
  | a :: w => multiplier w * (C ((10 : ℤ)^a.1) * X)

noncomputable def translation : List Step → ℤ[X]
  | [] => 0
  | a :: w => multiplier w * C a.2 + translation w

def propagate (x : ℤ) : List Step → ℤ → ℤ
  | [], p => p
  | a :: w, p => propagate x w (10^a.1*x*p + a.2)

/-- The product and translation polynomials recover the actual affine word. -/
theorem propagate_eq (w : List Step) (x p : ℤ) :
    propagate x w p = (multiplier w).eval x * p + (translation w).eval x := by
  induction w generalizing p with
  | nil => simp [propagate, multiplier, translation]
  | cons a w ih =>
    simp [propagate, multiplier, translation, ih]
    ring

/-- At X=10^k the linear part is the expected power of ten. -/
theorem multiplier_at_ten (w : List Step) (k : ℕ) :
    (multiplier w).eval ((10 : ℤ)^k) = 10^(w.length*k + (w.map Prod.fst).sum) := by
  induction w with
  | nil => simp [multiplier]
  | cons a w ih =>
    simp only [multiplier, eval_mul, eval_C, eval_X, ih, List.length_cons,
      List.map_cons, List.sum_cons]
    rw [← pow_add, ← pow_add]
    congr 1
    simp [Nat.add_mul]
    omega

/-- Finite residue calculation in the torsion-twist construction. The
congruence for the order of z / gamma and the fixed torsion component select
the required, possibly nonreal, algebraic root x. -/
theorem torsion_twist_hits {G : Type*} [CommGroup G] (z gamma x xi : G)
    (L k T : ℕ) (hunit : (z / gamma) ^ (L*k+T) = 1)
    (htorsion : gamma ^ (L*k+T) = xi) (hroot : x * z^T = xi) :
    (z^L)^k = x := by
  rw [div_pow, div_eq_one] at hunit
  apply mul_right_cancel (b := z^T)
  rw [← pow_mul, ← pow_add, hunit, htorsion, hroot]

/-- Advancing the starting phase transports a translation to another
nonzero translation after reduction modulo a screened prime. -/
theorem transport_translation {K : Type*} [Field K] (p c b a : K)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*(p+b)+c) - (a*p+c) = a*b ∧ a*b ≠ 0 := by
  exact ⟨by ring, mul_ne_zero ha hb⟩

/-- One traversal of the residue field by a nonconstant affine progression. -/
def translateEquiv {K : Type*} [Field K] (u p : K) (hu : u ≠ 0) : K ≃ K where
  toFun n := p + n*u
  invFun z := (z-p)/u
  left_inv n := by simp [hu]
  right_inv z := by simp [hu]

/-- A sign-reversed second half with the same multiplier factors the full
translation. At multiplier -1 in odd characteristic it remains nonzero. -/
theorem opposite_halves {K : Type*} [CommRing K] (a b p : K) :
    a*(a*p+b)-b = a^2*p + (a-1)*b := by ring

/-- If all the allowed multipliers are one modulo m, the actual numerator
follows the unweighted sum of the successive, possibly varying, corrections. -/
theorem variable_multipliers_sum_mod (p a c : ℕ → ℤ) (m : ℤ) (T : ℕ)
    (step : ∀ j < T, p (j+1) = a j * p j + c j)
    (oneMod : ∀ j < T, a j ≡ 1 [ZMOD m]) :
    ∀ j ≤ T, p j ≡ p 0 + ∑ i ∈ Finset.range j, c i [ZMOD m] := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hlt : j < T := hj
    rw [step j hlt, Finset.sum_range_succ, ← add_assoc]
    have h := ((oneMod j hlt).mul (ih hlt.le)).add_right (c j)
    simpa using h

/-- A walk with steps of absolute size at most B cannot leave a gap without
visiting one of the B consecutive banned integers to its left or right. -/
theorem stay_between_walls (S : ℕ → ℤ) {lo hi B : ℤ} {T : ℕ}
    (initial : lo ≤ S 0 ∧ S 0 ≤ hi)
    (step : ∀ j < T, |S (j+1) - S j| ≤ B)
    (lowerWall : ∀ j ≤ T, S j < lo-B ∨ lo ≤ S j)
    (upperWall : ∀ j ≤ T, S j ≤ hi ∨ hi+B < S j) :
    ∀ j ≤ T, lo ≤ S j ∧ S j ≤ hi := by
  intro j
  induction j with
  | zero => exact fun _ => initial
  | succ j ih =>
    intro hj
    have hlt : j < T := hj
    have hb := abs_le.mp (step j hlt)
    have prev := ih hlt.le
    have hl := lowerWall (j+1) hj
    have hu := upperWall (j+1) hj
    omega

theorem discrepancy_between_walls (S : ℕ → ℤ) {lo hi B : ℤ} {T : ℕ}
    (initial : lo ≤ S 0 ∧ S 0 ≤ hi)
    (step : ∀ j < T, |S (j+1) - S j| ≤ B)
    (lowerWall : ∀ j ≤ T, S j < lo-B ∨ lo ≤ S j)
    (upperWall : ∀ j ≤ T, S j ≤ hi ∨ hi+B < S j)
    {u v : ℕ} (hu : u ≤ T) (hv : v ≤ T) : |S v - S u| ≤ hi-lo := by
  have h := stay_between_walls S initial step lowerWall upperWall
  obtain ⟨lu,uu⟩ := h u hu
  obtain ⟨lv,uv⟩ := h v hv
  apply abs_le.mpr
  omega

end DecimalBlocks.PrimeWindowPeriodicGaps
