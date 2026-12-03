import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

namespace DecimalBlocks.AlgebraicTailVectors

open MvPolynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

noncomputable def ray (x : ι → ℚ) (v : ι → ℝ) :
    MvPolynomial ι ℚ →+* Polynomial ℝ :=
  eval₂Hom (Polynomial.C.comp (algebraMap ℚ ℝ))
    (fun j => Polynomial.C (x j : ℝ) + Polynomial.C (v j) * Polynomial.X)

omit [Fintype ι] in
theorem eval_ray (x : ι → ℚ) (v : ι → ℝ) (t : ℝ) (P : MvPolynomial ι ℚ) :
    (ray x v P).eval t = aeval (fun j => (x j : ℝ) + v j*t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ray]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j h => simp [ray] at h ⊢; exact Or.inl h

omit [Fintype ι] in
private theorem cast_eval (x : ι → ℚ) (P : MvPolynomial ι ℚ) :
    aeval (fun j => (x j : ℝ)) P = (eval x P : ℝ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j h => simp [h]

/-- Differentiate the rational polynomial along the real direction at a
rational base point. The weights of the direction are individually rational. -/
theorem first_ray (x : ι → ℚ) (v : ι → ℝ) (P : MvPolynomial ι ℚ) :
    (ray x v P).derivative.eval 0 = ∑ j, (eval x (pderiv j P) : ℝ)*v j := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [ray,pderiv_C]
  | add p q hp hq => simp [hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p i hp =>
    have zer : (ray x v p).eval 0 = (eval x p : ℝ) := by
      simpa using (eval_ray x v 0 p).trans (by simpa using cast_eval x p)
    rw [map_mul,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_mul,hp,zer]
    have rX : ray x v (X i) = Polynomial.C (x i : ℝ) + Polynomial.C (v i) * Polynomial.X := by
      simp [ray]
    simp only [rX,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_C,mul_zero,add_zero,Polynomial.derivative_add,Polynomial.derivative_C,
      Polynomial.derivative_mul,zero_mul,Polynomial.derivative_X,mul_one,zero_add]
    simp only [pderiv_mul,map_add,map_mul,MvPolynomial.eval_X,Rat.cast_add,Rat.cast_mul,add_mul,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
    · simp [pderiv_X,Pi.single_apply,Finset.mul_sum]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h; simp [Ne.symm h]
      · simp

omit [Fintype ι] in
/-- The coefficient at m of X_i times the i-th partial derivative has
the original monomial back, with the multiplier m_i. -/
theorem euler_coeff (P : MvPolynomial ι ℚ) (m : ι →₀ ℕ) (i : ι) :
    coeff m (X i * pderiv i P) = (m i : ℚ) * coeff m P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n r =>
    rw [X_mul_pderiv_monomial,coeff_smul,coeff_monomial]
    by_cases h : n=m
    · subst n; simp [nsmul_eq_mul]
    · simp [h,Ne.symm h]
  | add p q hp hq => simp [mul_add,hp,hq]

/-- A rational polynomial invariant along a direction with rationally
independent coordinates is constant. Only rational base points are required. -/
theorem constant_of_invariant_rational_ray (P : MvPolynomial ι ℚ) (v : ι → ℝ)
    (indep : LinearIndependent ℚ v)
    (invar : ∀ (x : ι → ℚ) (t : ℝ),
      aeval (fun j => (x j : ℝ) + v j*t) P = (eval x P : ℝ)) :
    P = C (coeff 0 P) := by
  classical
  have allzero (i : ι) : pderiv i P = 0 := by
    apply MvPolynomial.funext
    intro x
    have pc : ray x v P = Polynomial.C (eval x P : ℝ) := by
      apply Polynomial.funext
      intro t
      simpa [eval_ray] using invar x t
    have sum := (first_ray x v P).symm
    rw [pc,Polynomial.derivative_C,Polynomial.eval_zero] at sum
    have zero := (Fintype.linearIndependent_iff.mp indep) (fun j => eval x (pderiv j P))
      (by simpa [Rat.smul_def] using sum) i
    simpa using zero
  ext m
  by_cases e : m=0
  · simp [e]
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! no
    exact e (Finsupp.ext (by simpa using no))
  have co := (euler_coeff P m i).symm
  rw [allzero,mul_zero,coeff_zero] at co
  have hm : (m i : ℚ) ≠ 0 := by exact_mod_cast hi
  rw [coeff_C,if_neg (Ne.symm e)]
  exact (mul_eq_zero.mp co).resolve_left hm

/-- The distinguished coordinate is the parameter T; the other coordinates
are the variables X of the exceptional polynomial. -/
def spaceTime (t : ℝ) (x : ι → ℝ) : Option ι → ℝ
  | none => t
  | some i => x i

/-- Full rational rigidity in the form used in the exceptional-subspace
argument: R(X+αT,T)=R(X,0) forces R itself to be a rational constant. -/
theorem constant_of_shear (α : ι → ℝ) (P : MvPolynomial (Option ι) ℚ)
    (indep : LinearIndependent ℚ (spaceTime 1 α))
    (shear : ∀ (x : ι → ℝ) (t : ℝ),
      aeval (spaceTime t (fun i => x i+α i*t)) P = aeval (spaceTime 0 x) P) :
    P = C (coeff 0 P) := by
  apply constant_of_invariant_rational_ray P (spaceTime 1 α) indep
  intro y t
  let z : ι → ℝ := fun i => (y (some i) : ℝ)-α i*(y none : ℝ)
  have new := shear z ((y none : ℝ)+t)
  have old := shear z (y none : ℝ)
  have a : (fun j => (y j : ℝ)+spaceTime 1 α j*t) =
      spaceTime ((y none : ℝ)+t) (fun i => z i+α i*((y none : ℝ)+t)) := by
    funext j
    cases j with
    | none => simp [spaceTime]
    | some i => dsimp [spaceTime,z]; ring
  have b : (fun j => (y j : ℝ)) =
      spaceTime (y none : ℝ) (fun i => z i+α i*(y none : ℝ)) := by
    funext j
    cases j <;> simp [spaceTime,z]
  rw [a,←cast_eval y P,b]
  exact new.trans old.symm

end DecimalBlocks.AlgebraicTailVectors
