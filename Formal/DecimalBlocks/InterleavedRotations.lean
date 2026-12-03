import Mathlib

namespace DecimalBlocks.InterleavedRotations

/-- Interleaving complete rounds loses no information about the channel words. -/
def interleave {m n : ℕ} (w : Fin m → Fin n → ℕ) (i : Fin (n*m)) : ℕ :=
  by
    have hm : 0 < m := by
      by_contra! h
      have hzero : m = 0 := by omega
      have hi := i.isLt
      simp [hzero] at hi
    exact w ⟨i.val % m, Nat.mod_lt _ hm⟩
      ⟨i.val / m, (Nat.div_lt_iff_lt_mul hm).2 i.isLt⟩

theorem interleave_injective (m n : ℕ) : Function.Injective (@interleave m n) := by
  intro u v huv
  funext a b
  have hm : 0 < m := Nat.zero_lt_of_lt a.isLt
  have bound := Nat.mul_le_mul_right m (show b.val+1 ≤ n from b.isLt)
  rw [Nat.succ_mul] at bound
  let i : Fin (n*m) := ⟨a.val + m*b.val, by
    have := a.isLt
    rw [Nat.mul_comm m b.val]
    omega⟩
  have hi := congrFun huv i
  simpa [interleave, i, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt,
    Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt a.isLt] using hi

/-- The series of differences is a first-order transformation of the series
of floors. This finite identity also retains the last, vanishing boundary term. -/
theorem weighted_differences (F : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    z * (∑ i ∈ Finset.range n, (F (i+1) - F i) * z^i) =
    (1-z) * (∑ i ∈ Finset.range n, F i * z^i) - F 0 + F n * z^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- A finite, nonempty signed decimal coefficient with a nonzero units
digit of absolute value below ten cannot cancel with higher powers. -/
theorem signed_place_ne_zero {a t : ℤ} (hn : a ≠ 0) (lo : -10 < a) (hi : a < 10) :
    a + 10*t ≠ 0 := by omega

/-- A substitution sending the encoding polynomial to X witnesses that it is
nonconstant. Algebraic independence at the evaluation point then gives an
actual transcendental real. -/
theorem transcendental_at_independent {ι : Type*} {v : ι → ℝ}
    (ind : AlgebraicIndependent ℚ v) (p : MvPolynomial ι ℚ)
    (sub : MvPolynomial ι ℚ →ₐ[ℚ] Polynomial ℚ) (hsub : sub p = Polynomial.X) :
    Transcendental ℚ (MvPolynomial.aeval v p) := by
  intro alg
  obtain ⟨q,hq,hzero⟩ := alg
  have heval : MvPolynomial.aeval v (Polynomial.aeval p q) = 0 := by
    simpa only [Polynomial.aeval_algHom_apply] using hzero
  have hp : Polynomial.aeval p q = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp ind) (heval.trans (map_zero _).symm)
  have hz := congrArg sub hp
  simp [← Polynomial.aeval_algHom_apply, hsub, hq] at hz

/-- Masser's independence theorem is the external input. This step certifies
that changing digit weights and summing independent channels preserves transcendence. -/
theorem affine_transcendental {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (ind : AlgebraicIndependent ℚ v) (c : ℚ) (a : ι → ℚ) (i : ι) (hi : a i ≠ 0) :
    Transcendental ℚ ((c : ℝ) + ∑ j, (a j : ℝ) * v j) := by
  classical
  let p : MvPolynomial ι ℚ := MvPolynomial.C c + ∑ j, MvPolynomial.C (a j) * MvPolynomial.X j
  let val : ι → Polynomial ℚ := fun j => if j = i then
    (Polynomial.X - Polynomial.C c) * Polynomial.C ((a i)⁻¹) else 0
  have hs : (MvPolynomial.aeval val) p = Polynomial.X := by
    simp [p, val, mul_ite, Finset.sum_ite_eq', Algebra.algebraMap_eq_smul_one]
    rw [mul_left_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hi, Polynomial.C_1, mul_one]
    ring
  have h := transcendental_at_independent ind p (MvPolynomial.aeval val) hs
  simpa [p] using h

end DecimalBlocks.InterleavedRotations
