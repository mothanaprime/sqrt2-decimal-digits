import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowPowerFactors

open Polynomial

/-- Separated integer arguments force all small values of an integer
polynomial to agree. -/
theorem equal_small_values (F : ℤ[X]) {x y M : ℤ} (gap : 2*M < |x-y|)
    (hx : |F.eval x| ≤ M) (hy : |F.eval y| ≤ M) : F.eval x = F.eval y := by
  by_contra h
  have dvd := (abs_dvd_abs _ _).mpr (sub_dvd_eval_sub x y F)
  have lower := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h)) dvd
  have upper := abs_sub (F.eval x) (F.eval y)
  omega

/-- On a finite separated set a nonconstant integral polynomial takes
values of absolute value at most M at no more than its degree many points. -/
theorem card_small_values (F : ℤ[X]) (s : Finset ℤ) {M : ℤ}
    (nonconst : 0 < F.natDegree)
    (gap : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*M < |x-y|)
    (small : ∀ x ∈ s, |F.eval x| ≤ M) : s.card ≤ F.natDegree := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  have ne : F-C (F.eval y) ≠ 0 := by
    intro h
    have zero := congrArg Polynomial.natDegree h
    rw [natDegree_sub_C, natDegree_zero] at zero
    omega
  rw [← natDegree_sub_C (p:=F) (a:=F.eval y)]
  apply card_le_degree_of_subset_roots
  intro x hx
  apply (mem_roots ne).mpr
  change (F-C (F.eval y)).eval x = 0
  simp only [eval_sub, eval_C, sub_eq_zero]
  rcases eq_or_ne x y with rfl | h
  · rfl
  · exact equal_small_values F (gap x hx y hy h) (small x hx) (small y hy)

/-- If a product is a prime times a multiplier, at least one factor
has size at most that multiplier. Applied to absolute factor values. -/
theorem small_factor {p M a b : ℕ} (hp : p.Prime) (prod : a*b = p*M) :
    a ≤ M ∨ b ≤ M := by
  by_cases z : M = 0
  · subst M
    simp only [Nat.mul_zero, Nat.mul_eq_zero] at prod
    omega
  have dv : p ∣ a*b := ⟨M, prod⟩
  rcases hp.dvd_mul.mp dv with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have eq : k*b = M := by nlinarith only [prod, hp.pos, Nat.mul_assoc p k b]
    exact Or.inr (Nat.le_of_dvd (by omega) ⟨k, by simpa [mul_comm] using eq.symm⟩)
  · have eq : a*k = M := by
      rw [show a*(p*k) = p*(a*k) by ring] at prod
      exact Nat.eq_of_mul_eq_mul_left hp.pos prod
    exact Or.inl (Nat.le_of_dvd (by omega) ⟨k, eq.symm⟩)

/-- For a negative real root the odd geometric quotient, after scaling
the positive argument to one, is uniformly bounded from below. -/
theorem odd_geometric_lower {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    1/2 ≤ (1+r^(k+1))/(1+r) := by
  apply (le_div_iff₀ (by linarith : 0 < 1+r)).mpr
  rcases le_total r 1 with h | h
  · linarith [pow_nonneg hr (k+1)]
  · have hk := one_le_pow₀ (n:=k) h
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hk hr]

end DecimalBlocks.PrimeWindowPowerFactors
