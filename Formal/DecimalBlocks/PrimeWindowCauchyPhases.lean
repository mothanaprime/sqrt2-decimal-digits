import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowCauchyPhases

open scoped BigOperators
open Finset Polynomial

/-- Recover the signed reciprocal error from the edge's own unit ratio. -/
theorem signed_observable {z e Q α N : ℝ}
    (ze : z - e = 2*α*Q) (he : e ≠ 0) (hQ : Q ≠ 0) (hα : α ≠ 0) (hN : N ≠ 0) :
    (z/e - 1)/(2*α*N*Q) = 1/(N*e) := by
  field_simp
  rw [ze]
  ring

/-- Integer labels with vanishing rectangle sums have two vertex potentials. -/
theorem rectangle_potentials {ι κ : Type*} (p : ι → κ → ℤ) (i₀ : ι) (j₀ : κ)
    (cycles : ∀ i j, p i j + p i₀ j₀ = p i j₀ + p i₀ j) :
    ∃ a : ι → ℤ, ∃ b : κ → ℤ, ∀ i j, p i j = b j - a i := by
  refine ⟨fun i => p i₀ j₀ - p i j₀, p i₀, ?_⟩
  intro i j
  change p i j = p i₀ j - (p i₀ j₀ - p i j₀)
  have := cycles i j
  omega

/-- Cauchy's two-by-two identity, for signed distances on either side of zero. -/
theorem cauchy_two {a b c d : ℝ}
    (ac : c-a ≠ 0) (ad : d-a ≠ 0) (bc : c-b ≠ 0) (bd : d-b ≠ 0) :
    (1/(c-a) * (1/(d-b)) - 1/(d-a) * (1/(c-b))) *
      ((c-a)*(c-b)*(d-a)*(d-b)) = (a-b)*(d-c) := by
  field_simp
  ring

/-- Every square Cauchy matrix with distinct nodes on each side and away from the
poles has linearly independent columns, in every finite dimension. -/
theorem cauchy_kernel_trivial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l r u : ι → ℝ) (hl : Function.Injective l) (hr : Function.Injective r)
    (disjoint : ∀ i j, r j ≠ l i)
    (ker : ∀ j, ∑ i, u i / (r j - l i) = 0) (j : ι) : u j = 0 := by
  classical
  let T (i : ι) : ℝ[X] := ∏ k ∈ (univ.erase i), (X - C (l k))
  let P : ℝ[X] := ∑ i, C (u i) * T i
  have evalT (x : ℝ) (i : ι) : (T i).eval x = ∏ k ∈ univ.erase i, (x - l k) := by
    simp [T, eval_prod]
  have degT (i : ι) : (T i).natDegree ≤ Fintype.card ι - 1 := by
    calc
      _ ≤ ∑ k ∈ univ.erase i, (X - C (l k)).natDegree := natDegree_prod_le _ _
      _ = _ := by simp
  have degP : P.natDegree ≤ Fintype.card ι - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (degT i)
  have evP (x : ℝ) : P.eval x = ∑ i, u i * (T i).eval x := by
    simp [P, eval_finset_sum]
  have evzero (k : ι) : P.eval (r k) = 0 := by
    rw [evP]
    calc
      _ = ∑ i, (u i/(r k-l i)) * (∏ v, (r k - l v)) := by
        apply sum_congr rfl
        intro i _
        rw [evalT, ← prod_erase_mul _ _ (mem_univ i)]
        field_simp [sub_ne_zero.mpr (disjoint i k)]
        ring
      _ = _ := by rw [← sum_mul, ker, zero_mul]
  have cardpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  have pzero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hr evzero
    (show P.natDegree < Fintype.card ι by omega)
  have diag : (T j).eval (l j) ≠ 0 := by
    rw [evalT]
    apply prod_ne_zero_iff.mpr
    intro k hk
    exact sub_ne_zero.mpr (fun eq => (mem_erase.mp hk).1 (hl eq).symm)
  have off (i : ι) (ne : i ≠ j) : (T i).eval (l j) = 0 := by
    rw [evalT]
    apply prod_eq_zero (mem_erase.mpr ⟨ne.symm, mem_univ j⟩)
    exact sub_self _
  have hz : u j * (T j).eval (l j) = 0 := by
    have val := evP (l j)
    rw [pzero, eval_zero, sum_eq_single j] at val
    · exact val.symm
    · intro i _ ne
      rw [off i ne, mul_zero]
    · simp
  exact (mul_eq_zero.mp hz).resolve_right diag

end DecimalBlocks.PrimeWindowCauchyPhases
