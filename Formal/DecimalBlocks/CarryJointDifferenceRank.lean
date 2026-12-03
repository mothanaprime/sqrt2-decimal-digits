import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace DecimalBlocks.CarryJointDifferenceRank

open Module Polynomial

variable {F : Type*} [Field F]

/-- The family of columns may have any number of groups. Only the size of
the common generating family enters the rank bound. -/
theorem common_span_rank {V : Type*} [AddCommGroup V] [Module F V]
    {ι : Type*} {k : ℕ} (col : ι → V) (gen : Fin k → V)
    (h : ∀ i, col i ∈ Submodule.span F (Set.range gen)) :
    finrank F (Submodule.span F (Set.range col)) ≤ k := by
  classical
  have hs : Submodule.span F (Set.range col) ≤
      Submodule.span F (Set.range gen) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  haveI := Module.Finite.span_of_finite F (Set.finite_range gen)
  exact (Submodule.finrank_mono hs).trans (by
    simpa [Set.finrank] using (finrank_range_le_card (R := F) gen))

/-- Above twice the shift polynomial degree, its square no longer contributes. -/
theorem high_coeff (G J : F[X]) {d j : ℕ} (hd : J.natDegree ≤ d)
    (hj : 2*d < j) :
    ((G+J)^2-G^2).coeff j =
      2 * ∑ i ∈ Finset.range (d+1), J.coeff i * G.coeff (j-i) := by
  have hj2 : (J^2).natDegree < j := by
    rw [natDegree_pow]
    omega
  rw [show (G+J)^2-G^2 = 2*(J*G)+J^2 by ring, coeff_add,
    coeff_eq_zero_of_natDegree_lt hj2, add_zero, coeff_ofNat_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : d+1 ≤ j+1))
  intro i _ hi
  have hdi : d < i := by simp at hi; omega
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hdi), zero_mul]

/-- Each group uses a different shift polynomial but the same generator G.
For nine groups take ι = Fin 9. Finite truncations suffice because each
column uses only the coefficients up to its last row. -/
theorem joint_hankel_rank {ι : Type*} (G : F[X]) (J : ι → F[X])
    (d r L s : ℕ) (hd : ∀ i, (J i).natDegree ≤ d) (hs : 2*d < s) :
    finrank F (Submodule.span F (Set.range
      (fun z : ι × Fin r => fun t : Fin L =>
        ((G + J z.1)^2-G^2).coeff (s + z.2.val + t.val)))) ≤ r+d := by
  let gen : Fin (r+d) → Fin L → F :=
    fun k t => G.coeff (s-d+k.val+t.val)
  apply common_span_rank _ gen
  rintro ⟨i,h⟩
  let idx : ℕ → Fin (r+d) := fun a => ⟨h.val+d-a, by omega⟩
  have hv :
      (fun t : Fin L => ((G + J i)^2-G^2).coeff (s+h.val+t.val)) =
        ∑ a ∈ Finset.range (d+1), (2 * (J i).coeff a) • gen (idx a) := by
    funext t
    rw [high_coeff G (J i) (hd i) (by omega), Finset.mul_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_range.mp ha
    simp only [Pi.smul_apply, smul_eq_mul, gen, idx, mul_assoc]
    rw [show s-d+(h.val+d-a)+t.val = s+h.val+t.val-a by omega]
  change (fun t : Fin L => ((G + J i)^2-G^2).coeff (s+h.val+t.val)) ∈ _
  rw [hv]
  apply Submodule.sum_mem
  intro a _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (idx a)))

end DecimalBlocks.CarryJointDifferenceRank
