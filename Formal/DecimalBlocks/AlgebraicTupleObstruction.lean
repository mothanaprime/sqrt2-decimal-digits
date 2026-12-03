import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

namespace DecimalBlocks.AlgebraicTupleObstruction

open Finset

/-- A centered list of shifts admits a finite Fourier expansion whose
constant coefficient vanishes. The character sign is the one in mathlib's DFT. -/
theorem centered_expansion {n : ℕ} [NeZero n] (t : ZMod n → ℂ)
    (h : ∑ i, t i = 0) :
    ∃ w : ZMod n → ℂ, w 0 = 0 ∧
      ∀ i, t i = ∑ k, ZMod.stdAddChar (-(k * i)) * w k := by
  let w := (ZMod.dft.symm t)
  refine ⟨w, ?_, ?_⟩
  · simp [w, ZMod.invDFT_apply', ZMod.dft_apply_zero, h]
  · intro i
    have hinv : ZMod.dft w = t := ZMod.dft.apply_symm_apply t
    rw [← hinv]
    exact ZMod.dft_apply w i

/-- The division by each conjugate of the small algebraic integer
cancels it in the corresponding interpolation sum. -/
theorem conjugate_cancellation {ι : Type*} [Fintype ι]
    (t z c b₀ : ℂ) (w cz ez : ι → ℂ) (hne : ∀ k, ez k ≠ 0)
    (mix : t*c = ∑ k, w k*cz k) :
    t*(z*c) - (b₀*(z*c) + ∑ k, (w k*z/ez k)*(ez k*cz k)) = -b₀*(z*c) := by
  have term (k : ι) : (w k*z/ez k)*(ez k*cz k) = z*(w k*cz k) := by
    field_simp [hne k]
    ring
  simp_rw [term]
  rw [← Finset.mul_sum, ← mix]
  ring

/-- Even when the functional has values in a larger rational vector space,
it cannot prescribe more distinct rational eigenvalues than the dimension of
its domain. This gives the limit on the number of fixed embedding relations. -/
theorem bound_fixed_embedding_relations {K W ι : Type*}
    [AddCommGroup K] [Module ℚ K] [Module.Finite ℚ K]
    [AddCommGroup W] [Module ℚ W] [Fintype ι]
    (emb L : K →ₗ[ℚ] W) (hi : Function.Injective emb)
    (t : ι → ℚ) (ht : Function.Injective t) (c : ι → K) (hc : ∀ i, c i ≠ 0)
    (hL : ∀ i, L (c i) = t i • emb (c i)) :
    Fintype.card ι ≤ Module.finrank ℚ K := by
  obtain ⟨g,hg⟩ := emb.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have retract (x : K) : g (emb x) = x := DFunLike.congr_fun hg x
  apply (Module.End.eigenvectors_linearIndependent' (g.comp L) t ht c ?_).fintype_card_le_finrank
  intro i
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hc i⟩
  simp only [LinearMap.comp_apply, hL, map_smul, retract]

end DecimalBlocks.AlgebraicTupleObstruction
