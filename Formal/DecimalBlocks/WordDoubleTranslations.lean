import DecimalBlocks.WordSumCoreCount
import Mathlib.Algebra.Order.Chebyshev

namespace DecimalBlocks.WordDoubleTranslations

open Finset WordSumCoreCount

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [DecidableEq G] in
/-- For an exact double sum, the two ordered inputs determine a common translate. -/
theorem common_translate {a b s t : G} (h : a + s = b + t) :
    a - t = b - s := by
  apply add_right_cancel (b := t + s)
  convert h using 1 <;> abel

/-- For fixed start and end, disjoint positive and negative colours permit
at most two intermediate vertices. -/
theorem midpoint_bound (S : Finset G) (tag : G → G → G)
    (recover : PositiveRecovery S) (a z : G) (M : Finset G)
    (unique : ∀ u ∈ M, ∀ v ∈ M, tag a u = tag a v → u = v)
    (valid : ∀ v ∈ M, tag a v ∈ S ∧ tag v z ∈ S ∧ tag v a ∈ S ∧ tag z v ∈ S ∧
      (tag a v ≠ tag v a ∧ tag a v ≠ tag z v ∧ tag v z ≠ tag v a ∧ tag v z ≠ tag z v) ∧
      tag a v + tag v z - (tag v a + tag z v) = z-a) :
    M.card ≤ 2 := by
  classical
  by_cases hM : M.Nonempty
  · obtain ⟨v, hv⟩ := hM
    obtain ⟨hp,hq,hr,ht,hdis,heq⟩ := valid v hv
    have cover : M ⊆ (M.filter fun u => tag a u = tag a v) ∪
                       (M.filter fun u => tag a u = tag v z) := by
      intro u hu
      obtain ⟨hP,hQ,hR,hT,hD,hE⟩ := valid u hu
      rcases recover _ hP _ hQ _ hR _ hT _ hp _ hq _ hr _ ht hD hdis (hE.trans heq.symm) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hu,h.1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hu,h.1⟩)
    have one (c : G) : (M.filter (fun u => tag a u = c)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu w hw
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      obtain ⟨hw,hf⟩ := mem_filter.mp hw
      exact unique u hu w hw (he.trans hf.symm)
    exact (card_le_card cover).trans <| (card_union_le _ _).trans <|
      by have h₁ := one (tag a v); have h₂ := one (tag v z); omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hM]

/-- At a middle vertex discard only walks repeating the remote label. -/
theorem local_loss {ι κ : Type*} [DecidableEq κ] (N : Finset ι) (remote : ι → κ) (T : ℕ)
    (cap : ∀ u ∈ N, (N.filter fun w => remote w = remote u).card ≤ T) :
    N.card^2 ≤ (∑ u ∈ N, (N.filter fun w => remote w ≠ remote u).card) + T*N.card := by
  classical
  have each (u : ι) (hu : u ∈ N) :
      N.card ≤ (N.filter fun w => remote w ≠ remote u).card + T := by
    have split := Finset.filter_card_add_filter_neg_card_eq_card (s := N) (fun w => remote w = remote u)
    have equ : (N.filter fun w => ¬remote w = remote u) =
        (N.filter fun w => remote w ≠ remote u) := by ext w; simp
    rw [equ] at split
    have h := cap u hu
    omega
  have total := Finset.sum_le_sum (s := N) (fun u hu => each u hu)
  simpa [Finset.sum_add_distrib, pow_two, Nat.mul_comm] using total

omit [AddCommGroup G] [DecidableEq G] in
/-- Sum the thin two-edge walks. Only the endpoint cap and the per-vertex
loss for repeated incoming colours are required. -/
theorem thin_square_bound (A : Finset G) (degree good : G → ℕ) (T : ℕ)
    (localCount : ∀ v ∈ A, degree v ^ 2 ≤ good v + T * degree v)
    (endpoints : ∑ v ∈ A, good v ≤ 2 * A.card ^ 2) :
    (∑ v ∈ A, degree v) ^ 2 ≤
      A.card * (T * (∑ v ∈ A, degree v) + 2 * A.card ^ 2) := by
  have cs := sq_sum_le_card_mul_sum_sq (s := A) (f := degree)
  apply cs.trans
  apply Nat.mul_le_mul_left
  calc
    ∑ v ∈ A, degree v ^ 2 ≤ ∑ v ∈ A, (good v + T * degree v) :=
      sum_le_sum (fun v hv => localCount v hv)
    _ = (∑ v ∈ A, good v) + T * (∑ v ∈ A, degree v) := by rw [sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by omega

/-- The numerical consequence with a square root rounded up. -/
theorem thin_count {B P T L : ℕ} (hsq : B^2 ≤ P*(T*B + 2*P^2))
    (large : 2*P ≤ L^2) : B ≤ P*(T+L) := by
  by_contra! h
  have q : P*L < B := by nlinarith
  have hp : P*(2*P^2) ≤ (P*L)^2 := by
    calc P*(2*P^2) = P^2*(2*P) := by ring
         _ ≤ P^2*L^2 := Nat.mul_le_mul_left _ large
         _ = (P*L)^2 := by ring
  have neg : P*(T+L)*B < B*B := Nat.mul_lt_mul_of_pos_right h (by omega)
  nlinarith [Nat.mul_le_mul_left (P*L) q.le]

/-- Projecting a sublibrary spends at most the projection losses of the full library. -/
theorem projection_budget {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (A U : Finset ι) (f : ι → κ) (inside : U ⊆ A) :
    U.card + (A.image f).card ≤ (U.image f).card + A.card := by
  classical
  have cover : A.image f ⊆ U.image f ∪ (A \ U).image f := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    by_cases hu : a ∈ U
    · exact mem_union_left _ (mem_image_of_mem _ hu)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨ha,hu⟩))
  have cap := (card_le_card cover).trans (card_union_le _ _)
  have small : ((A \ U).image f).card ≤ (A \ U).card := card_image_le
  have part := Finset.card_sdiff_add_card_eq_card inside
  omega

end DecimalBlocks.WordDoubleTranslations
