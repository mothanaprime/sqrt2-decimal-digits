import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic

namespace DecimalBlocks.Rotations

abbrev Word (L : ℕ) := Fin L → Fin 10

def rotate {L : ℕ} [NeZero L] (p : Fin L) : Equiv.Perm (Word L) :=
  (Equiv.addLeft p).symm.arrowCongr (Equiv.refl _)

/-- Change only position zero by adding one modulo ten. -/
def alter {L : ℕ} [NeZero L] : Equiv.Perm (Word L) where
  toFun w i := if i=0 then w i+1 else w i
  invFun w i := if i=0 then w i-1 else w i
  left_inv w := by funext i; by_cases h : i=0 <;> simp [h]
  right_inv w := by funext i; by_cases h : i=0 <;> simp [h]

theorem alter_ne {L : ℕ} [NeZero L] (w : Word L) : alter w ≠ w := by
  intro eq
  have hi := congrFun eq 0
  change w 0+1 = w 0 at hi
  have h : w 0 + 1 = w 0 + 0 := hi.trans (add_zero _).symm
  have impossible := add_left_cancel h
  exact (by decide : (1 : Fin 10) ≠ 0) impossible

/-- A finite union bound finds a word and its one-position variant whose
cyclic rotations avoid every forbidden word. -/
theorem exists_good_pair {L : ℕ} [NeZero L] (forbidden : Finset (Word L))
    (small : 2 * L * forbidden.card < 10^L) :
    ∃ w : Word L, alter w ≠ w ∧ ∀ p : Fin L,
      rotate p w ∉ forbidden ∧ rotate p (alter w) ∉ forbidden := by
  classical
  let A (p : Fin L) := forbidden.image (rotate p).symm
  let D (p : Fin L) := forbidden.image ((alter.trans (rotate p)).symm)
  let bad := Finset.univ.biUnion fun p : Fin L => A p ∪ D p
  have card : bad.card ≤ 2*L*forbidden.card := by
    calc
      bad.card ≤ ∑ p : Fin L, ((A p) ∪ (D p)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin L, (forbidden.card+forbidden.card) := by
        apply Finset.sum_le_sum
        intro p _
        exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      _ = 2*L*forbidden.card := by simp; ring
  have proper : bad ≠ Finset.univ := (Finset.card_lt_iff_ne_univ bad).mp (by
    simpa [Fintype.card_fun] using lt_of_le_of_lt card small)
  obtain ⟨w,_,hw⟩ := Finset.not_subset.mp (show ¬Finset.univ ⊆ bad from
    fun h => proper (Finset.Subset.antisymm (Finset.subset_univ _) h))
  refine ⟨w,alter_ne w,fun p => ⟨?_,?_⟩⟩
  · intro hit
    apply hw
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_,hit,(rotate p).symm_apply_apply w⟩)⟩
  · intro hit
    apply hw
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨_,hit,(alter.trans (rotate p)).symm_apply_apply w⟩)⟩

/-- Choose either version independently in each length-L block. Each sliding
window of length L touches exactly one copy of the distinguished position. -/
def stream {L : ℕ} [NeZero L] (w : Word L) (choice : ℕ → Bool) (n : ℕ) : Fin 10 :=
  let i := Fin.ofNat' L n
  if choice (n/L) then alter w i else w i

theorem window_is_rotation {L : ℕ} [NeZero L] (w : Word L) (choice : ℕ → Bool) (n : ℕ) :
    (fun j : Fin L => stream w choice (n+j.val)) = rotate (Fin.ofNat' L n) w ∨
    (fun j : Fin L => stream w choice (n+j.val)) = rotate (Fin.ofNat' L n) (alter w) := by
  let p := Fin.ofNat' L n
  let t := -p
  have loc (j : Fin L) : Fin.ofNat' L (n+j.val) = p+j := by
    apply Fin.ext
    simp [p, Fin.ofNat', Fin.val_add, Nat.add_mod]
  have split (j : Fin L) (hj : j ≠ t) : p+j ≠ 0 := by
    intro he
    apply hj
    dsimp [t]; exact eq_neg_of_add_eq_zero_right he
  have rot (u : Word L) (j : Fin L) : rotate p u j = u (p+j) := rfl
  cases h : choice ((n+t.val)/L) with
  | false =>
    left
    funext j
    change stream w choice (n+j.val) = rotate p w j
    rw [rot]
    by_cases hj : j=t
    · subst j; simp only [stream,h,loc, Bool.false_eq_true, if_false, if_true]
    · simp only [stream,loc,alter,Equiv.coe_fn_mk,split j hj,if_false,ite_self]
  | true =>
    right
    funext j
    change stream w choice (n+j.val) = rotate p (alter w) j
    rw [rot]
    by_cases hj : j=t
    · subst j; simp only [stream,h,loc, Bool.false_eq_true, if_false, if_true]
    · simp only [stream,loc,alter,Equiv.coe_fn_mk,split j hj,if_false,ite_self]

theorem exists_all_choices_safe {L : ℕ} [NeZero L] (forbidden : Finset (Word L))
    (small : 2 * L * forbidden.card < 10^L) :
    ∃ w : Word L, alter w ≠ w ∧ ∀ (choice : ℕ → Bool) (n : ℕ),
      (fun j : Fin L => stream w choice (n+j.val)) ∉ forbidden := by
  obtain ⟨w,hne,h⟩ := exists_good_pair forbidden small
  refine ⟨w,hne,fun choice n => ?_⟩
  rcases window_is_rotation w choice n with eq | eq
  · rw [eq]; exact (h _).1
  · rw [eq]; exact (h _).2

end DecimalBlocks.Rotations
