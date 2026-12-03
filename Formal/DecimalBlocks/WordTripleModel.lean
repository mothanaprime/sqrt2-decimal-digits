import DecimalBlocks.SparseMarkerDoubling
import Mathlib.NumberTheory.Divisors

namespace DecimalBlocks.WordTripleModel

open Finset

/-- In a cancellative group, a prefix whose visible marker set cannot be
covered by those of two other words forces the two addends up to exchange. -/
theorem only_swap {W ι G : Type*} [DecidableEq ι] [AddCancelCommMonoid G]
    (val : W → G) (hinj : Function.Injective val) (s : W → Finset ι)
    (recover : ∀ x y u v, val x + val y = val u + val v → s x ∪ s y = s u ∪ s v)
    (i v u j : W) (B : ℕ) (rich : 2*B < (s i).card)
    (overlap : ∀ w, w ≠ i → (s i ∩ s w).card ≤ B)
    (eq : val i + val v = val j + val u) :
    (i = j ∧ v = u) ∨ (i = u ∧ v = j) := by
  classical
  by_cases hij : i = j
  · subst j
    exact Or.inl ⟨rfl, hinj (add_left_cancel eq)⟩
  by_cases hiu : i = u
  · subst u
    rw [add_comm (val j) (val i)] at eq
    exact Or.inr ⟨rfl, hinj (add_left_cancel eq)⟩
  have he := recover i v j u eq
  have cover : s i ⊆ (s i ∩ s j) ∪ (s i ∩ s u) := by
    intro k hk
    have hc : k ∈ s j ∪ s u := he ▸ mem_union_left (s v) hk
    rcases mem_union.mp hc with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hk,h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hk,h⟩)
  have h := (card_le_card cover).trans (card_union_le _ _)
  have hj := overlap j (Ne.symm hij)
  have hu := overlap u (Ne.symm hiu)
  omega

/-- On the alphabet 0,1,3,4, a sum digit is at least 3 exactly when at
least one operand carries a marker. Neither overflow nor an ordinary pair
of background digits can create a spurious marker. -/
theorem marked_digit (a b : ℕ) (ha : a ≤ 1 ∨ a=3 ∨ a=4) (hb : b ≤ 1 ∨ b=3 ∨ b=4) :
    a+b<10 ∧ (3≤a+b ↔ 3≤a ∨ 3≤b) := by omega

/-- At any positive displacement h, the number of pairs of square positions
differing by h is at most the number of positive divisors of h. -/
theorem square_gap_count (h : ℕ) (hh : h ≠ 0) (T : Finset (ℕ × ℕ))
    (gap : ∀ z ∈ T, z.1 < z.2 ∧ z.2^2 = z.1^2+h) :
    T.card ≤ h.divisors.card := by
  let d := fun z : ℕ × ℕ => z.2-z.1
  have fac (z) (hz : z ∈ T) : d z * (z.2+z.1) = h := by
    obtain ⟨hlt,he⟩ := gap z hz
    have ha : d z + z.1 = z.2 := Nat.sub_add_cancel hlt.le
    nlinarith [congrArg (fun x : ℕ => x*(z.2+z.1)) ha]
  apply card_le_card_of_injOn d
  · intro z hz
    exact Nat.mem_divisors.mpr ⟨⟨_,(fac z hz).symm⟩,hh⟩
  · intro x hx y hy eq
    have pos : 0 < d x := Nat.sub_pos_of_lt (gap x hx).1
    have hx' := fac x hx
    have hy' := fac y hy
    rw [←eq] at hy'
    have sum := Nat.eq_of_mul_eq_mul_left pos (hx'.trans hy'.symm)
    have xsum : d x + x.1 = x.2 := Nat.sub_add_cancel (gap _ hx).1.le
    have ysum : d y + y.1 = y.2 := Nat.sub_add_cancel (gap _ hy).1.le
    exact Prod.ext (by omega) (by omega)

end DecimalBlocks.WordTripleModel
