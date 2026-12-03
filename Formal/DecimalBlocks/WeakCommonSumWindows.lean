import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic

namespace DecimalBlocks.WeakCommonSumWindows

open Finset

/-- A deficient colour persists across a gap between successive nonjoint sums. -/
theorem deficiency_step (a b a' b' g : ℕ)
    (crossA : 2*g ≤ a+b'+1) (crossB : 2*g ≤ b+a'+1)
    (sparse : a' < g ∨ b' < g) :
    (a < g → a' < g) ∧ (b < g → b' < g) := by omega

/-- The list is the ordered list of nonjoint sums in the shell.
Cross-colour inequalities pin down one deficient colour throughout it. -/
theorem common_deficiency (A B : ℕ → ℕ) (g : ℕ) (centres : List ℕ)
    (sparse : ∀ s ∈ centres, A s < g ∨ B s < g)
    (cross : List.Chain' (fun i j => 2*g ≤ A i+B j+1 ∧ 2*g ≤ B i+A j+1) centres) :
    (∀ s ∈ centres, A s < g) ∨ (∀ s ∈ centres, B s < g) := by
  have propagate (P Q : ℕ → ℕ) (s : ℕ) (tail : List ℕ) (first : P s < g)
      (h : ∀ t ∈ tail, P t < g ∨ Q t < g)
      (chain : List.Chain' (fun i j => 2*g ≤ P i+Q j+1) (s :: tail)) :
      ∀ t ∈ s :: tail, P t < g := by
    induction tail generalizing s with
    | nil => simpa using first
    | cons t ts ih =>
      rw [List.chain'_cons] at chain
      have hnext := h t (by simp)
      have nextLow : P t < g := by have := chain.1; omega
      have rest := ih t nextLow (fun i hi => h i (by simp [hi])) chain.2
      simpa [first] using rest
  cases centres with
  | nil => simp
  | cons s tail =>
    rcases sparse s (by simp) with first | first
    · exact Or.inl (propagate A B s tail first (fun t ht => sparse t (by simp [ht]))
        (cross.imp (fun _ _ h => h.1)))
    · exact Or.inr (propagate B A s tail first (fun t ht => (sparse t (by simp [ht])).symm)
        (cross.imp (fun _ _ h => h.2)))

/-- A lower bound for the deficient colour's rich sums transfers to
joint sums in the shell with only the early interval discarded. -/
theorem late_count (rich joint : Finset ℕ) (L : ℕ)
    (propagation : ∀ s ∈ rich, L < s → s ∈ joint) :
    rich.card ≤ L+1+joint.card := by
  have hsub : rich ⊆ range (L+1) ∪ joint := by
    intro x hx
    by_cases h : L < x
    · exact mem_union_right _ (propagation x hx h)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  calc
    rich.card ≤ (range (L+1) ∪ joint).card := card_le_card hsub
    _ ≤ (range (L+1)).card + joint.card := card_union_le _ _
    _ = _ := by simp

/-- If two block truncations give the same rational direction, the earlier
denominator cancels and the later numerator is a multiple of the base. -/
theorem distinct_block_directions (B X Y : ℕ) (i j : ℕ) (hB : 0 < B)
    (hij : i < j) (unit : ¬ B ∣ Y) :
    X * B^j ≠ Y * B^i := by
  intro eq
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij
  subst j
  have eq' : (X * (B^k * B)) * B^i = Y * B^i := by
    simpa [Nat.pow_succ, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using eq
  have num := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hB) eq'
  exact unit ⟨X * B^k, by rw [← num]; ac_rfl⟩

/-- A supply of unequal lagged edges forces enough edges in both
directions, after accounting for chain ends and outside digits. -/
theorem many_both_directions (h p q d u g : ℕ)
    (total : h ≤ p + q + 2*u) (left : p ≤ q+d+2*u) (right : q ≤ p+d+2*u)
    (supply : 4*g + 6*u + d ≤ h + 2) :
    2*g + u ≤ p+1 ∧ 2*g + u ≤ q+1 := by omega

end DecimalBlocks.WeakCommonSumWindows
