import DecimalBlocks.ThirtyFour

namespace DecimalBlocks.ThirtyFour
open Finset

/-- The three overlapping pairs permitted by the isolated-two tail. -/
def allowedPair (u v : ℕ) : Prop :=
  (u=0 ∧ v=0) ∨ (u=0 ∧ v=2) ∨ (u=2 ∧ v=0)

noncomputable def escapeCount (x : ℝ) (N : ℕ) : ℕ := by
  classical
  exact ((range N).filter (fun i => ¬allowedPair (decimalDigit x i) (decimalDigit x (i+1)))).card

private theorem unbounded_count_iff (P : ℕ → Prop) [DecidablePred P] :
    (∀ K, ∃ N, K ≤ ((range N).filter P).card) ↔ (∀ N, ∃ n ≥ N, P n) := by
  constructor
  · intro unbounded
    by_contra! stops
    obtain ⟨cut,after⟩ := stops
    obtain ⟨N,h⟩ := unbounded (cut+1)
    have incl : (range N).filter P ⊆ range cut := by
      intro i hi
      apply mem_range.mpr
      have prop := (mem_filter.mp hi).2
      by_contra! late
      exact after i late prop
    have bound := card_le_card incl
    simp only [card_range] at bound
    omega
  · intro often K
    induction K with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ K ih =>
      obtain ⟨N,large⟩ := ih
      obtain ⟨n,hn,pn⟩ := often N
      let S := (range N).filter P
      have fresh : n ∉ S := fun h => (not_lt_of_ge hn) (mem_range.mp (mem_filter.mp h).1)
      have incl : insert n S ⊆ (range (n+1)).filter P := by
        intro i hi
        rcases mem_insert.mp hi with rfl | h
        · exact mem_filter.mpr ⟨mem_range.mpr (by omega),pn⟩
        · obtain ⟨lt,prop⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp lt; omega),prop⟩
      have bound := card_le_card incl
      rw [card_insert_of_not_mem fresh] at bound
      exact ⟨n+1,(Nat.succ_le_succ large).trans bound⟩

/-- For sqrt(2) the unresolved improvement to 34 is equivalent to unbounded
counts outside 00, 02 and 20. No rate of divergence is required. -/
theorem sqrt_two_34_iff_unbounded_escape :
    HasBlockMultiplier 10 1 34 7 (Real.sqrt 2) ↔ ∀ K, ∃ N, K ≤ escapeCount (Real.sqrt 2) N := by
  classical
  let x := Real.sqrt 2
  let legal := fun n => allowedPair (decimalDigit x n) (decimalDigit x (n+1))
  have tails : IsolatedTwoTail x ↔ ∃ N, ∀ n ≥ N, legal n := by
    constructor
    · rintro ⟨N,h⟩
      refine ⟨N,fun n hn => ?_⟩
      have here := h n hn
      have next := (h (n+1) (by omega)).1
      dsimp [legal,allowedPair]
      omega
    · rintro ⟨N,h⟩
      refine ⟨N,fun n hn => ?_⟩
      have here := h n hn
      dsimp [legal,allowedPair] at here
      omega
  change HasBlockMultiplier 10 1 34 7 x ↔ ∀ K, ∃ N, K ≤ ((range N).filter (fun n => ¬legal n)).card
  rw [unbounded_count_iff]
  have equivalence : ¬HasBlockMultiplier 10 1 34 7 x ↔ ∃ N, ∀ n ≥ N, legal n :=
    sqrt_two_no_multiplier_seven_iff.trans tails
  simpa using equivalence.not

end DecimalBlocks.ThirtyFour
