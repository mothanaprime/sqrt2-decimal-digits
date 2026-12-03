import DecimalBlocks.MarkerSkipGaps

namespace DecimalBlocks.MarkerSpanMajority

open Finset DecimalBlocks.MarkerSkipGaps

/-- Label multiplicity among the first n entries of a sequence of span lengths. -/
def votes {α : Type*} [DecidableEq α] (f : ℕ → α) (n : ℕ) (a : α) : ℕ :=
  ((range n).filter (fun i => f i = a)).card

/-- Appending one observation cannot replace a strict majority immediately
by a different strict majority. This includes both parities of n. -/
theorem consecutive_majority {α : Type*} [DecidableEq α] (f : ℕ → α) (n : ℕ)
    {a b : α} (ha : n < 2 * votes f n a) (hb : n+1 < 2 * votes f (n+1) b) :
    a = b := by
  by_contra hne
  let A := (range n).filter (fun i => f i = a)
  let B := (range (n+1)).filter (fun i => f i = b)
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro i hi hj
    exact hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have sub : A ∪ B ⊆ range (n+1) := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (mem_filter.mp hi).1))
    · exact (mem_filter.mp hi).1
  have hc := card_le_card sub
  rw [card_union_of_disjoint dis, card_range] at hc
  change n < 2*A.card at ha
  change n+1 < 2*B.card at hb
  omega

/-- When every sufficiently long prefix has a strict majority, its label
is constant from the first prefix in the stipulated range. -/
theorem persistent_majority {α : Type*} [DecidableEq α] (f winner : ℕ → α) (N : ℕ)
    (h : ∀ n ≥ N, n < 2 * votes f n (winner n)) :
    ∀ n ≥ N, winner n = winner N := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    exact (consecutive_majority f n (h n hn) (h (n+1) (by omega))).symm.trans ih

/-- A failed concatenated span contains a failed first or second span.
There is no monotonicity requirement on the underlying positions. -/
theorem concatenated_failures (p : ℕ → ℕ) (m k t a b : ℕ) :
    (failures p m (k+t) (a+b)).card ≤
      (failures p m k a).card + (failures p m t b).card := by
  let tail := (range (m-(k+t))).filter (fun i => p ((i+k)+t) ≠ p (i+k)+b)
  have sub : failures p m (k+t) (a+b) ⊆ failures p m k a ∪ tail := by
    intro i hi
    obtain ⟨hr, he⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hr
    by_cases h₁ : p (i+k) = p i+a
    · apply mem_union_right
      refine mem_filter.mpr ⟨hr, ?_⟩
      intro h₂
      exact he (by rw [← Nat.add_assoc, h₂, h₁, Nat.add_assoc])
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h₁⟩)
  have tail_bound : tail.card ≤ (failures p m t b).card := by
    apply card_le_card_of_injOn (fun i => i+k)
    · intro i hi
      obtain ⟨hr, hc⟩ := mem_filter.mp hi
      have hz := mem_range.mp hr
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hc⟩
    · intro x _ y _ h
      exact Nat.add_right_cancel h
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left tail_bound _))

/-- Every failed r-fold span can be charged to at most r translations
of the original failure set, even at the truncated ends of the prefix. -/
theorem multiples_failures (p : ℕ → ℕ) (m k d r : ℕ) :
    (failures p m (r*k) (r*d)).card ≤ r*(failures p m k d).card := by
  induction r with
  | zero => simp [failures]
  | succ r ih =>
    simp only [Nat.succ_mul]
    exact (concatenated_failures p m (r*k) k (r*d) d).trans
      (Nat.add_le_add_right ih _)

/-- Inserting a marker at index j can create at most k+1 failing spans.
The inherited marker values on both sides of j may be arbitrary. -/
theorem insert_one_failure_bound (old new : ℕ → ℕ) (m j k d : ℕ) (hj : j ≤ m)
    (left : ∀ i < j, new i = old i) (right : ∀ i ≥ j, new (i+1) = old i) :
    (failures new (m+1) k d).card ≤ (failures old m k d).card + (k+1) := by
  let F := failures new (m+1) k d
  let safe := F.filter (fun i => i+k < j ∨ j < i)
  let cut := F.filter (fun i => ¬(i+k < j ∨ j < i))
  let back := fun i : ℕ => if i < j then i else i-1
  have safe_le : safe.card ≤ (failures old m k d).card := by
    apply card_le_card_of_injOn back
    · intro i hi
      obtain ⟨hF, hx⟩ := mem_filter.mp hi
      obtain ⟨hr, hf⟩ := mem_filter.mp hF
      have hm := mem_range.mp hr
      apply mem_filter.mpr
      rcases hx with h | h
      · simp only [back, if_pos (show i < j by omega)]
        exact ⟨mem_range.mpr (by omega), by simpa [left i (by omega), left (i+k) h] using hf⟩
      · simp only [back, if_neg (show ¬i < j by omega)]
        have h₁ := right (i-1) (by omega)
        have h₂ := right ((i-1)+k) (by omega)
        rw [show i-1+1=i by omega] at h₁
        rw [show i-1+k+1=i+k by omega] at h₂
        exact ⟨mem_range.mpr (by omega), by simpa [h₁, h₂] using hf⟩
    · intro x hx y hy hxy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      change (if x < j then x else x-1) = (if y < j then y else y-1) at hxy
      split_ifs at hxy <;> omega
  have sub : cut ⊆ Icc (j-k) j := by
    intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have cut_le := card_le_card sub
  rw [Nat.card_Icc] at cut_le
  have split : safe.card + cut.card = F.card :=
    filter_card_add_filter_neg_card_eq_card _
  change F.card ≤ _
  omega

/-- Deleting the marker at j can create at most k failing spans, since only
pairs starting strictly before the insertion point can be new after deletion. -/
theorem delete_one_failure_bound (old new : ℕ → ℕ) (m j k d : ℕ)
    (left : ∀ i < j, new i = old i) (right : ∀ i ≥ j, new (i+1) = old i) :
    (failures old m k d).card ≤ (failures new (m+1) k d).card + k := by
  let F := failures old m k d
  let safe := F.filter (fun i => i+k < j ∨ j ≤ i)
  let cut := F.filter (fun i => ¬(i+k < j ∨ j ≤ i))
  let forward := fun i : ℕ => if i < j then i else i+1
  have safe_le : safe.card ≤ (failures new (m+1) k d).card := by
    apply card_le_card_of_injOn forward
    · intro i hi
      obtain ⟨hF,hx⟩ := mem_filter.mp hi
      obtain ⟨hr,hf⟩ := mem_filter.mp hF
      have hm := mem_range.mp hr
      apply mem_filter.mpr
      rcases hx with h | h
      · simp only [forward, if_pos (show i < j by omega)]
        exact ⟨mem_range.mpr (by omega),by simpa [left i (by omega),left (i+k) h] using hf⟩
      · simp only [forward, if_neg (show ¬i < j by omega)]
        refine ⟨mem_range.mpr (by omega), ?_⟩
        simpa [show i+1+k=i+k+1 by omega, right i h, right (i+k) (by omega)] using hf
    · intro x _ y _ hxy
      change (if x < j then x else x+1) = (if y < j then y else y+1) at hxy
      split_ifs at hxy <;> omega
  have sub : cut ⊆ Ico (j-k) j := by
    intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have cut_le := card_le_card sub
  rw [Nat.card_Ico] at cut_le
  have split : safe.card + cut.card = F.card :=
    filter_card_add_filter_neg_card_eq_card _
  change F.card ≤ _
  omega

end DecimalBlocks.MarkerSpanMajority
