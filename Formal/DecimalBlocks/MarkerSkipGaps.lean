import Mathlib

namespace DecimalBlocks.MarkerSkipGaps

open Finset
open scoped symmDiff

/-- Markers in the first m slots whose partner k slots later is at the wrong distance.
Only pairs with both endpoints in the prefix are counted. -/
def failures (p : ℕ → ℕ) (m k d : ℕ) : Finset ℕ :=
  (range (m-k)).filter (fun i => p (i+k) ≠ p i+d)

/-- Each successful slot gives a different point in the intersection of the
marker set with its translate. The k unmatched slots at the boundary are allowed. -/
theorem translate_boundary (p : ℕ → ℕ) (hp : Function.Injective p) (m k d : ℕ) :
    let S := (range m).image p
    let T := S.image (fun x => x+d)
    (S ∆ T).card ≤ 2*(k+(failures p m k d).card) := by
  dsimp only
  let S := (range m).image p
  let T := S.image (fun x => x+d)
  let G := (range (m-k)).filter (fun i => p (i+k) = p i+d)
  have hS : S.card = m := by simp [S, card_image_of_injective _ hp]
  have hadd : Function.Injective (fun x : ℕ => x+d) := fun _ _ h => Nat.add_right_cancel h
  have hT : T.card = S.card := card_image_of_injective _ hadd
  have hI : G.card ≤ (S ∩ T).card := by
    apply card_le_card_of_injOn (fun i => p i+d)
    · intro i hi
      obtain ⟨hr,he⟩ := mem_filter.mp hi
      have hi' : i < m-k := mem_range.mp hr
      apply mem_inter.mpr
      exact ⟨mem_image.mpr ⟨i+k,mem_range.mpr (by omega),he⟩,
        mem_image.mpr ⟨p i,mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩,rfl⟩⟩
    · exact (hadd.comp hp).injOn
  have split : G.card + (failures p m k d).card = m-k := by
    simpa only [G, failures, card_range] using
      (filter_card_add_filter_neg_card_eq_card (s := range (m-k)) (fun i => p (i+k) = p i+d))
  change (S ∆ T).card ≤ _
  change ((S \ T) ∪ (T \ S)).card ≤ _
  have hpart := card_sdiff_add_card_inter S T
  have hequal := card_sdiff_comm hT.symm
  have hsum := card_union_le (S \ T) (T \ S)
  omega

/-- If two consecutive k-step pairs have distance d, every intervening
window (a,a+d] contains exactly the k intervening markers. -/
theorem between_successes (p : ℕ → ℕ) (hp : StrictMono p) (m i k d a : ℕ)
    (hm : i+k < m) (hleft : p (i+k) = p i+d)
    (hright : p ((i+1)+k) = p (i+1)+d) (ha : p i ≤ a) (ha' : a < p (i+1)) :
    ((range m).filter (fun j => a < p j ∧ p j ≤ a+d)).card = k := by
  have hset : (range m).filter (fun j => a < p j ∧ p j ≤ a+d) =
      Ico (i+1) (i+k+1) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · intro h
      have hj : p i < p j := by omega
      have hj' : p j < p ((i+1)+k) := by omega
      have h₁ := hp.lt_iff_lt.mp hj
      have h₂ := hp.lt_iff_lt.mp hj'
      omega
    · intro h
      have h₁ := hp.monotone (show i+1 ≤ j by omega)
      have h₂ := hp.monotone (show j ≤ i+k by omega)
      omega
  rw [hset, Nat.card_Ico]
  omega

/-- At most k successful rows can cover the same time a. The least
covering index bounds all the others by the next k marker slots. -/
theorem cover_multiplicity (p : ℕ → ℕ) (hp : StrictMono p) (k d a : ℕ)
    (rows : Finset ℕ) (hit : ∀ i ∈ rows, p (i+k) = p i+d) :
    (rows.filter (fun i => p i ≤ a ∧ a < p i+d)).card ≤ k := by
  let covered := rows.filter (fun i => p i ≤ a ∧ a < p i+d)
  change covered.card ≤ k
  by_cases h : covered.Nonempty
  · let j := covered.min' h
    have hj : j ∈ covered := covered.min'_mem h
    have hfirst := mem_filter.mp hj
    have right := hit j hfirst.1
    have inside : covered ⊆ Ico j (j+k) := by
      intro i hi
      have hi' := mem_filter.mp hi
      exact mem_Ico.mpr ⟨covered.min'_le i hi,
        hp.lt_iff_lt.mp (by rw [right]; exact hi'.2.1.trans_lt hfirst.2.2)⟩
    simpa [Nat.card_Ico] using card_le_card inside
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- The union of d-long spans from successful rows occupies at least
(d times the number of rows)/k integer time positions. -/
theorem span_coverage (p : ℕ → ℕ) (hp : StrictMono p) (k d : ℕ)
    (rows times : Finset ℕ) (hit : ∀ i ∈ rows, p (i+k) = p i+d)
    (inside : ∀ i ∈ rows, Ico (p i) (p i+d) ⊆ times) :
    rows.card * d ≤ times.card * k := by
  have row_sum (i : ℕ) (hi : i ∈ rows) :
      (∑ a ∈ times, if p i ≤ a ∧ a < p i+d then 1 else 0) = d := by
    rw [sum_boole]
    have eq : times.filter (fun a => p i ≤ a ∧ a < p i+d) = Ico (p i) (p i+d) := by
      ext a
      simp only [mem_filter, mem_Ico]
      exact ⟨And.right,fun h => ⟨inside i hi (mem_Ico.mpr h),h⟩⟩
    simp [eq, Nat.card_Ico]
  calc
    rows.card * d = ∑ i ∈ rows, d := by simp
    _ = ∑ i ∈ rows, ∑ a ∈ times, if p i ≤ a ∧ a < p i+d then 1 else 0 :=
      sum_congr rfl fun i hi => (row_sum i hi).symm
    _ = ∑ a ∈ times, ∑ i ∈ rows, if p i ≤ a ∧ a < p i+d then 1 else 0 := sum_comm
    _ ≤ ∑ a ∈ times, k := by
      apply sum_le_sum
      intro a _
      rw [sum_boole]
      exact cover_multiplicity p hp k d a rows hit
    _ = times.card * k := by simp

end DecimalBlocks.MarkerSkipGaps
