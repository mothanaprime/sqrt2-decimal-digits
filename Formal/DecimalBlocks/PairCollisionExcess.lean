import Mathlib.Tactic

namespace DecimalBlocks.PairCollisionExcess

open Finset

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- In a finite indexed family, count a point once for the union and charge
the possible overcounts to pairs of distinct members. -/
theorem sum_card_le_biUnion_add_choose (I : Finset ι) (F : ι → Finset α) (K : ℕ)
    (overlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (F i ∩ F j).card ≤ K) :
    (∑ i ∈ I, (F i).card) ≤ (I.biUnion F).card + I.card.choose 2 * K := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hiI (j : ι) (hj : j ∈ I) : i ≠ j := fun hij => hi (hij ▸ hj)
    have hold := ih (fun j hj k hk hjk =>
      overlap j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hjk)
    have hinter : (F i ∩ I.biUnion F).card ≤ I.card*K := by
      rw [inter_biUnion]
      exact card_biUnion_le_card_mul I _ K (fun j hj =>
        overlap i (mem_insert_self i I) j (mem_insert_of_mem hj) (hiI j hj))
    have hunion := card_union_add_card_inter (F i) (I.biUnion F)
    rw [sum_insert hi, biUnion_insert, card_insert_of_not_mem hi, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.add_mul]
    simp only [show Nat.succ 1 = 2 by decide]
    omega

/-- Each member of 'shortPairs' is one candidate pair of positions. The two
positions of a pair counted in both rows must lie in the intersection of the
two corresponding cores. This gives exactly the heavy-row term in (2). -/
theorem heavy_core_short_pairs (I : Finset ι) (cores : ι → Finset α)
    (shortPairs : Finset (Finset α)) (M : ℕ)
    (overlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (cores i ∩ cores j).card ≤ M) :
    (∑ i ∈ I, (shortPairs ∩ (cores i).powersetCard 2).card) ≤
      shortPairs.card + I.card.choose 2 * M.choose 2 := by
  let rows := fun i => shortPairs ∩ (cores i).powersetCard 2
  have hrows (i j : ι) :
      rows i ∩ rows j ⊆ (cores i ∩ cores j).powersetCard 2 := by
    intro e he
    obtain ⟨hi, hj⟩ := mem_inter.mp he
    obtain ⟨hci, hcard⟩ := mem_powersetCard.mp (mem_inter.mp hi).2
    obtain ⟨hcj, _⟩ := mem_powersetCard.mp (mem_inter.mp hj).2
    exact mem_powersetCard.mpr ⟨fun x hx => mem_inter.mpr ⟨hci hx, hcj hx⟩, hcard⟩
  have hfamily := sum_card_le_biUnion_add_choose I rows (M.choose 2) (by
    intro i hi j hj hij
    refine (card_le_card (hrows i j)).trans ?_
    rw [card_powersetCard]
    exact Nat.choose_le_choose 2 (overlap i hi j hj hij))
  have hglobal : I.biUnion rows ⊆ shortPairs := by
    intro e he
    obtain ⟨i, _, hei⟩ := mem_biUnion.mp he
    exact (mem_inter.mp hei).1
  exact hfamily.trans (Nat.add_le_add_right (card_le_card hglobal) _)

/-- Positions that admit a partner in B with sum s. -/
def reflectionCore (B : Finset ℤ) (s : ℤ) : Finset ℤ := B.filter fun x => s-x ∈ B

/-- Left endpoints of progressions of length two and step d in B. -/
def differenceStarts (B : Finset ℤ) (d : ℤ) : Finset ℤ := B.filter fun x => x+d ∈ B

theorem reflection_intersection_le (B : Finset ℤ) (s t : ℤ) :
    (reflectionCore B s ∩ reflectionCore B t).card ≤ (differenceStarts B (t-s)).card := by
  apply card_le_card_of_injOn (fun x => s-x)
  · intro x hx
    obtain ⟨hs, ht⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hs).2, by
      simpa only [show s-x+(t-s) = t-x by ring] using (mem_filter.mp ht).2⟩
  · intro x _ y _ h
    change s-x = s-y at h
    omega

/-- Concrete bound for pairs in heavy reflection cores. The hypothesis only
counts overlaps with positive translations, as in the position-set problem. -/
theorem heavy_reflection_short_pairs (B I : Finset ℤ) (shortPairs : Finset (Finset ℤ))
    (M : ℕ) (positive_lags : ∀ d : ℤ, 0 < d → (differenceStarts B d).card ≤ M) :
    (∑ s ∈ I, (shortPairs ∩ (reflectionCore B s).powersetCard 2).card) ≤
      shortPairs.card + I.card.choose 2 * M.choose 2 := by
  apply heavy_core_short_pairs
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (reflection_intersection_le B i j).trans (positive_lags _ (by omega))
  · rw [inter_comm]
    exact (reflection_intersection_le B j i).trans (positive_lags _ (by omega))

omit [DecidableEq ι] in
/-- Sum the "two distinct representations, two endpoints each" charge over
light rows of the table, using the excess above one. -/
theorem light_row_charge (I : Finset ι) (u : ι → ℕ) (T : ℕ) :
    (∑ i ∈ I.filter (fun i => u i ≤ T), 4*(u i).choose 2) ≤
      2*T*(∑ i ∈ I, (u i-1)) := by
  rw [Finset.mul_sum]
  apply le_trans (b := ∑ i ∈ I.filter (fun i => u i ≤ T), 2*T*(u i-1))
  · apply sum_le_sum
    intro i hi
    have hm := Nat.mul_le_mul_right (u i-1) (mem_filter.mp hi).2
    rw [Nat.choose_two_right]
    have hp := Nat.div_mul_le_self (u i*(u i-1)) 2
    calc 4*(u i*(u i-1)/2) ≤ 2*(u i*(u i-1)) := by omega
         _ ≤ 2*(T*(u i-1)) := Nat.mul_le_mul_left _ hm
         _ = 2*T*(u i-1) := by ring
  · exact sum_le_sum_of_subset (filter_subset ..)

omit [DecidableEq ι] in
/-- Every heavy row uses at least T units of the total excess. -/
theorem heavy_row_count (I : Finset ι) (u : ι → ℕ) (T : ℕ) :
    (I.filter (fun i => T < u i)).card * T ≤ ∑ i ∈ I, (u i-1) := by
  calc (I.filter (fun i => T < u i)).card * T =
      ∑ _i ∈ I.filter (fun i => T < u i), T := by simp
       _ ≤ ∑ i ∈ I.filter (fun i => T < u i), (u i-1) := by
         apply sum_le_sum
         intro i hi
         have h := (mem_filter.mp hi).2
         omega
       _ ≤ ∑ i ∈ I, (u i-1) := sum_le_sum_of_subset (filter_subset ..)

/-- The two summands have another unordered representation of their sum.
Loops are permitted. -/
def repeatedEdge (B : Finset ℤ) (x y : ℤ) : Prop :=
  x ∈ B ∧ y ∈ B ∧ ∃ a ∈ B, ∃ b ∈ B, x + y = a + b ∧
    ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))

theorem repeatedEdge_symm {B : Finset ℤ} {x y : ℤ} (h : repeatedEdge B x y) :
    repeatedEdge B y x := by
  obtain ⟨hx, hy, a, ha, b, hb, hsum, hpair⟩ := h
  refine ⟨hy, hx, a, ha, b, hb, by omega, ?_⟩
  rintro (h | h)
  · exact hpair (Or.inr ⟨h.2, h.1⟩)
  · exact hpair (Or.inl ⟨h.2, h.1⟩)

/-- Starts of distinct pairs at one positive lag give a duplicate cross sum. -/
theorem cross_lag_edge {B : Finset ℤ} {x y d : ℤ} (hd : 0 < d) (hxy : x ≠ y)
    (hx : x ∈ differenceStarts B d) (hy : y ∈ differenceStarts B d) :
    repeatedEdge B x (y + d) := by
  obtain ⟨hx₀, hx₁⟩ := mem_filter.mp hx
  obtain ⟨hy₀, hy₁⟩ := mem_filter.mp hy
  exact ⟨hx₀, hy₁, x + d, hx₁, y, hy₀, by ring, by omega⟩

theorem three_step_repeated_edges {B : Finset ℤ} {x y z d : ℤ} (hd : 0 < d)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hx : x ∈ differenceStarts B d) (hy : y ∈ differenceStarts B d)
    (hz : z ∈ differenceStarts B d) :
    repeatedEdge B x (y + d) ∧ repeatedEdge B (y + d) z ∧ repeatedEdge B z (x + d) :=
  ⟨cross_lag_edge hd hxy hx hy, repeatedEdge_symm (cross_lag_edge hd hyz.symm hz hy),
    cross_lag_edge hd hzx hz hx⟩

/-- Encode (start, lag, other start, other start) by its entire three-step walk. -/
def encodeLagWalk : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ
  | (x, d, y, z) => (x, y + d, z, x + d)

theorem encodeLagWalk_injective : Function.Injective encodeLagWalk := by
  rintro ⟨x, d, y, z⟩ ⟨x', d', y', z'⟩ h
  simp only [encodeLagWalk, Prod.mk.injEq] at h ⊢
  omega

/-- Assigning the middle directed edge in a three-step walk bounds the number
of possible ordered quadruples after high-degree vertices have been removed. -/
def walksWithMiddle {β : Type*} [DecidableEq β] (E : Finset (β × β))
    (neighbors : β → Finset β) : Finset (β × β × β × β) :=
  E.biUnion fun e => (neighbors e.1 ×ˢ neighbors e.2).image
    (fun ends => (ends.1, e.1, e.2, ends.2))

theorem walksWithMiddle_card {β : Type*} [DecidableEq β] (E : Finset (β × β))
    (neighbors : β → Finset β) (D : ℕ)
    (cap : ∀ e ∈ E, (neighbors e.1).card ≤ D ∧ (neighbors e.2).card ≤ D) :
    (walksWithMiddle E neighbors).card ≤ E.card * D ^ 2 := by
  apply card_biUnion_le_card_mul
  intro e he
  apply card_image_le.trans
  rw [card_product, pow_two]
  exact Nat.mul_le_mul (cap e he).1 (cap e he).2

end DecimalBlocks.PairCollisionExcess
