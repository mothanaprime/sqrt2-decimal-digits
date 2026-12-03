import DecimalBlocks.WeakTenfoldFourier

namespace DecimalBlocks.WeakCommonSumCentres

open Finset DecimalBlocks.WeakTenfoldFourier

/-- Look backward from s using each selected A-to-B jump as an offset. -/
def score (A T : Finset ℕ) (s : ℕ) : ℕ :=
  (T.filter fun t => s-t ∈ A).card

theorem score_le (A T : Finset ℕ) (s : ℕ) : score A T s ≤ T.card :=
  card_filter_le _ _

/-- Only the inspected positions need to be colored. Each constructed pair
is strictly sorted, and its smaller entry recovers the jump. -/
theorem shared_centre_bounds (A B T : Finset ℕ) (s : ℕ)
    (jumps : ∀ t ∈ T, t ∈ A ∧ t+1 ∈ B)
    (late : ∀ t ∈ T, 2*(t+1) < s)
    (colored : ∀ t ∈ T, s-1-t ∈ A ∨ s-1-t ∈ B) :
    score A T s ≤ (pairsAt A s).card ∧
    T.card - score A T (s-1) ≤ (pairsAt B s).card := by
  let f (t : ℕ) : ℕ × ℕ := (t,s-t)
  let h (t : ℕ) : ℕ × ℕ := (t+1,s-1-t)
  have injf : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  have injh : Function.Injective h := by
    intro i j he
    have e := congrArg Prod.fst he
    change i+1=j+1 at e
    omega
  have left : (T.filter fun t => s-t ∈ A).image f ⊆ pairsAt A s := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨tin, other⟩ := mem_filter.mp ht
    have sep := late t tin
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(jumps t tin).1,other⟩,
      (show t < s-t by omega),(show t+(s-t)=s by omega)⟩
  have right : (T.filter fun t => s-1-t ∉ A).image h ⊆ pairsAt B s := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨tin, other⟩ := mem_filter.mp ht
    have sep := late t tin
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(jumps t tin).2,(colored t tin).resolve_left other⟩,
      (show t+1 < s-1-t by omega),(show (t+1)+(s-1-t)=s by omega)⟩
  have hr : (T.filter fun t => s-1-t ∉ A).card ≤ (pairsAt B s).card := by
    simpa [card_image_of_injective _ injh] using card_le_card right
  have split := filter_card_add_filter_neg_card_eq_card (s := T) (fun t => s-1-t ∈ A)
  refine ⟨?_,?_⟩
  · simpa [score,card_image_of_injective _ injf] using card_le_card left
  · unfold score
    omega

/-- Without a joint centre, a score at least g forces a predecessor
strictly above k-g. All parameters and counts are natural numbers. -/
theorem backward_step (x prev uA uB k g : ℕ)
    (ha : x ≤ uA) (hb : k-prev ≤ uB) (noJoint : uA < g ∨ uB < g)
    (threshold : g ≤ k) (high : g ≤ x) : k-g < prev := by omega

/-- An upward move of size h already gives h distinct pairs of each color. -/
theorem upward_step (x prev uA uB k h : ℕ)
    (cap : x ≤ k) (ha : x ≤ uA) (hb : k-prev ≤ uB) (rise : prev+h ≤ x) :
    h ≤ uA ∧ h ≤ uB := by omega

/-- A low value is absorbing in the forward direction; if there is no low
value, the predecessor inequality applied one position later gives the
strong upper alternative everywhere on the tail. -/
theorem eventual_dichotomy (X : ℕ → ℕ) (k g N : ℕ) (gap : g ≤ k-g)
    (step : ∀ s ≥ N, g ≤ X (s+1) → k-g < X s) :
    (∃ M ≥ N, ∀ s ≥ M, X s < g) ∨ (∀ s ≥ N, k-g < X s) := by
  by_cases low : ∃ M ≥ N, X M < g
  · obtain ⟨M,hn,hm⟩ := low
    refine Or.inl ⟨M,hn,fun s hs => ?_⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
    induction d with
    | zero => simpa using hm
    | succ d ih =>
      by_contra! next
      have h := step (M+d) (by omega) next
      omega
  · right
    intro s hs
    apply step s hs
    by_contra! h
    exact low ⟨s+1,by omega,h⟩

/-- A near endpoint translated by j and its fixed far endpoint give a
strict unordered representation at the translated centre. -/
theorem translated_score (A T : Finset ℕ) (s j : ℕ)
    (near : ∀ t ∈ T, t+j ∈ A) (late : ∀ t ∈ T, 2*t+j < s) :
    score A T s ≤ (pairsAt A (s+j)).card := by
  unfold score
  apply card_le_card_of_injOn (fun t : ℕ => (t+j,s-t))
  · intro t ht
    obtain ⟨tin,far⟩ := mem_filter.mp ht
    have sep := late t tin
    exact mem_filter.mpr ⟨mem_product.mpr ⟨near t tin,far⟩,
      (show t+j < s-t by omega),(show t+j+(s-t)=s+j by omega)⟩
  · intro i _ q _ he
    have e := congrArg Prod.fst he
    change i+j=q+j at e
    omega

/-- The error term is the number of outside *positions*, since distinct
early jumps have distinct far endpoints. A,B,E need not be disjoint. -/
theorem jump_count_with_outsiders (A B E T : Finset ℕ) (s d : ℕ)
    (jumps : ∀ t ∈ T, t ∈ A ∧ t+d ∈ B) (late : ∀ t ∈ T, 2*t+d < s)
    (cover : ∀ t ∈ T, s-t ∈ A ∨ s-t ∈ B ∨ s-t ∈ E) :
    T.card ≤ (pairsAt A s).card + (pairsAt B (s+d)).card + E.card := by
  let miss := T.filter fun t => s-t ∉ A
  have a := translated_score A T s 0 (fun t ht => by simpa using (jumps t ht).1)
    (fun t ht => by have := late t ht; omega)
  simp only [Nat.add_zero] at a
  have b := translated_score B T s d (fun t ht => (jumps t ht).2) late
  have partA := filter_card_add_filter_neg_card_eq_card (s := T) (fun t => s-t ∈ A)
  have partB := filter_card_add_filter_neg_card_eq_card (s := miss) (fun t => s-t ∈ B)
  have hB : (miss.filter fun t => s-t ∈ B).card ≤ score B T s := by
    apply card_le_card
    intro t ht
    obtain ⟨hm,hb⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1,hb⟩
  have hE : (miss.filter fun t => s-t ∉ B).card ≤ E.card := by
    apply card_le_card_of_injOn (fun t : ℕ => s-t)
    · intro t ht
      obtain ⟨hm,hb⟩ := mem_filter.mp ht
      obtain ⟨tin,ha⟩ := mem_filter.mp hm
      exact ((cover t tin).resolve_left ha).resolve_left hb
    · intro i hi j hj he
      have it := (mem_filter.mp (mem_filter.mp hi).1).1
      have jt := (mem_filter.mp (mem_filter.mp hj).1).1
      have := late i it
      have := late j jt
      change s-i=s-j at he
      omega
  change score A T s + miss.card = T.card at partA
  omega

/-- With sufficiently many jumps of each orientation, two centres s,s+d
that are both deficient must each lack precisely the same color. -/
theorem consecutive_deficiencies (A B E T V : Finset ℕ) (s d g : ℕ)
    (forward : ∀ t ∈ T, t ∈ A ∧ t+d ∈ B)
    (backward : ∀ t ∈ V, t ∈ B ∧ t+d ∈ A)
    (lateT : ∀ t ∈ T, 2*t+d < s) (lateV : ∀ t ∈ V, 2*t+d < s)
    (coverT : ∀ t ∈ T, s-t ∈ A ∨ s-t ∈ B ∨ s-t ∈ E)
    (coverV : ∀ t ∈ V, s-t ∈ B ∨ s-t ∈ A ∨ s-t ∈ E)
    (manyT : 2*g-1+E.card ≤ T.card) (manyV : 2*g-1+E.card ≤ V.card)
    (left : (pairsAt A s).card < g ∨ (pairsAt B s).card < g)
    (right : (pairsAt A (s+d)).card < g ∨ (pairsAt B (s+d)).card < g) :
    ((pairsAt A s).card < g ∧ (pairsAt A (s+d)).card < g ∧
      g ≤ (pairsAt B s).card ∧ g ≤ (pairsAt B (s+d)).card) ∨
    ((pairsAt B s).card < g ∧ (pairsAt B (s+d)).card < g ∧
      g ≤ (pairsAt A s).card ∧ g ≤ (pairsAt A (s+d)).card) := by
  have h1 := jump_count_with_outsiders A B E T s d forward lateT coverT
  have h2 := jump_count_with_outsiders B A E V s d backward lateV coverV
  omega

/-- The square equation after coding digits 1 and 4 by bits, before extracting carries. -/
theorem binary_tail_square {Y Q S : ℝ} (h : (Q + 27 * Y)^2 = 162 * S) :
    2 * Q * Y + 27 * Y^2 = 6 * S - Q^2 / 27 := by
  nlinarith

/-- The three possible residues and their deterministic order, before division by 27. -/
theorem three_phases :
    (∀ a : Fin 27, let u := ((9*a.val+1)^2) % 27
                   u = 1 ∨ u = 10 ∨ u = 19) ∧
    ((10*26)%27 = 17 ∧ (10*17)%27 = 8 ∧ (10*8)%27 = 26) := by
  decide

end DecimalBlocks.WeakCommonSumCentres
