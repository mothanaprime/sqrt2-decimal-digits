import Mathlib.Tactic

/-! Distinct factors in a finite word near a periodic template in edit distance. -/

namespace DecimalBlocks.PeriodicEditWindows

open Finset

variable {α : Type*} [DecidableEq α]

/-- At a valid start all entries of this length-m window are present. -/
def window (m : ℕ) (xs : List α) (i : ℕ) : Fin m → Option α :=
  fun j => xs[i+j.val]?

def factors (m : ℕ) (xs : List α) : Finset (Fin m → Option α) :=
  (range (xs.length + 1 - m)).image (window m xs)

omit [DecidableEq α] in
private lemma prefix_window (m i : ℕ) (pre rest : List α) (h : i+m ≤ pre.length) :
    window m (pre ++ rest) i = window m pre i := by
  funext j
  exact List.getElem?_append_left (by have := j.isLt; omega)

omit [DecidableEq α] in
private lemma suffix_window (m i : ℕ) (pre rest : List α) (h : pre.length ≤ i) :
    window m (pre ++ rest) i = window m rest (i-pre.length) := by
  funext j
  unfold window
  rw [List.getElem?_append_right (by omega)]
  congr 1
  omega

/-- The unaffected windows lie wholly in the common prefix or wholly in the
common suffix. Every other new start is at most m-1 places left of the splice. -/
theorem splice_subset (m : ℕ) (pre cut put tail : List α) (hput : put.length ≤ 1) :
    factors m (pre ++ put ++ tail) ⊆ factors m (pre ++ cut ++ tail) ∪
      (range m).image (fun j => window m (pre ++ put ++ tail) (pre.length - j)) := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
  have hi' := mem_range.mp hi
  simp only [List.length_append] at hi'
  by_cases left : i+m ≤ pre.length
  · apply mem_union_left
    apply mem_image.mpr
    refine ⟨i, mem_range.mpr (by simp; omega), ?_⟩
    simp only [List.append_assoc, prefix_window m i pre _ left]
  by_cases right : pre.length+put.length ≤ i
  · apply mem_union_left
    apply mem_image.mpr
    let a := pre.length+cut.length+(i-(pre.length+put.length))
    have ha : pre.length+cut.length ≤ a := by dsimp [a]; omega
    refine ⟨a, mem_range.mpr (by simp; dsimp [a]; omega), ?_⟩
    rw [suffix_window m a (pre++cut) tail (by simpa using ha),
        suffix_window m i (pre++put) tail (by simpa using right)]
    simp only [a, List.length_append, Nat.add_sub_cancel_left]
  · apply mem_union_right
    apply mem_image.mpr
    refine ⟨pre.length - i, mem_range.mpr (by omega), ?_⟩
    rw [show pre.length - (pre.length-i) = i by omega]

/-- One letter may be inserted, deleted, substituted, or left unchanged. -/
inductive OneEdit : List α → List α → Prop
  | splice (pre cut put tail : List α) (hcut : cut.length ≤ 1) (hput : put.length ≤ 1) :
      OneEdit (pre ++ cut ++ tail) (pre ++ put ++ tail)

theorem new_factor_count {xs ys : List α} (m : ℕ) (step : OneEdit xs ys) :
    ((factors m ys) \ (factors m xs)).card ≤ m := by
  cases step with
  | splice pre cut put tail hc hp =>
    let extra := (range m).image (fun j => window m (pre ++ put ++ tail) (pre.length - j))
    have sub : factors m (pre ++ put ++ tail) \ factors m (pre ++ cut ++ tail) ⊆ extra := by
      intro w hw
      exact ((mem_union.mp (splice_subset m pre cut put tail hp (mem_sdiff.mp hw).1)).resolve_left
        (mem_sdiff.mp hw).2)
    exact (card_le_card sub).trans ((card_image_le).trans (le_of_eq (card_range m)))

theorem one_edit_count {xs ys : List α} (m : ℕ) (step : OneEdit xs ys) :
    (factors m ys).card ≤ (factors m xs).card + m := by
  have h := new_factor_count m step
  have hi := card_le_card (inter_subset_right (s₁ := factors m ys) (s₂ := factors m xs))
  have eq := card_sdiff_add_card_inter (factors m ys) (factors m xs)
  omega

inductive EditScript (xs : List α) : ℕ → List α → Prop
  | nil : EditScript xs 0 xs
  | next {k ys zs} : EditScript xs k ys → OneEdit ys zs → EditScript xs (k+1) zs

theorem script_count {xs ys : List α} {k : ℕ} (m : ℕ) (script : EditScript xs k ys) :
    (factors m ys).card ≤ (factors m xs).card + m*k := by
  induction script with
  | nil => simp
  | next _ step ih =>
    have h := one_edit_count m step
    rw [Nat.mul_succ]
    omega

/-- Count factors genuinely absent from the initial word, allowing words to be
destroyed and recreated during the edit script. -/
theorem script_new_factors {xs ys : List α} {k : ℕ} (m : ℕ) (script : EditScript xs k ys) :
    (factors m ys \ factors m xs).card ≤ m*k := by
  induction script with
  | nil => simp
  | @next k old new prev step ih =>
    have sub : factors m new \ factors m xs ⊆
        (factors m new \ factors m old) ∪ (factors m old \ factors m xs) := by
      intro w hw
      obtain ⟨hn, hx⟩ := mem_sdiff.mp hw
      by_cases ho : w ∈ factors m old
      · exact mem_union_right _ (mem_sdiff.mpr ⟨ho, hx⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hn, ho⟩)
    have hc := (card_le_card sub).trans (card_union_le ..)
    have one := new_factor_count m step
    rw [Nat.mul_succ]
    omega

theorem shared_factor_count {xs ys : List α} {k : ℕ} (m : ℕ) (script : EditScript xs k ys) :
    (factors m ys).card ≤ (factors m ys ∩ factors m xs).card + m*k := by
  have hn := script_new_factors m script
  have he := card_sdiff_add_card_inter (factors m ys) (factors m xs)
  omega

def periodicPrefix (n p : ℕ) (hp : 0 < p) (letter : Fin p → α) : List α :=
  List.ofFn fun i : Fin n => letter ⟨i.val % p, Nat.mod_lt _ hp⟩

theorem periodic_factor_count (n p : ℕ) (hp : 0 < p) (letter : Fin p → α) (m : ℕ) :
    (factors m (periodicPrefix n p hp letter)).card ≤ p := by
  let phase (a : ℕ) : Fin m → Option α :=
    fun j => some (letter ⟨(a+j.val)%p, Nat.mod_lt _ hp⟩)
  have sub : factors m (periodicPrefix n p hp letter) ⊆ (range p).image phase := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    have hb := mem_range.mp hi
    simp only [periodicPrefix, List.length_ofFn] at hb
    apply mem_image.mpr
    refine ⟨i%p, mem_range.mpr (Nat.mod_lt i hp), ?_⟩
    funext j
    have hpos : i+j.val < n := by have := j.isLt; omega
    simp only [phase, window, periodicPrefix, List.getElem?_ofFn, dif_pos hpos, Nat.mod_add_mod]
  exact (card_le_card sub).trans (card_image_le.trans (le_of_eq (card_range p)))

/-- If all length-m factors of the target have distinct starts, compare the
N+1-m different factors to the at most p template factors and m*k new ones. -/
theorem periodic_edit_lower {n p m k : ℕ} (hp : 0 < p) (letter : Fin p → α) (ys : List α)
    (script : EditScript (periodicPrefix n p hp letter) k ys)
    (distinct : Set.InjOn (window m ys) (↑(range (ys.length + 1 - m)) : Set ℕ)) :
    ys.length + 1 - m ≤ p + m*k := by
  have hc : (factors m ys).card = ys.length + 1 - m := by
    unfold factors
    rw [card_image_of_injOn distinct, card_range]
  rw [← hc]
  exact (script_count m script).trans (Nat.add_le_add_right (periodic_factor_count n p hp letter m) _)

/-- Valid zero-based starts whose half-open window [i,i+m) contains a mark p. -/
def startsAtMarker (n m p : ℕ) : Finset ℕ :=
  (range (n + 1 - m)).filter fun i => i ≤ p ∧ p < i+m

theorem startsAtMarker_card (n m p : ℕ) : (startsAtMarker n m p).card ≤ m := by
  have sub : startsAtMarker n m p ⊆ (range m).image (fun d => p-d) := by
    intro i hi
    obtain ⟨hil, hir⟩ := (mem_filter.mp hi).2
    exact mem_image.mpr ⟨p-i, mem_range.mpr (by omega), by omega⟩
  exact (card_le_card sub).trans (card_image_le.trans (le_of_eq (card_range m)))

def markedStarts (n m : ℕ) (marks : Finset ℕ) : Finset ℕ :=
  marks.biUnion (startsAtMarker n m)

theorem markedStarts_card (n m : ℕ) (marks : Finset ℕ) :
    (markedStarts n m marks).card ≤ m*marks.card := by
  rw [Nat.mul_comm]
  apply card_biUnion_le_card_mul
  exact fun p _ => startsAtMarker_card n m p

/-- Windows disjoint from all marks belong to a specified library. Marked
windows can contribute at most m additional distinct words per mark. -/
theorem marked_library_count (xs : List α) (m : ℕ) (marks : Finset ℕ)
    (lib : Finset (Fin m → Option α))
    (clean : ∀ i < xs.length + 1 - m, (∀ p ∈ marks, p < i ∨ i+m ≤ p) →
      window m xs i ∈ lib) :
    (factors m xs).card ≤ lib.card + m*marks.card := by
  let bad := markedStarts xs.length m marks
  have sub : factors m xs ⊆ lib ∪ bad.image (window m xs) := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    by_cases h : i ∈ bad
    · exact mem_union_right _ (mem_image.mpr ⟨i, h, rfl⟩)
    · apply mem_union_left
      apply clean i (mem_range.mp hi)
      intro p hp
      by_contra! covered
      exact h (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hi, by omega⟩⟩)
  have hb : (bad.image (window m xs)).card ≤ m*marks.card :=
    card_image_le.trans (markedStarts_card ..)
  exact ((card_le_card sub).trans (card_union_le ..)).trans (Nat.add_le_add_left hb _)

/-- Candidate words and two constant words cover every unmarked window.
Only the covering hypothesis is specific to the readback application. -/
theorem two_constant_readback_bound (xs ys : List α) (m failures : ℕ) (marks : Finset ℕ)
    (lo hi : α) (cap : marks.card ≤ 2*failures+1)
    (clean : ∀ i < xs.length + 1 - m, (∀ p ∈ marks, p < i ∨ i+m ≤ p) →
      window m xs i ∈ factors m ys ∨ window m xs i = (fun _ => some lo) ∨
        window m xs i = (fun _ => some hi)) :
    (factors m xs).card ≤ (factors m ys).card + 2 + m*(2*failures+1) := by
  let low : Fin m → Option α := fun _ => some lo
  let high : Fin m → Option α := fun _ => some hi
  let lib := insert low (insert high (factors m ys))
  have hc := marked_library_count xs m marks lib (by
    intro i h away
    rcases clean i h away with w | w | w
    · exact mem_insert_of_mem (mem_insert_of_mem w)
    · exact mem_insert.mpr (Or.inl w)
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl w)))
  have h1 := card_insert_le low (insert high (factors m ys))
  have h2 := card_insert_le high (factors m ys)
  have hm := Nat.mul_le_mul_left m cap
  dsimp only [lib] at hc
  omega

/-- A residue 19 mod 20 forces consecutive decimal digits 9 and then 1..6.
The closed parameter interval also includes the narrower readback range. -/
theorem floor19_decimal_digits (y c : ℝ) (hc₁ : 3/5 ≤ c) (hc₂ : c ≤ 4/5)
    (row : ⌊2*y+c⌋ % 20 = 19) :
    ⌊y⌋ % 10 = 9 ∧ 1 ≤ ⌊10*y⌋ % 10 ∧ ⌊10*y⌋ % 10 ≤ 6 := by
  let k := ⌊2*y+c⌋ / 20
  have he : ⌊2*y+c⌋ = 20*k+19 := by dsimp [k]; omega
  have lo := Int.floor_le (2*y+c)
  have hi := Int.lt_floor_add_one (2*y+c)
  rw [he] at lo hi
  push_cast at lo hi
  have first : ⌊y⌋ = 10*k+9 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  have secondLo : 100*k+91 ≤ ⌊10*y⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  have secondHi : ⌊10*y⌋ < 100*k+97 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith
  omega

/-- The two shifts may have different parameters within the allowed range. -/
theorem no_consecutive_floor19 (y c c' : ℝ)
    (hc₁ : 3/5 ≤ c) (hc₂ : c ≤ 4/5) (hc₁' : 3/5 ≤ c') (hc₂' : c' ≤ 4/5)
    (row : ⌊2*y+c⌋ % 20 = 19) : ⌊2*(10*y)+c'⌋ % 20 ≠ 19 := by
  intro next
  have h := (floor19_decimal_digits y c hc₁ hc₂ row).2.2
  have hn := (floor19_decimal_digits (10*y) c' hc₁' hc₂' next).1
  omega

/-- Within one hundredth of an integer, the first two decimal places
read by floors are either both zero or both nine, including for negative y. -/
theorem near_integer_two_digits (y : ℝ) (a : ℤ) (h : |y - (a : ℝ)| < 1/100) :
    (⌊10*y⌋ % 10 = 0 ∧ ⌊100*y⌋ % 10 = 0) ∨
      (⌊10*y⌋ % 10 = 9 ∧ ⌊100*y⌋ % 10 = 9) := by
  obtain ⟨lo, hi⟩ := abs_lt.mp h
  by_cases side : (a : ℝ) ≤ y
  · have h10 : ⌊10*y⌋ = 10*a := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    have h100 : ⌊100*y⌋ = 100*a := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    left
    omega
  · have h10 : ⌊10*y⌋ = 10*a-1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    have h100 : ⌊100*y⌋ = 100*a-1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    right
    omega

theorem near_integer_no_digit_change (y : ℝ) (h : ∃ a : ℤ, |y - (a : ℝ)| < 1/100) :
    ⌊10*y⌋ % 10 = ⌊100*y⌋ % 10 := by
  obtain ⟨a, ha⟩ := h
  rcases near_integer_two_digits y a ha with hz | hn <;> omega

end DecimalBlocks.PeriodicEditWindows
