import Mathlib.Tactic

/-! The units-digit choice for the five-block construction. Each of four
adjacent pairs consists of an upper affine row and that row less one. -/

namespace DecimalBlocks.UniformMovingTargetBlocks

abbrev Digit := ZMod 10

/-- Distance from the crossing point, with the slope of the row. -/
def offset (positive : Bool) (cross x : Digit) : Digit :=
  if positive then x - cross else cross - x

private def location (positive : Bool) (cross target : Digit) : Digit :=
  if positive then cross + target else cross - target

def PairSafe (positive : Bool) (cross x : Digit) : Prop :=
  offset positive cross x ≠ 7 ∧ offset positive cross x - 1 ≠ 7

instance (b : Bool) (s x : Digit) : Decidable (PairSafe b s x) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem safe_iff :
    ∀ (b : Bool) (s x : Digit),
      PairSafe b s x ↔ x ≠ location b s 7 ∧ x ≠ location b s 8 := by
  native_decide

/-- At a common crossing, either neighboring digit is safe for both slopes. -/
private theorem neighbors :
    ∀ (b : Bool) (s : Digit),
      PairSafe b s (s+1) ∧ PairSafe b s (s-1) ∧
      s+1 ≠ s-1 ∧ s+1 ≠ s ∧ s-1 ≠ s := by native_decide

/-- For four pairs and a forbidden digit from the singleton row, choose a
digit safe for every row and away from at least one crossing. -/
theorem choose_units (b : Fin 4 → Bool) (s : Fin 4 → Digit) (singleBad : Digit) :
    ∃ x : Digit, x ≠ singleBad ∧ (∀ i, PairSafe (b i) (s i) x) ∧ ∃ i, x ≠ s i := by
  classical
  by_cases common : ∀ i, s i = s 0
  · by_cases plus : s 0 + 1 = singleBad
    · refine ⟨s 0 - 1, ?_, ?_, 0, (neighbors true (s 0)).2.2.2.2⟩
      · rw [← plus]
        exact (neighbors true (s 0)).2.2.1.symm
      · intro i
        rw [common i]
        exact (neighbors (b i) (s 0)).2.1
    · refine ⟨s 0 + 1, plus, ?_, 0, (neighbors true (s 0)).2.2.2.1⟩
      intro i
      rw [common i]
      exact (neighbors (b i) (s 0)).1
  · let left := (Finset.univ : Finset (Fin 4)).image (fun i => location (b i) (s i) 7)
    let right := (Finset.univ : Finset (Fin 4)).image (fun i => location (b i) (s i) 8)
    let bad := insert singleBad (left ∪ right)
    have leftBound : left.card ≤ 4 := Finset.card_image_le.trans (by decide)
    have rightBound : right.card ≤ 4 := Finset.card_image_le.trans (by decide)
    have unionBound := Finset.card_union_le left right
    have insertBound := Finset.card_insert_le singleBad (left ∪ right)
    have size : bad.card ≤ 9 := by dsimp [bad]; omega
    obtain ⟨x,hx⟩ : ∃ x : Digit, x ∉ bad := by
      by_contra! all
      have full : bad = Finset.univ := Finset.eq_univ_of_forall all
      have : bad.card = 10 := by rw [full]; decide
      omega
    have clean : x ≠ singleBad ∧ x ∉ left ∧ x ∉ right := by
      simpa [bad] using hx
    refine ⟨x, clean.1, ?_, ?_⟩
    · intro i
      apply (safe_iff (b i) (s i) x).2
      constructor
      · rintro rfl
        exact clean.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · rintro rfl
        exact clean.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · by_contra! all
      exact common (fun i => (all i).symm.trans (all 0))

/-- The upper row of an adjacent pair is c ± x. The singleton also has slope ±1. -/
def affine (b : Bool) (c x : Digit) : Digit := if b then c+x else c-x

private def root (b : Bool) (c : Digit) : Digit := if b then -c else c

private theorem normalize_rows :
    ∀ (b : Bool) (c x : Digit),
      affine b c x = offset b (root b c) x ∧
      (affine b c x = 0 ↔ x = root b c) ∧
      (affine b c x = 7 ↔ x = location b (root b c) 7) := by native_decide

theorem nine_affine_rows (b : Fin 4 → Bool) (c : Fin 4 → Digit) (b₀ : Bool) (c₀ : Digit) :
    ∃ x : Digit, affine b₀ c₀ x ≠ 7 ∧
      (∀ i, affine (b i) (c i) x ≠ 7 ∧ affine (b i) (c i) x - 1 ≠ 7) ∧
      ∃ i, affine (b i) (c i) x ≠ 0 := by
  obtain ⟨x, single, pairs, i, away⟩ :=
    choose_units b (fun j => root (b j) (c j)) (location b₀ (root b₀ c₀) 7)
  refine ⟨x, fun h => single ((normalize_rows b₀ c₀ x).2.2.mp h), ?_, i, ?_⟩
  · intro j
    rw [(normalize_rows (b j) (c j) x).1]
    exact pairs j
  · exact fun h => away ((normalize_rows (b i) (c i) x).2.1.mp h)

/-- Equal high parts after deleting the units digit; negative rows use
Euclidean division as in the block construction. -/
theorem equal_high_parts {n : ℤ} (nonzeroUnits : n % 10 ≠ 0) :
    (n - 1) / 10 = n / 10 := by omega

/-- Replace a terminal 7 by 6 and append d nines, for A = 10^d. The new
numerator is A*J-1 at denominator A^7. It preserves the five-block cylinder
of J at denominator A^6, even with a nonzero integer part v. -/
theorem finite_correction_preserves_cylinder {A J N t v : ℤ}
    (hA : 10 ≤ A) (ht : 7 ≤ t) (htA : t < A)
    (hrow : (A+1)*J = A^6*v+A*N+t) :
    ((A+1)*(A*J-1)) / A^2 = A^5*v+N := by
  have apos : 0 < A := by omega
  have size : 0 < A^2 := sq_pos_of_pos apos
  have lo : 0 ≤ A*t-(A+1) := by
    have := mul_le_mul_of_nonneg_left ht apos.le
    linarith
  have hi : A*t-(A+1) < A^2 := by
    have := mul_lt_mul_of_pos_left htA apos
    nlinarith
  have identity : (A+1)*(A*J-1) = (A*t-(A+1)) + A^2*(A^5*v+N) := by
    calc
      _ = A*((A+1)*J)-(A+1) := by ring
      _ = _ := by rw [hrow]; ring
  rw [identity, Int.add_mul_ediv_left _ _ size.ne', Int.ediv_eq_zero_of_lt lo hi, zero_add]

/-- At either type of adjacent jump both actual block values reduce to the
target block B. Here h is the exact multiple crossed by the signed quotient. -/
theorem adjacent_jump_value (A N t B h : ℤ) :
    (N-t+B = (A+1)*h →
      (t-N+h) % A = B % A ∧ ((t+1)-N+(h-1)) % A = B % A) ∧
    (-N+t+B = (A+1)*h-1 →
      (N-t+(h-1)) % A = B % A ∧ (N-(t+1)+h) % A = B % A) := by
  have residue : (B + A*(-h)) % A = B % A := by simp
  constructor <;> intro jump <;> constructor
  all_goals
    convert residue using 1
    congr 1
    linarith

/-- With six fixed rows and one adjacent pair there is a units digit that
avoids every forbidden 7 and merges the pair for the next column. The input
digit is free at this step. -/
theorem merge_after_six_singletons (fixedBad : Fin 6 → Digit) (b : Bool) (c : Digit) :
    ∃ x : Digit, (∀ j, x ≠ fixedBad j) ∧ affine b c x ≠ 7 ∧
      affine b c x - 1 ≠ 7 ∧ affine b c x ≠ 0 := by
  classical
  let s := root b c
  let marked : Finset Digit := {s, location b s 7, location b s 8}
  let fixed : Finset Digit := Finset.univ.image fixedBad
  have bound1 : fixed.card ≤ 6 := Finset.card_image_le.trans (by decide)
  have bound2 : marked.card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_le_two) 1)
  have bound := Finset.card_union_le fixed marked
  obtain ⟨x,hx⟩ : ∃ x : Digit, x ∉ fixed ∪ marked := by
    by_contra! all
    have hfull : fixed ∪ marked = Finset.univ := Finset.eq_univ_of_forall all
    have hcard : (fixed ∪ marked).card = 10 := by rw [hfull]; decide
    omega
  have free : x ∉ fixed ∧ x ≠ s ∧ x ≠ location b s 7 ∧ x ≠ location b s 8 := by
    simpa [marked, and_comm, and_left_comm, and_assoc] using hx
  have good := (safe_iff b s x).2 free.2.2
  have norm := normalize_rows b c x
  exact ⟨x, fun j e => free.1 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, e.symm⟩),
    norm.1 ▸ good.1, (by rw [norm.1]; exact good.2), fun e => free.2.1 (norm.2.1.mp e)⟩

/-- In disjoint integer windows, one designated jump per row costs at most
one window per row. Disjointness is only needed for internal edges, so the
closed intervals may even share boundary points. -/
theorem constant_windows_away_from_jumps {W R V : Type*}
    [Fintype W] [Nonempty W] [Fintype R]
    (lo hi : W → ℕ) (f : R → ℕ → V) (cut : R → ℕ)
    (separate : ∀ w v i, lo w ≤ i → i < hi w → lo v ≤ i → i < hi v → w = v)
    (stable : ∀ r w i, lo w ≤ i → i < hi w → i ≠ cut r → f r (i+1) = f r i) :
    ∃ clean : Finset W, Fintype.card W - Fintype.card R ≤ clean.card ∧
      ∀ w ∈ clean, ∀ r i, lo w ≤ i → i ≤ hi w → f r i = f r (lo w) := by
  classical
  let owner (i : ℕ) : W := if h : ∃ w, lo w ≤ i ∧ i < hi w then h.choose
    else Classical.choice inferInstance
  have owner_eq (i : ℕ) (w : W) (lower : lo w ≤ i) (upper : i < hi w) :
      owner i = w := by
    have hit : ∃ v, lo v ≤ i ∧ i < hi v := ⟨w,lower,upper⟩
    simp only [owner, dif_pos hit]
    exact separate _ _ i hit.choose_spec.1 hit.choose_spec.2 lower upper
  let excluded : Finset W := Finset.univ.image fun r => owner (cut r)
  have cost : excluded.card ≤ Fintype.card R := by
    exact Finset.card_image_le.trans (by simp)
  refine ⟨Finset.univ \ excluded, ?_, ?_⟩
  · have count := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ excluded)
    rw [Finset.card_univ] at count
    omega
  · intro w hw r i lower upper
    have outside := (Finset.mem_sdiff.mp hw).2
    have edge (j : ℕ) (left : lo w ≤ j) (right : j < hi w) : f r (j+1) = f r j := by
      apply stable r w j left right
      intro equal
      have hit := owner_eq j w left right
      rw [equal] at hit
      exact outside (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hit⟩)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le lower
    induction n with
    | zero => simp
    | succ k ih =>
      have interior : lo w + k < hi w := by omega
      rw [Nat.add_succ, edge _ (by omega) interior, ih (by omega) interior.le]

/-- The actual seven-block parameter count. A row is allowed to be constant
on the entire domain. A jump immediately before a window does not spoil it. -/
theorem seven_block_eight_windows {V : Type*} (A : ℕ)
    (lo hi : Fin 8 → ℕ) (f : Fin 6 → ℕ → V)
    (bounded : ∀ w, hi w < A)
    (separate : ∀ w v i, lo w ≤ i → i < hi w → lo v ≤ i → i < hi v → w = v)
    (once : ∀ r x y, x+1 < A → y+1 < A →
      f r (x+1) ≠ f r x → f r (y+1) ≠ f r y → x = y) :
    ∃ clean : Finset (Fin 8), 2 ≤ clean.card ∧
      ∀ w ∈ clean, ∀ r i, lo w ≤ i → i ≤ hi w → f r i = f r (lo w) := by
  classical
  have pinned (r : Fin 6) : ∃ c : ℕ, ∀ w i, lo w ≤ i → i < hi w →
      i ≠ c → f r (i+1) = f r i := by
    by_cases jumps : ∃ x, x+1 < A ∧ f r (x+1) ≠ f r x
    · obtain ⟨x, hx, changeAtX⟩ := jumps
      refine ⟨x, ?_⟩
      intro w i _ hEnd other
      by_contra changeAtI
      exact other (once r i x (by have := bounded w; omega) hx changeAtI changeAtX)
    · refine ⟨0, ?_⟩
      intro w i _ hEnd _
      by_contra changeAtI
      exact jumps ⟨i, by have := bounded w; omega, changeAtI⟩
  choose cut stable using pinned
  simpa using constant_windows_away_from_jumps lo hi f cut separate stable

/-- Specialization to the eight windows [1000*T,1000*T+999] used after
fixing the upper decimal columns. -/
theorem seven_block_thousand_windows {V : Type*} (A : ℕ) (T : Fin 8 → ℕ)
    (f : Fin 6 → ℕ → V) (distinct : Function.Injective T)
    (bounded : ∀ w, 1000*T w+999 < A)
    (once : ∀ r x y, x+1 < A → y+1 < A →
      f r (x+1) ≠ f r x → f r (y+1) ≠ f r y → x = y) :
    ∃ clean : Finset (Fin 8), 2 ≤ clean.card ∧ ∀ w ∈ clean, ∀ r u, u < 1000 →
      f r (1000*T w+u) = f r (1000*T w) := by
  have separate (w v : Fin 8) (i : ℕ) (wl : 1000*T w ≤ i)
      (wh : i < 1000*T w+999) (vl : 1000*T v ≤ i) (vh : i < 1000*T v+999) :
      w = v := distinct (by omega)
  obtain ⟨clean, count, flat⟩ := seven_block_eight_windows A
    (fun w => 1000*T w) (fun w => 1000*T w+999) f bounded separate once
  exact ⟨clean, count, fun w hw r u hu => flat w hw r _ (by omega) (by omega)⟩

end DecimalBlocks.UniformMovingTargetBlocks
