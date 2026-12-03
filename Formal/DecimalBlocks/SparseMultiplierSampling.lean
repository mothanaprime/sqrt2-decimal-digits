import DecimalBlocks.RealDigits
import Mathlib.Tactic

namespace DecimalBlocks.SparseMultiplierSampling

/-- Equal source words keep the two unwrapped phases close for every probe
in the size budget, at a scale independent of the probe. -/
theorem equal_word_keeps_probes_close (x : ℝ) (i j l m : ℕ)
    (budget : 12*m ≤ 10^l) (same : radixBlock 10 i l x = radixBlock 10 j l x) :
    |(m:ℝ)*(Int.fract ((10:ℝ)^i*x) - Int.fract ((10:ℝ)^j*x))| ≤ 1/12 := by
  let y := Int.fract ((10:ℝ)^i*x)
  let z := Int.fract ((10:ℝ)^j*x)
  let B : ℝ := 10^l
  have pos : 0 < B := by dsimp [B]; positivity
  rw [radixBlock_eq_floor_fract,radixBlock_eq_floor_fract] at same
  change ⌊B*y⌋ = ⌊B*z⌋ at same
  have lo := Int.floor_le (B*y)
  have hi := Int.lt_floor_add_one (B*y)
  rw [same] at lo hi
  have small : |B*(y-z)| < 1 := by
    apply abs_lt.mpr
    constructor <;> linarith [Int.floor_le (B*z),Int.lt_floor_add_one (B*z)]
  change |(m:ℝ)*(y-z)| ≤ 1/12
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
  rw [abs_mul,abs_of_pos pos] at small
  have cap : 12*(m:ℝ) ≤ B := by
    dsimp [B]
    exact_mod_cast budget
  have bound := mul_le_mul_of_nonneg_right cap (abs_nonneg (y-z))
  linarith only [small,bound]

/-- Integer labels in a real interval of integral length, open at the top. -/
private theorem interval_count (S : Finset ℤ) (v : ℝ) (k : ℕ)
    (inside : ∀ z ∈ S, v ≤ (z : ℝ) ∧ (z : ℝ) < v+k) : S.card ≤ k := by
  have incl : S ⊆ Finset.Ico ⌈v⌉ (⌈v⌉+(k:ℤ)) := by
    intro z hz
    obtain ⟨lo, hi⟩ := inside z hz
    apply Finset.mem_Ico.mpr
    refine ⟨Int.ceil_le.mpr lo, ?_⟩
    exact_mod_cast hi.trans_le (add_le_add_right (Int.le_ceil v) _)
  simpa using Finset.card_le_card incl

/-- After fixing a decimal prefix at the scale of the frequency, an integer
target has at most three possible lifts in the parent cylinder. -/
theorem parent_lifts (Z : Finset ℤ) (a v R : ℝ) (ha : 0 ≤ a) (cap : a ≤ 1)
    (large : 2 ≤ R) (witness : ∀ z ∈ Z, ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧
      |a*y+v-z| < 1/R) : Z.card ≤ 3 := by
  apply interval_count Z (v-1) 3
  intro z hz
  obtain ⟨y,lo,hi,h⟩ := witness z hz
  have eps : 1/R ≤ 1/2 := (div_le_div_iff_of_pos_left (by norm_num)
    (by linarith) (by norm_num)).mpr large
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  have upper := mul_le_mul_of_nonneg_left hi ha
  constructor <;> norm_num <;> linarith [mul_nonneg ha lo]

/-- For one lift, at most 22 distinct child cylinders can contain a point
whose scaled value misses that integer by less than one child width. -/
theorem child_bins (S : Finset ℤ) (a v R : ℝ) (z : ℤ) (ha : 1/10 ≤ a)
    (pos : 0 < R) (witness : ∀ j ∈ S, ∃ y : ℝ, j = ⌊R*y⌋ ∧
      |a*y+v-z| < 1/R) : S.card ≤ 22 := by
  have apos : 0<a := by linarith
  apply interval_count S (R*(z-v)/a-11) 22
  intro j hj
  obtain ⟨y,rfl,h⟩ := witness j hj
  obtain ⟨lo,hi⟩ := abs_lt.mp h
  have e1 := mul_lt_mul_of_pos_left lo pos
  have e2 := mul_lt_mul_of_pos_left hi pos
  have one : R*(1/R)=1 := by field_simp
  have ident : a*(R*y) - R*(z-v) = R*(a*y+v-z) := by ring
  have yl : R*(z-v)/a-10 < R*y := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ apos]
    nlinarith only [e1,one,ident,ha]
  have yu : R*y < R*(z-v)/a+10 := by
    rw [← sub_lt_iff_lt_add,lt_div_iff₀ apos]
    nlinarith only [e2,one,ident,ha]
  constructor <;> norm_num <;> linarith [Int.floor_le (R*y),Int.lt_floor_add_one (R*y)]

/-- Distinct bit strings giving distinct child labels have at most 66
successful choices, regardless of the number of bits in the parent. -/
theorem surviving_choices {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f g : ι → ℤ) (Z : Finset ℤ) (cap : Z.card ≤ 3)
    (into : ∀ i ∈ S, f i ∈ Z)
    (inj : (↑S : Set ι).InjOn g)
    (children : ∀ z ∈ Z, ((S.filter (fun i => f i=z)).image g).card ≤ 22) :
    S.card ≤ 66 := by
  rw [Finset.card_eq_sum_card_fiberwise into]
  calc
    _ ≤ ∑ _z ∈ Z, 22 := by
      apply Finset.sum_le_sum
      intro z hz
      have sub : (↑(S.filter (fun i => f i=z)) : Set ι) ⊆ ↑S := by
        intro i hi
        exact (Finset.mem_filter.mp hi).1
      rw [← Finset.card_image_of_injOn (inj.mono sub)]
      exact children z hz
    _ ≤ 66 := by simp; omega

/-- Two disjoint windows may use different sets of free digit positions.
If the second window records its bits injectively, each choice for the
first window collides with at most one choice for the second. -/
theorem distinct_window_choices {α β γ : Type*} [Fintype α] [DecidableEq α]
    (first : α → γ) (second : β → γ) (inj : Function.Injective second)
    (bad : Finset (α × β)) (matchWord : ∀ v ∈ bad, first v.1 = second v.2) :
    bad.card ≤ Fintype.card α := by
  have maps : ∀ v ∈ bad, v.1 ∈ (Finset.univ : Finset α) := by simp
  have one : (↑bad : Set (α × β)).InjOn Prod.fst := by
    intro v hv w hw eq
    have same := (matchWord v hv).symm.trans ((congrArg first eq).trans (matchWord w hw))
    exact Prod.ext eq (inj same)
  simpa using Finset.card_le_card_of_injOn Prod.fst maps one

end DecimalBlocks.SparseMultiplierSampling
