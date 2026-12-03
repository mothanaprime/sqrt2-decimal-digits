import DecimalBlocks.WordValue
import Mathlib.Tactic

namespace DecimalBlocks.PellCollisionInverse

open Finset
open scoped Classical
noncomputable section

/-- A period visible inside a finite word. -/
def ShortPeriod {k : ℕ} (w : Fin k → Fin 10) (D : ℕ) : Prop :=
  ∃ d, 0 < d ∧ d ≤ D ∧ ∀ h : Fin k, ∀ fits : h.val+d < k,
    w h = w ⟨h.val+d, fits⟩

private theorem overlap {s : DigitStream} {k D i j : ℕ} (order : i < j)
    (close : j ≤ i+D) (eq : wordAt s k i = wordAt s k j) :
    ShortPeriod (wordAt s k i) D := by
  refine ⟨j-i, by omega, by omega, ?_⟩
  intro h fits
  have same := congrFun eq h
  change s (i+h.val) = s (i+(h.val+(j-i)))
  change s (i+h.val) = s (j+h.val) at same
  rwa [show i+(h.val+(j-i))=j+h.val by omega]

private theorem inject_block {s : DigitStream} {i j D k : ℕ}
    (rare : ¬ShortPeriod (wordAt s k i) D)
    (words : wordAt s k i = wordAt s k j) (block : i/(D+1) = j/(D+1)) : i=j := by
  have eq := congrArg (fun t => (D+1)*t) block
  have im := Nat.mod_add_div i (D+1)
  have jm := Nat.mod_add_div j (D+1)
  have irem := Nat.mod_lt i (by omega : 0<D+1)
  have jrem := Nat.mod_lt j (by omega : 0<D+1)
  change (D+1)*(i/(D+1)) = (D+1)*(j/(D+1)) at eq
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (rare (overlap h (by omega) words))
  · exact h
  · exact False.elim (rare (words ▸ (overlap h (by omega) words.symm)))

/-- Circular distance between decimal tails, with a radius of two k-digit bins. -/
def Near (x : ℝ) (k i j : ℕ) : Prop :=
  ∃ z : ℤ, |Int.fract ((10:ℝ)^j*x)-Int.fract ((10:ℝ)^i*x)-z| < 2/(10:ℝ)^k

private theorem candidate (x : ℝ) {k i j : ℕ} (hc : Near x k i j) :
    ∃ e ∈ Icc (-2:ℤ) 2, radixBlock 10 j k x =
      (radixBlock 10 i k x + e) % (10:ℤ)^k := by
  let R : ℤ := 10^k
  let a := Int.fract ((10:ℝ)^i*x)
  let b := Int.fract ((10:ℝ)^j*x)
  have pos : 0<(R:ℝ) := by dsimp [R]; positivity
  obtain ⟨z,hz⟩ := hc
  change |b-a-z| < 2/(10:ℝ)^k at hz
  have ids : (R:ℝ)=(10:ℝ)^k := by simp [R]
  rw [←ids,abs_lt] at hz
  have h₁ : -(2:ℝ)/(R:ℝ)<b-a-z := by simpa only [neg_div] using hz.1
  have left := (div_lt_iff₀ pos).mp h₁
  have right := (lt_div_iff₀ pos).mp hz.2
  let A := ⌊(R:ℝ)*a⌋
  let B := ⌊(R:ℝ)*b⌋
  have al : (A:ℝ) ≤ R*a := Int.floor_le _
  have ah : (R:ℝ)*a < A+1 := Int.lt_floor_add_one _
  have bl : (B:ℝ) ≤ R*b := Int.floor_le _
  have bh : (R:ℝ)*b < B+1 := Int.lt_floor_add_one _
  let e := B - A - R*z
  have er : (e:ℝ) = B-A-(R:ℝ)*z := by simp [e]
  have el : (-3:ℝ)<e := by rw [er]; linarith only [left,bh,al]
  have eh : (e:ℝ)<3 := by rw [er]; linarith only [right,bl,ah]
  have e1 : (-3:ℤ)<e := by exact_mod_cast el
  have e2 : e<(3:ℤ) := by exact_mod_cast eh
  have nonneg : 0≤B := Int.floor_nonneg.mpr (mul_nonneg pos.le (Int.fract_nonneg _))
  have upper : B<R := Int.floor_lt.mpr (by
    simpa only [mul_one] using (mul_lt_mul_of_pos_left (Int.fract_lt_one ((10:ℝ)^j*x)) pos))
  refine ⟨e,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [radixBlock_eq_floor_fract,radixBlock_eq_floor_fract]
  change ⌊(10:ℝ)^k*b⌋ = (⌊(10:ℝ)^k*a⌋ + e) % R
  rw [←ids]
  change B = (A+e)%R
  have eq : A+e=B+R*(-z) := by dsimp [e]; ring
  rw [eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt nonneg upper]

/-- For each anchor, all neighbors with no period <= D occupy at most
five residue buckets and pack with spacing at least D+1 inside each. -/
theorem aperiodic_neighbors_bound (x : ℝ) (hx : 0≤x) (k D i N : ℕ) :
    let s := realDigitStream x
    let S := (range N).filter fun j => Near x k i j ∧ ¬ShortPeriod (wordAt s k j) D
    S.card ≤ 5*(N/(D+1)+1) := by
  classical
  let s := realDigitStream x
  let S := (range N).filter fun j => Near x k i j ∧ ¬ShortPeriod (wordAt s k j) D
  let bins := (Icc (-2:ℤ) 2).image (fun e => (radixBlock 10 i k x+e)%(10:ℤ)^k)
  let blocks := range (N/(D+1)+1)
  let f (j : ℕ) := (radixBlock 10 j k x,j/(D+1))
  have inside (j : ℕ) (hj : j∈S) : f j ∈ bins ×ˢ blocks := by
    obtain ⟨hN,hc,_⟩ := mem_filter.mp hj
    obtain ⟨e,he,eq⟩ := candidate x hc
    exact mem_product.mpr ⟨mem_image.mpr ⟨e,he,eq.symm⟩,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hN).le))⟩
  have inj : Set.InjOn f (S:Set ℕ) := by
    intro i hi j _ eq
    have lab : radixBlock 10 i k x = radixBlock 10 j k x := congrArg Prod.fst eq
    have same : wordValue (wordAt s k i) = wordValue (wordAt s k j) := by
      exact_mod_cast ((wordValue_digits x hx i k).trans (lab.trans (wordValue_digits x hx j k).symm))
    exact inject_block (mem_filter.mp hi).2.2 (wordValue_injective k same) (congrArg Prod.snd eq)
  have bound := card_le_card_of_injOn f inside inj
  have bnd : bins.card ≤ 5 := (card_image_le).trans (by decide)
  change S.card ≤ _
  exact bound.trans (by simpa [blocks] using
    Nat.mul_le_mul_right blocks.card bnd)

private theorem near_symm {x : ℝ} {k i j : ℕ} (h : Near x k i j) : Near x k j i := by
  obtain ⟨z,hz⟩ := h
  refine ⟨-z, ?_⟩
  rw [Int.cast_neg]
  have eq (a b c : ℝ) : a-b-(-c) = -(b-a-c) := by ring
  rwa [eq, abs_neg]

/-- After removing pairs for which both starts read a word with period
at most D, the entire remainder is bounded uniformly in the real number. -/
theorem aperiodic_pairs_bound (x : ℝ) (hx : 0≤x) (k D N : ℕ) :
    let s := realDigitStream x
    let P := fun i => ShortPeriod (wordAt s k i) D
    let R := (range N ×ˢ range N).filter (fun p : ℕ × ℕ =>
      Near x k p.1 p.2 ∧ ¬(P p.1 ∧ P p.2))
    R.card ≤ 10*N*(N/(D+1)+1) := by
  classical
  let s := realDigitStream x
  let P := fun i => ShortPeriod (wordAt s k i) D
  let neighbors := fun i => (range N).filter (fun j => Near x k i j ∧ ¬P j)
  let row := fun i => (neighbors i).image (Prod.mk i)
  let right := (range N).biUnion row
  let R := (range N ×ˢ range N).filter (fun p : ℕ × ℕ => Near x k p.1 p.2 ∧ ¬(P p.1 ∧ P p.2))
  have rd : right.card ≤ N*(5*(N/(D+1)+1)) := by
    simpa only [right, card_range] using card_biUnion_le_card_mul (range N) row
      (5*(N/(D+1)+1)) (fun i _ => (card_image_le).trans (aperiodic_neighbors_bound x hx k D i N))
  have memRight {i j : ℕ} (hi : i∈range N) (hj : j∈range N) (h : Near x k i j)
      (hp : ¬P j) : (i,j) ∈ right :=
    mem_biUnion.mpr ⟨i,hi, mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,h,hp⟩,rfl⟩⟩
  have cover : R ⊆ right ∪ right.image Prod.swap := by
    rintro ⟨i,j⟩ h
    obtain ⟨hij,close,bad⟩ := mem_filter.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    by_cases hP : P j
    · have ni : ¬P i := fun hh => bad ⟨hh,hP⟩
      exact mem_union_right _ (mem_image.mpr ⟨(j,i),memRight hj hi (near_symm close) ni,rfl⟩)
    · exact mem_union_left _ (memRight hi hj close hP)
  change R.card ≤ _
  calc
    R.card ≤ (right ∪ right.image Prod.swap).card := card_le_card cover
    _ ≤ right.card + (right.image Prod.swap).card := card_union_le _ _
    _ ≤ N*(5*(N/(D+1)+1))+N*(5*(N/(D+1)+1)) := Nat.add_le_add rd (card_image_le.trans rd)
    _ = _ := by ring

/-- A rectangle of starting positions reading one identical word contributes
its entire squared cardinality to the true short-arc count. -/
theorem single_word_pairs (x : ℝ) (k N : ℕ) (S : Finset ℕ) (sub : S ⊆ range N)
    (same : ∀ i∈S, ∀ j∈S, radixBlock 10 i k x = radixBlock 10 j k x) :
    S.card^2 ≤ ((range N ×ˢ range N).filter (fun p : ℕ × ℕ => Near x k p.1 p.2)).card := by
  classical
  have incl : S×ˢ S ⊆ ((range N ×ˢ range N).filter (fun p : ℕ × ℕ => Near x k p.1 p.2)) := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    refine mem_filter.mpr ⟨mem_product.mpr ⟨sub hi,sub hj⟩,0,?_⟩
    have eq := same i hi j hj
    rw [radixBlock_eq_floor_fract,radixBlock_eq_floor_fract] at eq
    let a := Int.fract ((10:ℝ)^i*x)
    let b := Int.fract ((10:ℝ)^j*x)
    let R := (10:ℝ)^k
    change ⌊R*a⌋=⌊R*b⌋ at eq
    have al := Int.floor_le (R*a)
    have ah := Int.lt_floor_add_one (R*a)
    have bl := Int.floor_le (R*b)
    have bh := Int.lt_floor_add_one (R*b)
    rw [eq] at al ah
    have rp : 0<R := by dsimp [R]; positivity
    change |b-a-(0:ℤ)| < 2/R
    rw [Int.cast_zero,sub_zero,abs_lt]
    constructor
    · rw [←neg_div,div_lt_iff₀ rp]; linarith only [ah,bl]
    · rw [lt_div_iff₀ rp]; linarith only [bh,al]
  simpa [Finset.card_product,pow_two] using card_le_card incl

end
end DecimalBlocks.PellCollisionInverse
