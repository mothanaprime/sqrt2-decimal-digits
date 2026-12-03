import DecimalBlocks.PellCollisionInverse
import Mathlib.Data.ZMod.Basic

namespace DecimalBlocks.PellCollisionTransfer

open Finset
open scoped Classical
noncomputable section

private def pairs (S : Finset ℕ) (label : ℕ → ZMod B) (e : ZMod B) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun ij => label ij.2 = label ij.1 + e

private theorem shifted_le_diagonal {B : ℕ} [NeZero B] (S : Finset ℕ) (label : ℕ → ZMod B)
    (e : ZMod B) : (pairs S label e).card ≤ (pairs S label 0).card := by
  let f (b : ZMod B) := (S.filter fun i => label i = b).card
  have expand (s : ZMod B) : (pairs S label s).card = ∑ b : ZMod B, f b * f (b+s) := by
    rw [card_eq_sum_card_fiberwise (t := univ) (f := fun ij : ℕ × ℕ => label ij.1)
      (fun ij _ => mem_univ _)]
    apply sum_congr rfl
    intro b _
    have eq : (pairs S label s).filter (fun ij => label ij.1=b) =
        (S.filter fun i => label i=b) ×ˢ (S.filter fun i => label i=b+s) := by
      ext ⟨i,j⟩
      simp only [pairs,mem_filter,mem_product]
      aesop
    rw [eq,card_product]
  have cs := sum_mul_sq_le_sq_mul_sq (R:=ℕ) univ f (fun b => f (b+e))
  have translate : (∑ b : ZMod B, f (b+e)^2) = ∑ b : ZMod B, f b^2 :=
    Equiv.sum_comp (Equiv.addRight e) (fun b => f b^2)
  rw [translate] at cs
  rw [expand,expand]
  simp only [add_zero,←sq]
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by simpa only [sq] using cs)

/-- Strict circular distance of two real lifts, using integer translates. -/
def Arc (B : ℕ) (u v : ℝ) : Prop := ∃ z : ℤ, |v-u-z| < 2/(B:ℝ)

/-- Circular bin of the phase multiplied by m. -/
def phaseBin (B m : ℕ) (t : ℝ) : ZMod B := (⌊(B:ℝ)*((m:ℝ)*t)⌋ : ℤ)

private theorem label_shift {B m : ℕ} (hB : 0<B) (hm : 0<m) {u v : ℝ} (h : Arc B u v) :
    ∃ e ∈ Icc (-(2*m:ℤ)) (2*m), phaseBin B m v = phaseBin B m u + (e : ZMod B) := by
  obtain ⟨z,hz⟩ := h
  have pos : 0<(B:ℝ) := by exact_mod_cast hB
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  rw [abs_lt,←neg_div,div_lt_iff₀ pos,lt_div_iff₀ pos] at hz
  have lo := mul_lt_mul_of_pos_left hz.1 mp
  have hi := mul_lt_mul_of_pos_left hz.2 mp
  let A := ⌊(B:ℝ)*((m:ℝ)*u)⌋
  let D := ⌊(B:ℝ)*((m:ℝ)*v)⌋
  have al : (A:ℝ) ≤ B*((m:ℝ)*u) := Int.floor_le _
  have ah : (B:ℝ)*((m:ℝ)*u) < A+1 := Int.lt_floor_add_one _
  have dl : (D:ℝ) ≤ B*((m:ℝ)*v) := Int.floor_le _
  have dh : (B:ℝ)*((m:ℝ)*v) < D+1 := Int.lt_floor_add_one _
  let e := D-A-(B:ℤ)*m*z
  have eq : (e:ℝ) = (D:ℝ)-A-(B:ℝ)*m*z := by simp [e]
  have el : -(2*(m:ℝ))-1 < e := by rw [eq]; linarith only [lo,al,dh]
  have eh : (e:ℝ) < 2*(m:ℝ)+1 := by rw [eq]; linarith only [hi,ah,dl]
  have el' : -(2*(m:ℤ))-1 < e := by exact_mod_cast el
  have eh' : e < 2*(m:ℤ)+1 := by exact_mod_cast eh
  refine ⟨e,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  change (D:ZMod B) = (A:ZMod B)+(e:ZMod B)
  simp [e]

/-- Two points in the same bin lie at circle distance strictly below one bin width. -/
theorem same_bin_arc {B m : ℕ} (hB : 0<B) {u v : ℝ}
    (h : phaseBin B m u = phaseBin B m v) :
    ∃ z : ℤ, |(m:ℝ)*v - (m:ℝ)*u - z| < 1/(B:ℝ) := by
  let A := ⌊(B:ℝ)*((m:ℝ)*u)⌋
  let D := ⌊(B:ℝ)*((m:ℝ)*v)⌋
  change (A:ZMod B) = (D:ZMod B) at h
  obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub A D B).mp h
  have eq : (D:ℝ)-A=(B:ℝ)*z := by exact_mod_cast hz
  have al : (A:ℝ) ≤ B*((m:ℝ)*u) := Int.floor_le _
  have ah : (B:ℝ)*((m:ℝ)*u) < A+1 := Int.lt_floor_add_one _
  have dl : (D:ℝ) ≤ B*((m:ℝ)*v) := Int.floor_le _
  have dh : (B:ℝ)*((m:ℝ)*v) < D+1 := Int.lt_floor_add_one _
  have pos : 0<(B:ℝ) := by exact_mod_cast hB
  refine ⟨z,?_⟩
  rw [abs_lt,←neg_div,div_lt_iff₀ pos,lt_div_iff₀ pos]
  constructor <;> linarith only [al,ah,dl,dh,eq]

/-- Cover the original radius-two arc count by the diagonal energy of the
bins on the multiplied phases. -/
theorem arc_count_le_bin_energy (S : Finset ℕ) (B m : ℕ) (hB : 0<B) (hm : 0<m) (t : ℕ → ℝ) :
    ((S ×ˢ S).filter fun ij : ℕ × ℕ => Arc B (t ij.1) (t ij.2)).card ≤
    (4*m+1)*((S ×ˢ S).filter fun ij : ℕ × ℕ =>
      phaseBin B m (t ij.2) = phaseBin B m (t ij.1)).card := by
  letI : NeZero B := ⟨hB.ne'⟩
  let L := fun i => phaseBin B m (t i)
  let T := Icc (-(2*m:ℤ)) (2*m)
  have cover : ((S ×ˢ S).filter fun ij : ℕ × ℕ => Arc B (t ij.1) (t ij.2)) ⊆
      T.biUnion (fun e => pairs S L (e : ZMod B)) := by
    intro ij hij
    obtain ⟨hS,h⟩ := mem_filter.mp hij
    obtain ⟨e,he,eq⟩ := label_shift hB hm h
    exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨hS,eq⟩⟩
  have cardT : T.card = 4*m+1 := by
    simp only [T,Int.card_Icc]
    omega
  calc _ ≤ _ := card_le_card cover
       _ ≤ ∑ e ∈ T, (pairs S L (e : ZMod B)).card := card_biUnion_le
       _ ≤ ∑ _e ∈ T, (pairs S L 0).card := sum_le_sum fun e _ => shifted_le_diagonal S L _
       _ = (4*m+1)*(pairs S L 0).card := by simp [cardT]
       _ = _ := by simp [pairs, L]

/-- Multiplication by m transfers a collision bound for any finite list of
circle phases. Multiplicity is retained by counting ordered pairs of indices. -/
theorem arc_count_transfer (S : Finset ℕ) (B m : ℕ) (hB : 0<B) (hm : 0<m) (t : ℕ → ℝ) :
    ((S ×ˢ S).filter fun ij : ℕ × ℕ => Arc B (t ij.1) (t ij.2)).card ≤
    (4*m+1)*((S ×ˢ S).filter fun ij : ℕ × ℕ => Arc B ((m:ℝ)*t ij.1) ((m:ℝ)*t ij.2)).card := by
  refine (arc_count_le_bin_energy S B m hB hm t).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro ij hij
  obtain ⟨mem,h⟩ := mem_filter.mp hij
  obtain ⟨z,hz⟩ := same_bin_arc hB h.symm
  exact mem_filter.mpr ⟨mem, z, hz.trans (by gcongr; norm_num)⟩

theorem fract_arc_iff (B : ℕ) (u v : ℝ) :
    Arc B (Int.fract u) (Int.fract v) ↔ Arc B u v := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z+⌊v⌋-⌊u⌋,?_⟩
    simpa only [Int.fract,Int.cast_sub,Int.cast_add,show
      v-u-((z:ℝ)+⌊v⌋-⌊u⌋)=v-⌊v⌋-(u-⌊u⌋)-z by ring] using h
  · rintro ⟨z,h⟩
    refine ⟨z-⌊v⌋+⌊u⌋,?_⟩
    simpa only [Int.fract,Int.cast_sub,Int.cast_add,show
      v-⌊v⌋-(u-⌊u⌋)-((z:ℝ)-⌊v⌋+⌊u⌋)=v-u-z by ring] using h

/-- Real lifts and fractional parts define the same decimal collision predicate. -/
theorem decimal_near_iff_arc (y : ℝ) (k i j : ℕ) : PellCollisionInverse.Near y k i j ↔
    Arc (10^k) ((10:ℝ)^i*y) ((10:ℝ)^j*y) := by
  simpa only [PellCollisionInverse.Near, Arc, Nat.cast_pow, Nat.cast_ofNat] using
    fract_arc_iff (10^k) ((10:ℝ)^i*y) ((10:ℝ)^j*y)

/-- Transfer for the decimal orbit with exactly the existing radius and
strict endpoint convention. The number of sampled iterates can be arbitrary. -/
theorem decimal_count_transfer (x : ℝ) (N k m : ℕ) (hm : 0<m) :
    ((range N ×ˢ range N).filter fun ij : ℕ × ℕ =>
      PellCollisionInverse.Near x k ij.1 ij.2).card ≤
    (4*m+1)*((range N ×ˢ range N).filter fun ij : ℕ × ℕ =>
      PellCollisionInverse.Near ((m:ℝ)*x) k ij.1 ij.2).card := by
  simpa only [decimal_near_iff_arc,mul_left_comm (m:ℝ)] using
    arc_count_transfer (range N) (10^k) m (by positivity) hm (fun i => (10:ℝ)^i*x)

end
end DecimalBlocks.PellCollisionTransfer
