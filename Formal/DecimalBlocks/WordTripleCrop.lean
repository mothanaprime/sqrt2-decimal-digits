import DecimalBlocks.WordLibrarySums
import Mathlib.Data.Finset.Prod

namespace DecimalBlocks.WordTripleCrop

open Finset

/-- Throw away the low part of size B and retain a digit block modulo D. -/
def crop (D B a : ℤ) : ℤ := (a / B) % D

private theorem divided_congruence {D B R a z : ℤ} (Bpos : 0<B) (fac : B*D ∣ R)
    (h : a ≡ z [ZMOD R]) : (a/B) ≡ (z/B) [ZMOD D] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp (h.of_dvd fac)
  rw [mul_assoc] at hk
  rw [hk,Int.add_mul_ediv_left _ _ Bpos.ne']
  exact Int.modEq_iff_add_fac.mpr ⟨k,rfl⟩

/-- Cropping two summands in an exact long modular sum produces one of two
short residues. B removes the suffix and R may include an arbitrary prefix. -/
theorem crop_two_labels {D B R a b z : ℤ} (Bpos : 0<B) (fac : B*D ∣ R)
    (h : a+b ≡ z [ZMOD R]) :
    (crop D B a + crop D B b ≡ crop D B z [ZMOD D]) ∨
    (crop D B a + crop D B b + 1 ≡ crop D B z [ZMOD D]) := by
  have ha := Int.emod_add_ediv a B
  have hb := Int.emod_add_ediv b B
  have dec : a+b = a%B+b%B+B*(a/B+b/B) := by linarith [ha,hb]
  let c := (a%B+b%B)/B
  have cc : c=0 ∨ c=1 := by
    have a0 := Int.emod_nonneg a Bpos.ne'
    have b0 := Int.emod_nonneg b Bpos.ne'
    have a1 := Int.emod_lt_of_pos a Bpos
    have b1 := Int.emod_lt_of_pos b Bpos
    have lo : 0 ≤ c := Int.ediv_nonneg (by omega) Bpos.le
    have hi : c < 2 := (Int.ediv_lt_iff_lt_mul Bpos).mpr (by omega)
    omega
  have all : (a+b)/B = a/B+b/B+c := by
    rw [dec, Int.add_mul_ediv_left _ _ Bpos.ne']; dsimp [c]; abel
  have hq := divided_congruence Bpos fac h
  rw [all] at hq
  have H := hq.trans (Int.mod_modEq (z/B) D).symm
  have left := (Int.mod_modEq (a/B) D).add (Int.mod_modEq (b/B) D)
  rcases cc with h0|h1
  · exact Or.inl (left.trans (by simpa [h0,crop] using H))
  · exact Or.inr ((left.add_right 1).trans (by simpa [h1,crop] using H))

/-- Decimal windows fit the product-modulus hypothesis at each middle cut. -/
theorem decimal_crop {n h t : ℕ} (ht : t≤h) {a b z : ℤ}
    (hit : a+b ≡ z [ZMOD (10:ℤ)^(n+h)]) :
    (crop (10^n) (10^(h-t)) a + crop (10^n) (10^(h-t)) b ≡
      crop (10^n) (10^(h-t)) z [ZMOD (10:ℤ)^n]) ∨
    (crop (10^n) (10^(h-t)) a + crop (10^n) (10^(h-t)) b + 1 ≡
      crop (10^n) (10^(h-t)) z [ZMOD (10:ℤ)^n]) := by
  apply crop_two_labels (by positivity) _ hit
  refine ⟨(10:ℤ)^t,?_⟩
  rw [←pow_add,←pow_add]
  congr 1; omega

private theorem floor_div_pos (x : ℝ) (B : ℤ) (Bpos : 0<B) :
    ⌊x⌋/B = ⌊x/(B:ℝ)⌋ := by
  have rem := Int.emod_add_ediv ⌊x⌋ B
  have rmin := Int.emod_nonneg ⌊x⌋ Bpos.ne'
  have rmax := Int.emod_lt_of_pos ⌊x⌋ Bpos
  have lo : (⌊x⌋/B)*B ≤ ⌊x⌋ := by nlinarith
  have hi : ⌊x⌋+1 ≤ (⌊x⌋/B+1)*B := by nlinarith
  have lo' : ((⌊x⌋/B:ℤ):ℝ)*(B:ℝ) ≤ (⌊x⌋:ℝ) := by exact_mod_cast lo
  have hi' : (⌊x⌋:ℝ)+1 ≤ (((⌊x⌋/B:ℤ):ℝ)+1)*(B:ℝ) := by exact_mod_cast hi
  have bp : (0:ℝ)<B := by exact_mod_cast Bpos
  symm
  apply Int.floor_eq_iff.mpr
  exact ⟨(le_div_iff₀ bp).mpr (lo'.trans (Int.floor_le _)),
    (div_lt_iff₀ bp).mpr ((Int.lt_floor_add_one _).trans_le hi')⟩

private theorem word_prefix (x : ℝ) (n i : ℕ) :
    WordLibrarySums.cell x n i ≡ ⌊(10:ℝ)^(i+n)*x⌋ [ZMOD (10:ℤ)^n] := by
  rw [WordLibrarySums.cell_eq_block, radixBlock, Int.modEq_iff_dvd]
  exact ⟨⌊(10:ℝ)^i*x⌋, by push_cast; ring⟩

/-- Cropping an actual length n+h window at offset t returns the actual
length-n residue at the shifted position, also for negative reals. -/
theorem crop_window (x : ℝ) (n h i t : ℕ) (ht : t≤h) :
    crop (10^n) (10^(h-t)) (WordLibrarySums.cell x (n+h) i) ≡
    WordLibrarySums.cell x n (i+t) [ZMOD (10:ℤ)^n] := by
  have fac : (10:ℤ)^(h-t)*10^n ∣ 10^(n+h) := by
    refine ⟨10^t,?_⟩
    rw [←pow_add,←pow_add]; congr 1; omega
  have bp : (0:ℤ) < 10^(h-t) := by positivity
  have middle := divided_congruence bp fac (word_prefix x (n+h) i)
  rw [floor_div_pos _ _ bp] at middle
  have scale : (10:ℝ)^(i+(n+h))*x / (((10:ℤ)^(h-t):ℤ):ℝ) = (10:ℝ)^(i+t+n)*x := by
    push_cast
    apply (div_eq_iff (by positivity : (10:ℝ)^(h-t) ≠ 0)).mpr
    rw [show i+(n+h)=(i+t+n)+(h-t) by omega, pow_add]
    ring
  rw [scale] at middle
  exact (Int.mod_modEq _ _).trans (middle.trans (word_prefix x n (i+t)).symm)

/-- The two exact residues lie less than two short grid units from the actual
orbit phase; the phase is not rounded down before the distance is measured. -/
theorem crop_arc {q z D B : ℤ} (bp : 0<B)
    (lab : q ≡ crop D B z [ZMOD D] ∨ q+1 ≡ crop D B z [ZMOD D]) :
    ∃ k : ℤ, |(q:ℝ)+D*k-(z:ℝ)/B|<2 := by
  have floor_eq : ⌊(z:ℝ)/(B:ℝ)⌋ = z/B := by
    simpa using (floor_div_pos (z:ℝ) B bp).symm
  have lo := Int.floor_le ((z:ℝ)/B)
  have hi := Int.lt_floor_add_one ((z:ℝ)/B)
  rw [floor_eq] at lo hi
  rcases lab with h|h
  · obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp (h.trans (Int.mod_modEq _ _))
    have hk' : ((z/B:ℤ):ℝ) = q+(D:ℝ)*k := by exact_mod_cast hk
    exact ⟨k, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp (h.trans (Int.mod_modEq _ _))
    have hk' : ((z/B:ℤ):ℝ) = (q:ℝ)+1+(D:ℝ)*k := by exact_mod_cast hk
    exact ⟨k, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

open WordLibrarySums

theorem actual_two_labels {x : ℝ} {n h i j t : ℕ} {z : ℤ} (ht : t≤h)
    (hit : cell x (n+h) i + cell x (n+h) j ≡ z [ZMOD (10:ℤ)^(n+h)]) :
    let v := crop (10^n) (10^(h-t)) z
    let s := cell x n (i+t) + cell x n (j+t)
    (s ≡ v [ZMOD (10:ℤ)^n]) ∨ (s+1 ≡ v [ZMOD (10:ℤ)^n]) := by
  have e := ((crop_window x n h i t ht).add (crop_window x n h j t ht)).symm
  rcases decimal_crop ht hit with lo|hi
  · exact Or.inl (e.trans lo)
  · exact Or.inr ((e.add_right 1).trans hi)

/-- A row and a selected crop center determine an input. A given input fixes
the center up to the one lost carry, and fixes its row at each center. -/
theorem crop_incidence_bound {ι τ U G : Type*}
    [DecidableEq ι] [DecidableEq τ] [DecidableEq U] [DecidableEq G] [Add G] [One G]
    (rows : Finset ι) (times : Finset τ) (inputs : Finset U)
    (center : τ → G) (entry : ι → τ → U) (sumVal : U → G)
    (distinct : (times : Set τ).InjOn center)
    (inRows : ∀ t ∈ times, (rows : Set ι).InjOn (fun i => entry i t))
    (lies : ∀ i ∈ rows, ∀ t ∈ times, entry i t ∈ inputs)
    (two : ∀ i ∈ rows, ∀ t ∈ times, center t = sumVal (entry i t) ∨
      center t = sumVal (entry i t)+1) :
    rows.card * times.card ≤ 2*inputs.card := by
  classical
  let f (p : ι×τ) := entry p.1 p.2
  let tag (p : ι×τ) : Bool := decide (center p.2 = sumVal (f p))
  let code (p : ι×τ) := (f p, tag p)
  have incl (p : ι×τ) (hp : p ∈ rows.product times) :
      code p ∈ inputs.product (univ : Finset Bool) :=
    Finset.mem_product.mpr ⟨lies p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2, mem_univ _⟩
  have card := Finset.card_le_card_of_injOn code incl (by
    rintro ⟨i,t⟩ ha ⟨j,u⟩ hb he
    obtain ⟨hi,ht⟩ := mem_product.mp ha
    obtain ⟨hj,hu⟩ := mem_product.mp hb
    have ef : entry i t = entry j u := congrArg Prod.fst he
    have ec : decide (center t = sumVal (entry i t)) =
        decide (center u = sumVal (entry j u)) := congrArg Prod.snd he
    have same : center t=center u := by
      rw [← ef] at ec
      rcases two i hi t ht with a|a <;> rcases two j hj u hu with b|b <;>
        rw [← ef] at b <;> rw [a,b] at ec ⊢ <;> simp_all
    have tu : t=u := distinct ht hu same
    subst u
    have ij := inRows t ht hi hj ef
    exact Prod.ext ij rfl)
  simpa [mul_comm] using card

/-- The finite product bound for one actual long modular target. The
assumption called cap is supplied by the separate orbit-incidence estimate. -/
theorem one_long_target {x : ℝ} {n h : ℕ} {z : ℤ}
    (rows times : Finset ℕ) (partner : ℕ → ℕ)
    (inputs : Finset (ZMod (10^n) × ZMod (10^n))) (P : ℕ)
    (cap : inputs.card ≤ 2*P) (timeBound : ∀ t ∈ times, t≤h)
    (distinct : (times : Set ℕ).InjOn (fun t =>
      ((crop (10^n) (10^(h-t)) z : ℤ) : ZMod (10^n))))
    (prefixDistinct : ∀ t ∈ times, (rows : Set ℕ).InjOn (fun i =>
      ((cell x n (i+t) : ℤ) : ZMod (10^n))))
    (hit : ∀ i ∈ rows, cell x (n+h) (partner i) + cell x (n+h) i ≡ z
      [ZMOD (10:ℤ)^(n+h)])
    (cover : ∀ i ∈ rows, ∀ t ∈ times, ((cell x n (partner i+t) : ZMod (10^n)), (cell x n (i+t) : ZMod (10^n))) ∈ inputs) :
    rows.card * times.card ≤ 4*P := by
  let entry (i t : ℕ) : ZMod (10^n) × ZMod (10^n) :=
    (cell x n (partner i+t),cell x n (i+t))
  let center (t : ℕ) : ZMod (10^n) := crop (10^n) (10^(h-t)) z
  have within (t : ℕ) (ht : t ∈ times) : (rows : Set ℕ).InjOn (fun i => entry i t) := by
    intro i hi j hj same
    exact prefixDistinct t ht hi hj (congrArg Prod.snd same)
  have two (i : ℕ) (hi : i ∈ rows) (t : ℕ) (ht : t ∈ times) :
      center t = (entry i t).1+(entry i t).2 ∨ center t = (entry i t).1+(entry i t).2+1 := by
    rcases actual_two_labels (timeBound t ht) (hit i hi) with a|b
    · left
      apply Eq.symm
      change (cell x n (partner i+t):ZMod (10^n)) + (cell x n (i+t):ZMod (10^n)) = _
      rw [← Int.cast_add]
      exact (ZMod.intCast_eq_intCast_iff _ _ (10^n)).mpr (by simpa using a)
    · right
      apply Eq.symm
      change (cell x n (partner i+t):ZMod (10^n)) + (cell x n (i+t):ZMod (10^n)) + 1 = _
      rw [← Int.cast_add, ← Int.cast_one (R := ZMod (10^n)), ← Int.cast_add]
      exact (ZMod.intCast_eq_intCast_iff _ _ (10^n)).mpr (by simpa using b)
  have card := crop_incidence_bound rows times inputs center entry (fun p => p.1+p.2)
    distinct within cover two
  omega

end DecimalBlocks.WordTripleCrop
