import DecimalBlocks.PellCollisionTransfer
import Mathlib.Combinatorics.Additive.Energy

namespace DecimalBlocks.ShortLagSampling

open Finset PellCollisionTransfer
open scoped Classical
noncomputable section

/-- Equal shifted times with endpoints in U and offsets in S. Both orientations and
all multiplicities of a prescribed difference are retained. -/
def sampled (U S : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] : ℕ :=
    (((U ×ˢ U) ×ˢ (S ×ˢ S)).filter (fun v =>
      v.1.1 + v.2.1 = v.1.2 + v.2.2 ∧ R v.1.1 v.1.2)).card

/-- Finite shift averaging for any space label and any prescribed additive offsets.
W contains the shifted times, so its size is local to the observation interval. -/
theorem sampled_bins {α : Type*} [DecidableEq α] (U S W : Finset ℕ) (label : ℕ → α)
    (cover : ∀ i ∈ U, ∀ a ∈ S, i+a ∈ W) :
    S.card^2 * ((U ×ˢ U).filter (fun v => label v.2 = label v.1)).card ≤
      W.card * sampled U S (fun i j => label j = label i) := by
  let labs := U.image label
  let bucket := fun b => U.filter (fun i => label i = b)
  let pairs := (U ×ˢ U).filter (fun v => label v.2 = label v.1)
  let quads := ((U ×ˢ U) ×ˢ (S ×ˢ S)).filter (fun v =>
      v.1.1 + v.2.1 = v.1.2 + v.2.2 ∧ label v.1.2 = label v.1.1)
  have ep : pairs.card = ∑ b ∈ labs, (bucket b).card^2 := by
    rw [card_eq_sum_card_fiberwise (s:=pairs) (t:=labs) (f:=fun v => label v.1)
      (fun v hv => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hv).1).1)]
    apply sum_congr rfl
    intro b _
    have e : pairs.filter (fun v => label v.1=b) = bucket b ×ˢ bucket b := by
      ext ⟨i,j⟩; simp [pairs,bucket]; aesop
    rw [e,card_product,sq]
  have eq : quads.card = ∑ b ∈ labs, addEnergy (bucket b) S := by
    rw [card_eq_sum_card_fiberwise (s:=quads) (t:=labs) (f:=fun v => label v.1.1)
      (fun v hv => mem_image_of_mem _ (mem_product.mp (mem_product.mp (mem_filter.mp hv).1).1).1)]
    apply sum_congr rfl
    intro b _
    unfold addEnergy
    congr 1
    ext ⟨⟨i,j⟩,a,c⟩
    simp [quads,bucket]
    aesop
  change S.card^2*pairs.card ≤ W.card*quads.card
  rw [ep, eq, mul_sum, mul_sum]
  apply sum_le_sum
  intro b _
  have inc : ((bucket b ×ˢ S).filter (fun v => v.1+v.2∈W)) = bucket b ×ˢ S := by
    apply filter_eq_self.mpr
    rintro ⟨i,a⟩ h
    obtain ⟨hi,ha⟩ := mem_product.mp h
    exact cover i (mem_filter.mp hi).1 a ha
  have cs := card_sq_le_card_mul_addEnergy (bucket b) S W
  rw [inc,card_product,mul_pow,mul_comm] at cs
  exact cs

/-- A radius-two arc count can be recovered from radius-one returns at
prescribed differences of offsets, with the true strict endpoints. -/
theorem sampled_arcs (U S W : Finset ℕ) (B : ℕ) (hB : 0<B) (t : ℕ → ℝ)
    (cover : ∀ i ∈ U, ∀ a ∈ S, i+a ∈ W) :
    S.card^2 * ((U ×ˢ U).filter (fun v => Arc B (t v.1) (t v.2))).card ≤
      5 * W.card * sampled U S (fun i j => ∃ z : ℤ, |t j-t i-z| < 1/(B:ℝ)) := by
  let label := fun i => phaseBin B 1 (t i)
  have sp := arc_count_le_bin_energy U B 1 hB (by decide) t
  have sm := sampled_bins U S W label cover
  have incl : sampled U S (fun i j => label j = label i) ≤
      sampled U S (fun i j => ∃ z : ℤ, |t j-t i-z| < 1/(B:ℝ)) := by
    apply card_le_card
    intro v hv
    obtain ⟨m, e, h⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨m,e,?_⟩
    simpa only [Nat.cast_one,one_mul] using same_bin_arc hB (show label v.1.1 = label v.1.2 from h.symm)
  have e := sm.trans (Nat.mul_le_mul_left _ incl)
  calc
    _ ≤ S.card^2*(5*((U ×ˢ U).filter (fun v => label v.2=label v.1)).card) :=
      Nat.mul_le_mul_left _ sp
    _ = 5*(S.card^2*((U ×ˢ U).filter (fun v => label v.2=label v.1)).card) := by ring
    _ ≤ _ := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 5 e

/-- On a whole prefix the contribution of all time differences below H is bounded
by the differences of any selected offsets in [0,H). The left radius is even
twice the radius of the returns counted on the right. -/
theorem short_lag_sampling (N H B : ℕ) (hH : 0<H) (hB : 0<B) (S : Finset ℕ)
    (hs : S ⊆ range H) (t : ℕ → ℝ) :
    S.card^2 * (((range N) ×ˢ (range N)).filter (fun v : ℕ × ℕ =>
      v.1 < v.2+H ∧ v.2 < v.1+H ∧ Arc B (t v.1) (t v.2))).card ≤
      30*H * sampled (range N) S (fun i j => ∃ z : ℤ, |t j-t i-z| < 1/(B:ℝ)) := by
  let U := range N
  let K := range (N+1)
  let I := fun b => U.filter (fun i => i/H=b ∨ i/H=b+1)
  let L := (U ×ˢ U).filter (fun v => v.1 < v.2+H ∧ v.2 < v.1+H ∧ Arc B (t v.1) (t v.2))
  let first := fun (v : ℕ × ℕ) => min (v.1/H) (v.2/H)
  let R := fun (i j : ℕ) => ∃ z : ℤ, |t j-t i-z| < 1/(B:ℝ)
  have divides {i j : ℕ} (h : i < j+H) : i/H ≤ j/H+1 := by
    have v : i/H ≤ (j+H)/H := Nat.div_le_div_right h.le
    simpa [Nat.add_div_right j hH] using v
  have loc : L.card ≤ ∑ b ∈ K, (((I b) ×ˢ (I b)).filter
        (fun v => Arc B (t v.1) (t v.2))).card := by
    have inside : ∀ v ∈ L, first v ∈ K := by
      rintro ⟨i,j⟩ h
      have iN := mem_range.mp (mem_product.mp (mem_filter.mp h).1).1
      have div := Nat.div_le_self i H
      have m := min_le_left (i/H) (j/H)
      exact mem_range.mpr (by dsimp [first]; omega)
    rw [card_eq_sum_card_fiberwise inside]
    apply sum_le_sum
    intro b _
    apply card_le_card
    rintro ⟨i,j⟩ h
    obtain ⟨⟨hi,hj⟩, l, u, near⟩ := (show
      (i ∈ U ∧ j ∈ U) ∧ i < j + H ∧ j < i + H ∧ Arc B (t i) (t j) from by
      simpa [L] using (mem_filter.mp h).1)
    have m : min (i/H) (j/H) = b := (mem_filter.mp h).2
    have a := divides l
    have c := divides u
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,
      mem_filter.mpr ⟨hj,?_⟩⟩,near⟩ <;> dsimp only <;> omega
  have per (b : ℕ) : S.card^2*(((I b) ×ˢ (I b)).filter
      (fun v => Arc B (t v.1) (t v.2))).card ≤ 15*H*sampled (I b) S R := by
    let W := Ico (H*b) (H*(b+3))
    have cover : ∀ i ∈ I b, ∀ a ∈ S, i+a ∈ W := by
      intro i hi a ha
      obtain ⟨_,h⟩ := mem_filter.mp hi
      have low := Nat.mul_div_le i H
      have up := Nat.lt_mul_div_succ i hH
      have ar := mem_range.mp (hs ha)
      apply mem_Ico.mpr
      rcases h with h|h <;> rw [h] at low up <;> simp only [Nat.mul_add,Nat.mul_one] at * <;> omega
    have width : W.card = 3*H := by simp [W,Nat.mul_add,Nat.mul_comm H 3]
    convert sampled_arcs (I b) S W B hB t cover using 1
    rw [width]; ring
  let Q := ((U ×ˢ U) ×ˢ (S ×ˢ S)).filter (fun v => v.1.1+v.2.1=v.1.2+v.2.2 ∧ R v.1.1 v.1.2)
  have twice : ∑ b ∈ K, sampled (I b) S R ≤ 2 * sampled U S R := by
    have per' (b : ℕ) : sampled (I b) S R ≤
        (Q.filter (fun v => v.1.1/H=b ∨ v.1.1/H=b+1)).card := by
      apply card_le_card
      rintro ⟨⟨i,j⟩,a,c⟩ h
      obtain ⟨m,h1,h2⟩ := mem_filter.mp h
      obtain ⟨ij,ac⟩ := mem_product.mp m
      obtain ⟨hi,hj⟩ := mem_product.mp ij
      obtain ⟨ui,bi⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨ui,(mem_filter.mp hj).1⟩,ac⟩,h1,h2⟩,bi⟩
    calc
      _ ≤ _ := sum_le_sum (fun b _ => per' b)
      _ = ∑ v ∈ Q, (K.filter (fun b => v.1.1/H=b ∨ v.1.1/H=b+1)).card := by
        simp only [card_filter]; rw [sum_comm]
      _ ≤ ∑ _v ∈ Q, 2 := by
        apply sum_le_sum
        intro v _
        have incl : K.filter (fun b => v.1.1/H=b ∨ v.1.1/H=b+1) ⊆
            {v.1.1/H, v.1.1/H-1} := by
          intro b hb
          rcases (mem_filter.mp hb).2 with h|h
          · simp [h]
          · simp [h]
        exact (card_le_card incl).trans (card_le_two ..)
      _ = _ := by simp [sampled,Q,Nat.mul_comm]
  change S.card^2*L.card ≤ 30*H*sampled U S R
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ loc
    _ = _ := mul_sum ..
    _ ≤ _ := sum_le_sum (fun b _ => per b)
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left (15*H) twice
    _ = _ := by ring

/-- Expanding the shifted-time quadruples gives the actual return count for
every offset difference, including the multiplicity of repeated differences. -/
theorem sampled_eq_lag_sum (N : ℕ) (S : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (sym : ∀ i j, R i j → R j i) :
    sampled (range N) S R = ∑ a ∈ S, ∑ b ∈ S,
      let d := max (a-b) (b-a)
      ((range (N-d)).filter (fun i => R i (i+d))).card := by
  let U := range N
  let Q := ((U ×ˢ U) ×ˢ (S ×ˢ S)).filter (fun v => v.1.1+v.2.1=v.1.2+v.2.2 ∧ R v.1.1 v.1.2)
  let E := fun a b => (U ×ˢ U).filter (fun v => v.1+a=v.2+b ∧ R v.1 v.2)
  have exp : Q.card = ∑ ab ∈ S ×ˢ S, (E ab.1 ab.2).card := by
    rw [card_eq_sum_card_fiberwise (s:=Q) (t:=S ×ˢ S) (f:=Prod.snd)
      (fun v h => (mem_product.mp (mem_filter.mp h).1).2)]
    apply sum_congr rfl
    rintro ⟨a,b⟩ hab
    have eq : Q.filter (fun v => v.2=(a,b)) = E a b ×ˢ {(a,b)} := by
      have ⟨ha,hb⟩ := mem_product.mp hab
      ext ⟨⟨i,j⟩,s,t⟩
      simp [Q,E]
      aesop
    rw [eq,card_product,card_singleton,mul_one]
  have low {a b : ℕ} (ord : a≤b) :
      (E a b).card = ((range (N-(b-a))).filter (fun i => R i (i+(b-a)))).card := by
    let F := (range (N-(b-a))).filter (fun i => R i (i+(b-a)))
    let f := fun i : ℕ => (i+(b-a),i)
    have eq : E a b = F.image f := by
      ext ⟨i,j⟩
      simp only [E,F,U,f,mem_filter,mem_product,mem_range,mem_image,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨iN,jN⟩,add,h⟩
        have same : j + (b-a) = i := by omega
        exact ⟨j, ⟨by omega, same ▸ sym i j h⟩,same,rfl⟩
      · rintro ⟨u,⟨less,h⟩,rfl,rfl⟩
        exact ⟨⟨by omega,by omega⟩,by omega,sym _ _ h⟩
    rw [eq,card_image_of_injective _ (show Function.Injective f from fun _ _ h => congrArg Prod.snd h)]
  have swap (a b : ℕ) : (E a b).card = (E b a).card := by
    apply card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨i,j⟩
    simp only [E,mem_filter,mem_product,Equiv.prodComm_apply,Prod.swap_prod_mk]
    exact ⟨fun h => ⟨⟨h.1.2,h.1.1⟩,h.2.1.symm,sym _ _ h.2.2⟩,
      fun h => ⟨⟨h.1.2,h.1.1⟩,h.2.1.symm,sym _ _ h.2.2⟩⟩
  change Q.card = _
  rw [exp,sum_product]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rcases le_total a b with hab|hba
  · rw [show max (a-b) (b-a) = b-a by omega]
    exact low hab
  · rw [show max (a-b) (b-a) = a-b by omega,swap]
    exact low hba

end
end DecimalBlocks.ShortLagSampling
