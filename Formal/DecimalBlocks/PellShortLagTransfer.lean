import DecimalBlocks.PellCollisionTransfer
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic

namespace DecimalBlocks.PellShortLagTransfer

open Finset

/-- Ordered same-cell pairs, including the diagonal. -/
def pairs {α : Type*} [DecidableEq α] (s : Finset ℕ) (cell : ℕ → α) :
    Finset (ℕ × ℕ) := (s ×ˢ s).filter (fun p => cell p.1 = cell p.2)

private theorem card_pairs {α : Type*} [DecidableEq α] {s : Finset ℕ} (cell : ℕ → α)
    (W : Finset α) (h : ∀ i ∈ s, cell i ∈ W) :
    (pairs s cell).card = ∑ w ∈ W, ((s.filter (fun i => cell i = w)).card)^2 := by
  have maps : ∀ p ∈ pairs s cell, cell p.1 ∈ W := fun p hp =>
    h _ (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro w _
  have eq : (pairs s cell).filter (fun p => cell p.1 = w) =
       (s.filter (fun i => cell i = w)) ×ˢ (s.filter (fun i => cell i = w)) := by
    ext p
    simp only [pairs, mem_filter, mem_product]
    aesop
  rw [eq, card_product, pow_two]

/-- Splitting times into any finite partition costs at most its number of parts
in the same-cell energy. Both sides count concrete ordered pairs. -/
theorem partition_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset ℕ) (cell : ℕ → α) (part : ℕ → β) (B : Finset β)
    (hb : ∀ i ∈ s, part i ∈ B) :
    (pairs s cell).card ≤ B.card * (pairs s (fun i => (cell i, part i))).card := by
  classical
  let W := s.image cell
  have hw : ∀ i ∈ s, cell i ∈ W := fun _ hi => mem_image_of_mem _ hi
  rw [card_pairs cell W hw, card_pairs _ (W ×ˢ B) (fun i hi => mem_product.mpr ⟨hw i hi,hb i hi⟩),
    sum_product, mul_sum]
  apply sum_le_sum
  intro w _
  let F := s.filter (fun i => cell i = w)
  have fib := card_eq_sum_card_fiberwise (s := F) (t := B) (f := part)
      (fun i hi => hb i (mem_filter.mp hi).1)
  change F.card^2 ≤ _
  rw [fib]
  have cs : (∑ b ∈ B, (F.filter (fun i => part i = b)).card)^2 ≤
        B.card * ∑ b ∈ B, (F.filter (fun i => part i = b)).card^2 := sq_sum_le_card_mul_sum_sq
  simpa only [F, filter_filter, Prod.mk.injEq] using cs

private theorem lag_lt {i j H : ℕ} (hH : 0 < H) (h : i / H = j / H) : i < j+H := by
  have hlow := Nat.mul_div_le j H
  have hup := Nat.lt_mul_div_succ i hH
  rw [h, Nat.mul_add, Nat.mul_one] at hup
  omega

/-- Consecutive time blocks give an actual short-lag bound on any finite
space labeling. The last time block may be shorter. -/
theorem short_lag_pairs {α : Type*} [DecidableEq α] (N H : ℕ) (hH : 0 < H)
    (cell : ℕ → α) :
    (pairs (range N) cell).card ≤ (N ⌈/⌉ H) *
      (((range N) ×ˢ (range N)).filter (fun p =>
        cell p.1 = cell p.2 ∧ p.1 < p.2 + H ∧ p.2 < p.1 + H)).card := by
  have cover : N ≤ H*(N ⌈/⌉ H) := (ceilDiv_le_iff_le_mul hH).mp le_rfl
  have hb (i : ℕ) (hi : i ∈ range N) : i / H ∈ range (N ⌈/⌉ H) := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hH).mpr
    simpa only [Nat.mul_comm] using (mem_range.mp hi).trans_le cover
  have h := partition_pairs (range N) cell (fun i => i / H) (range (N ⌈/⌉ H)) hb
  rw [card_range] at h
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro p hp
  obtain ⟨mem, same⟩ := mem_filter.mp hp
  obtain ⟨v, b⟩ := Prod.mk.inj same
  exact mem_filter.mpr ⟨mem, v, lag_lt hH b, lag_lt hH b.symm⟩

/-- Decimal bins of the actual orbit, of width 10^(-k). -/
theorem short_lag_decimal_pairs (x : ℝ) (k N H : ℕ) (hH : 0 < H) :
    (pairs (range N) (fun i => radixBlock 10 i k x)).card ≤ (N ⌈/⌉ H) *
      (((range N) ×ˢ (range N)).filter (fun p =>
        radixBlock 10 p.1 k x = radixBlock 10 p.2 k x ∧
          p.1 < p.2 + H ∧ p.2 < p.1 + H)).card :=
  short_lag_pairs N H hH _

/-- Splitting the short pairs by positive lag counts both orientations once. -/
theorem short_pairs_by_lag {α : Type*} [DecidableEq α] (N H : ℕ) (hH : 0 < H)
    (cell : ℕ → α) :
    (((range N) ×ˢ (range N)).filter (fun p =>
        cell p.1 = cell p.2 ∧ p.1 < p.2 + H ∧ p.2 < p.1 + H)).card =
      N + 2*∑ d ∈ Ico 1 H, ((range (N-d)).filter (fun i => cell i = cell (i+d))).card := by
  classical
  let S := ((range N) ×ˢ (range N)).filter (fun p =>
    cell p.1 = cell p.2 ∧ p.1 < p.2 + H ∧ p.2 < p.1 + H)
  let lag := fun p : ℕ × ℕ => (p.2 - p.1) + (p.1 - p.2)
  let W := insert 0 (Ico 1 H)
  have memS (i j : ℕ) : (i,j) ∈ S ↔
      (i < N ∧ j < N) ∧ cell i = cell j ∧ i < j + H ∧ j < i + H := by simp [S]
  have maps : ∀ p ∈ S, lag p ∈ W := by
    rintro ⟨i,j⟩ hp
    obtain ⟨_, _, l, u⟩ := (memS _ _).mp hp
    simp only [W, lag, mem_insert, mem_Ico]
    omega
  change S.card = _
  rw [card_eq_sum_card_fiberwise maps]
  have neq : 0 ∉ Ico 1 H := by simp
  change ∑ d ∈ insert 0 (Ico 1 H), _ = _
  rw [sum_insert neq]
  have zero : S.filter (fun p => lag p = 0) = (range N).diag := by
    ext ⟨i,j⟩
    simp only [mem_filter, memS, lag, mem_diag, mem_range]
    by_cases e : i=j
    · subst j
      simp [hH]
    · omega
  rw [zero, diag_card, card_range]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  obtain ⟨d1, dH⟩ := mem_Ico.mp hd
  let A := (range (N-d)).filter (fun i => cell i = cell (i+d))
  let f := fun i : ℕ => (i,i+d)
  let g := fun i : ℕ => (i+d,i)
  have cover : S.filter (fun p => lag p=d) = A.image f ∪ A.image g := by
    ext ⟨i,j⟩
    simp only [mem_filter, memS, lag, mem_union, mem_image, A, mem_range, f, g, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨iN,jN⟩, eqc, _, _⟩, hd'⟩
      rcases le_total i j with l | l
      · have e : i+d=j := by omega
        exact Or.inl ⟨i, ⟨by omega, e ▸ eqc⟩, rfl, e⟩
      · have e : j+d=i := by omega
        exact Or.inr ⟨j, ⟨by omega, e ▸ eqc.symm⟩, e, rfl⟩
    · rintro (⟨u,⟨hu, ec⟩, rfl, rfl⟩ | ⟨u,⟨hu,ec⟩,rfl,rfl⟩)
      · exact ⟨⟨⟨by omega, by omega⟩, ec, by omega, by omega⟩, by omega⟩
      · exact ⟨⟨⟨by omega, by omega⟩, ec.symm, by omega, by omega⟩, by omega⟩
  have dis : Disjoint (A.image f) (A.image g) := by
    apply disjoint_left.mpr
    rintro p hp hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, e⟩ := mem_image.mp hq
    change (j+d,j) = (i,i+d) at e
    obtain ⟨el,er⟩ := Prod.mk.inj e
    omega
  have fi : Function.Injective f := fun _ _ h => (Prod.mk.inj h).1
  have gi : Function.Injective g := fun _ _ h => (Prod.mk.inj h).2
  rw [cover, card_union_of_disjoint dis, card_image_of_injective _ fi, card_image_of_injective _ gi]
  exact (two_mul A.card).symm

/-- Explicit positive-lag sum for the true decimal orbit after partitioning. -/
theorem decimal_pairs_from_lags (x : ℝ) (k N H : ℕ) (hH : 0 < H) :
    (pairs (range N) (fun i => radixBlock 10 i k x)).card ≤ (N ⌈/⌉ H) *
      (N + 2*∑ d ∈ Ico 1 H, ((range (N-d)).filter (fun i =>
        radixBlock 10 i k x = radixBlock 10 (i+d) k x)).card) := by
  rw [← short_pairs_by_lag N H hH (fun i => radixBlock 10 i k x)]
  exact short_lag_decimal_pairs x k N H hH

open scoped Classical
open PellCollisionTransfer

/-- A global radius-two decimal collision is controlled by actual returns of
the shorter lags at radius one. N and 10^k may be chosen independently. -/
theorem decimal_collision_count_from_lags (x : ℝ) (k N H : ℕ) (hH : 0 < H) :
    (((range N) ×ˢ (range N)).filter (fun p : ℕ × ℕ =>
      PellCollisionInverse.Near x k p.1 p.2)).card ≤
    5 * (N ⌈/⌉ H) * (N + 2 * ∑ d ∈ Ico 1 H, ((range (N-d)).filter (fun i =>
      ∃ z : ℤ, |(10:ℝ)^i * (10^d-1) * x - z| < 1/(10:ℝ)^k)).card) := by
  let B := 10^k
  have hB : 0 < B := by dsimp [B]; positivity
  let t := fun i : ℕ => (10:ℝ)^i*x
  let cell := fun i => phaseBin B 1 (t i)
  have spatial := arc_count_le_bin_energy (range N) B 1 hB (by decide) t
  have energy : (((range N) ×ˢ (range N)).filter (fun p : ℕ × ℕ =>
        PellCollisionInverse.Near x k p.1 p.2)).card ≤ 5 * (pairs (range N) cell).card := by
    simp only [decimal_near_iff_arc]
    change _ ≤ 5 * (((range N) ×ˢ (range N)).filter (fun p => cell p.1 = cell p.2)).card
    convert spatial using 3
    apply filter_congr
    intro p _
    exact eq_comm
  have temporal := short_lag_pairs N H hH cell
  rw [short_pairs_by_lag N H hH cell] at temporal
  have short (i d : ℕ) (eq : cell i = cell (i+d)) :
      ∃ z : ℤ, |(10:ℝ)^i * (10^d-1) * x - z| < 1/(10:ℝ)^k := by
    obtain ⟨z, hz⟩ := same_bin_arc hB eq
    refine ⟨z, ?_⟩
    have diff : t (i+d) - t i = (10:ℝ)^i * (10^d-1) * x := by
      dsimp [t]
      rw [pow_add]
      ring
    simpa only [Nat.cast_one,one_mul,diff,B,Nat.cast_pow,Nat.cast_ofNat] using hz
  rw [Nat.mul_assoc]
  refine energy.trans (Nat.mul_le_mul_left 5 (temporal.trans (Nat.mul_le_mul_left _ ?_)))
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro d _
  apply card_le_card
  intro i hi
  obtain ⟨mem, eq⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem, short i d eq⟩

end DecimalBlocks.PellShortLagTransfer
