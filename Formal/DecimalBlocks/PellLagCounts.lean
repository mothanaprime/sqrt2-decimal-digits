import Mathlib.Tactic
import DecimalBlocks.RealDigits

namespace DecimalBlocks.PellLagCounts

open scoped Classical

/-- Circle distance from an integer is strictly less than the radius. -/
def Near (u r : ℝ) : Prop := ∃ m : ℤ, |u - m| < r

/-- A starting position whose next w digits are neither all zeros nor all nines
has circle distance at least 10^(-w) from the integers. -/
theorem mixed_block_away (x : ℝ) (n w : ℕ)
    (lo : 1 ≤ radixBlock 10 n w x) (hi : radixBlock 10 n w x < (10 : ℤ)^w-1) :
    ¬ Near (10^n*x) (1/10^w) := by
  rw [radixBlock_eq_floor_fract] at lo hi
  norm_num only [Nat.cast_ofNat] at lo hi
  let u := (10:ℝ)^n*x
  change 1 ≤ ⌊(10:ℝ)^w * Int.fract u⌋ at lo
  have mulLo : (1:ℝ) ≤ (10:ℝ)^w * Int.fract u :=
    (show (1:ℝ) ≤ (⌊(10:ℝ)^w * Int.fract u⌋ : ℤ) by exact_mod_cast lo).trans
      (Int.floor_le _)
  have top : ⌊(10:ℝ)^w * Int.fract u⌋ + 1 ≤ (10:ℤ)^w-1 := by
    change ⌊(10:ℝ)^w * Int.fract u⌋ < (10:ℤ)^w-1 at hi
    omega
  have topR : (⌊(10:ℝ)^w * Int.fract u⌋ : ℤ) + (1:ℝ) ≤ (10:ℝ)^w-1 := by
    exact_mod_cast top
  have mulHi := (Int.lt_floor_add_one ((10:ℝ)^w * Int.fract u)).trans_le topR
  have pos : 0 < (10:ℝ)^w := by positivity
  rintro ⟨m, hm⟩
  change |u-m| < 1/10^w at hm
  rw [abs_lt] at hm
  have e : Int.fract u = u - (⌊u⌋ : ℤ) := rfl
  rw [e] at mulLo mulHi
  rcases le_or_gt m ⌊u⌋ with h | h
  · have h' : (m:ℝ) ≤ (⌊u⌋ : ℤ) := by exact_mod_cast h
    have b := (lt_div_iff₀ pos).mp hm.2
    nlinarith only [b, mulLo, mul_le_mul_of_nonneg_left h' pos.le]
  · have h' : (⌊u⌋ : ℤ) + (1:ℝ) ≤ m := by
      exact_mod_cast (show ⌊u⌋ + 1 ≤ m by omega)
    have b := (div_lt_iff₀ pos).mp (show (-1:ℝ)/10^w < u-m by simpa only [neg_div] using hm.1)
    nlinarith only [b, mulHi, mul_le_mul_of_nonneg_left h' pos.le]

/-- A row containing two consecutive shifts lies near a decimal fixed point.
Every member of this row then yields a near-integer return of 9*x. -/
theorem lock_center {x z r : ℝ} {i j : ℕ}
    (a : Near (10^i*x-z) r) (b : Near (10^(i+1)*x-z) r)
    (c : Near (10^j*x-z) r) : Near (10^j*(9*x)) (20*r) := by
  obtain ⟨m, hm⟩ := a
  obtain ⟨n, hn⟩ := b
  obtain ⟨p, hp⟩ := c
  refine ⟨9*p+n-10*m, ?_⟩
  rw [abs_lt] at hm hn hp ⊢
  push_cast
  rw [pow_succ] at hn
  constructor <;> linarith [hm.1,hm.2,hn.1,hn.2,hp.1,hp.2]

/-- The extra endpoint allows odd-length orbit prefixes. -/
theorem consecutive_of_dense {N : ℕ} {s : Finset ℕ} (h : s ⊆ Finset.range N)
    (hd : N+1 < 2*s.card) : ∃ i ∈ s, i+1 ∈ s := by
  classical
  by_contra! hn
  let t := s.image Nat.succ
  have hc : t.card = s.card := Finset.card_image_of_injective _ Nat.succ_injective
  have dis : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro j hj ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact hn i hi hj
  have sub : s ∪ t ⊆ Finset.range (N+1) := by
    intro j hj
    rcases Finset.mem_union.mp hj with left | right
    · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (h left); omega)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp right
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (h hi); omega)
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, hc, Finset.card_range] at bound
  omega

/-- Any single arc row is either half-sized or entirely made up of
near-integer returns for 9*x. -/
theorem row_bound {N : ℕ} (x z r : ℝ) (s : Finset ℕ) (h : s ⊆ Finset.range N)
    (hs : ∀ i ∈ s, Near (10^i*x-z) r) :
    2*s.card ≤ N+1 ∨ s.card ≤
      ((Finset.range N).filter (fun i => Near (10^i*(9*x)) (20*r))).card := by
  classical
  by_cases small : 2*s.card ≤ N+1
  · exact Or.inl small
  right
  obtain ⟨i, hi, hi'⟩ := consecutive_of_dense h (by omega)
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨h hj, lock_center (hs i hi) (hs (i+1) hi') (hs j hj)⟩

/-- Row summation transfers the bound at one fixed multiple of x to the
ordered pair count. The sum includes the diagonal and both orientations. -/
theorem pairs_bound (N : ℕ) (x r : ℝ) :
    (∑ i ∈ Finset.range N, ((Finset.range N).filter
      (fun j => Near (10^j*x-10^i*x) r)).card) ≤
    N * max ((N+1)/2) (((Finset.range N).filter
      (fun i => Near (10^i*(9*x)) (20*r))).card) := by
  classical
  calc
    _ ≤ ∑ _i ∈ Finset.range N, max ((N+1)/2) (((Finset.range N).filter
          (fun j => Near (10^j*(9*x)) (20*r))).card) := by
      apply Finset.sum_le_sum
      intro i hi
      let s := (Finset.range N).filter (fun j => Near (10^j*x-10^i*x) r)
      have h : s ⊆ Finset.range N := Finset.filter_subset _ _
      have hs (j) (hj : j ∈ s) : Near (10^j*x-10^i*x) r :=
        (Finset.mem_filter.mp hj).2
      change s.card ≤ _
      rcases row_bound x (10^i*x) r s h hs with small | large
      · exact (show s.card ≤ (N+1)/2 by omega).trans (le_max_left _ _)
      · exact large.trans (le_max_right _ _)
    _ = _ := by simp

end DecimalBlocks.PellLagCounts
