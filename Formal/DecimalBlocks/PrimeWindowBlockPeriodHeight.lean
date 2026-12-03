import DecimalBlocks.PrimeWindowRampFactors
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowBlockPeriodHeight

open Finset

/-- The ordinary period from two rows retains a large factor in the gcd
of their labels, even when the two rows have different sources. -/
theorem two_label_period {p c d t u : ℕ}
    (first : p ∣ c*(10^t-1)) (second : p ∣ d*(10^u-1)) :
    p ∣ (c*d)*(10^(t.gcd u)-1) := by
  rw [← Nat.pow_sub_one_gcd_pow_sub_one, ← Nat.gcd_mul_left]
  apply Nat.dvd_gcd
  · obtain ⟨m, hm⟩ := first
    exact ⟨d*m, by linear_combination d*hm⟩
  · obtain ⟨m, hm⟩ := second
    exact ⟨c*m, by linear_combination c*hm⟩

/-- Positions in one k-bin differ by less than k. -/
theorem same_time_cell {k i j : ℕ} (hk : 0 < k) (eq : i/k=j/k) : j < i + k := by
  have hi := Nat.div_add_mod i k
  have hj := Nat.div_add_mod j k
  have hr := Nat.mod_lt j hk
  rw [← eq] at hj
  omega

/-- Rows in a source block are pairs (offset,label). Each tag occurs
at most once per time cell, including the last incomplete cell. -/
theorem block_count (rows : Finset (ℕ × ℕ)) (labels : Finset ℕ) {W k : ℕ}
    (hk : 0 < k) (inside : ∀ x ∈ rows, x.1 < W ∧ x.2 ∈ labels)
    (gap : ∀ x ∈ rows, ∀ y ∈ rows, x.2 = y.2 → x.1 < y.1 → x.1+k ≤ y.1) :
    rows.card ≤ (W/k+1)*labels.card := by
  let f (x : ℕ × ℕ) := (x.1/k,x.2)
  let cells := (Finset.range (W/k+1)).product labels
  have lands : ∀ x ∈ rows, f x ∈ cells := by
    intro x hx
    have h := inside x hx
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,h.2⟩
    dsimp [f]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right h.1.le)
  have inj : (rows : Set _).InjOn f := by
    intro x hx y hy same
    have pairEq : (x.1/k,x.2) = (y.1/k,y.2) := same
    have eq : x.1/k = y.1/k := Prod.mk.inj pairEq |>.1
    have labelEq : x.2 = y.2 := Prod.mk.inj pairEq |>.2
    apply Prod.ext _ labelEq
    rcases lt_trichotomy x.1 y.1 with h | h | h
    · have bound := gap x hx y hy labelEq h
      have near := same_time_cell hk eq
      omega
    · exact h
    · have bound := gap y hy x hx labelEq.symm h
      have near := same_time_cell hk eq.symm
      omega
  simpa [cells] using Finset.card_le_card_of_injOn f lands inj

/-- Summing over blocks preserves the product of the label and time bounds. -/
theorem sum_block_count {ι : Type*} (blocks : Finset ι)
    (rows : ι → Finset (ℕ × ℕ)) (labels : ι → Finset ℕ) {D W k : ℕ}
    (hk : 0 < k) (cap : ∀ j ∈ blocks, (labels j).card ≤ D)
    (inside : ∀ j ∈ blocks, ∀ x ∈ rows j, x.1 < W ∧ x.2 ∈ labels j)
    (gap : ∀ j ∈ blocks, ∀ x ∈ rows j, ∀ y ∈ rows j,
      x.2=y.2 → x.1<y.1 → x.1+k ≤ y.1) :
    ∑ j ∈ blocks, (rows j).card ≤ blocks.card*((W/k+1)*D) := by
  calc
    _ ≤ ∑ _j ∈ blocks, (W/k+1)*D := by
      apply Finset.sum_le_sum
      intro j hj
      exact (block_count (rows j) (labels j) hk (inside j hj) (gap j hj)).trans
        (Nat.mul_le_mul_left _ (cap j hj))
    _ = _ := by simp

end DecimalBlocks.PrimeWindowBlockPeriodHeight
