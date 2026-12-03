import Mathlib.Tactic

/-! Integer carry overflow and the small-digit premium on pairs. -/

namespace DecimalBlocks.EvenBaseSmallDigitPremium

open Finset

/-- v counts eligible strict pairs and u the strictly higher class among them.
The two deltas record exceptional carries, including the initial endpoint. -/
theorem carry_overflow (b g z v u prev next row δprev δnext : ℤ)
    (hb : 0 ≤ b) (hδp : 0 ≤ δprev) (hδn : 0 ≤ δnext) (hv : 0 ≤ v)
    (subset : v = 0 → u = 0)
    (rec : b*(prev-2) = row-2*g+(next-2))
    (hp : 2-δprev ≤ prev) (hn : 2-δnext ≤ next) (hrow : 2*g*v+2*z*u ≤ row) :
    2*g*max (v-1) 0 + 2*z*u - δnext - b*δprev ≤ b*(prev-2) := by
  by_cases hz : v = 0
  · have hu := subset hz
    subst v
    subst u
    have hh := mul_le_mul_of_nonneg_left hp hb
    norm_num at *
    linarith
  · have hv' : 0 ≤ v-1 := by omega
    rw [max_eq_left hv']
    nlinarith [mul_nonneg hb hδp]

/-- The ordered pairs in I × I already contribute both cross terms of the
premium, even if the full prefix also counts many pairs outside this square. -/
theorem prefix_premium {α : Type*} [DecidableEq α] (I : Finset α) (E : Finset (α × α))
    (box : I ×ˢ I ⊆ E) (digit small : α → ℝ) (dpos : ∀ x, 0 ≤ digit x)
    (spos : ∀ x, 0 ≤ small x) (rate : ℝ) (nonneg : 0 ≤ rate) :
    2*rate*(∑ i ∈ I, small i)*(∑ j ∈ I, digit j) ≤
      ∑ p ∈ E, ((digit p.1 + rate*small p.1)*(digit p.2 + rate*small p.2)
                    - digit p.1*digit p.2) := by
  let cross (p : α × α) := rate*small p.1*digit p.2 + rate*digit p.1*small p.2
  have boxsum : (∑ p ∈ I ×ˢ I, cross p) =
      2*rate*(∑ i ∈ I, small i)*(∑ j ∈ I, digit j) := by
    simp only [cross, sum_product, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  rw [← boxsum]
  calc
    ∑ p ∈ I ×ˢ I, cross p ≤ ∑ p ∈ E, cross p :=
      sum_le_sum_of_subset_of_nonneg box (fun p _ _ =>
        add_nonneg (mul_nonneg (mul_nonneg nonneg (spos _)) (dpos _))
          (mul_nonneg (mul_nonneg nonneg (dpos _)) (spos _)))
    _ ≤ _ := by
      apply sum_le_sum
      intro p _
      dsimp [cross]
      nlinarith [mul_nonneg (sq_nonneg rate) (mul_nonneg (spos p.1) (spos p.2))]

/-- A clean even-base carry row has odd strict product sum. It contains two
odd digits in at least one of its strict pairs. -/
theorem odd_product_witness {α : Type*} [DecidableEq α] (I : Finset α) (a b : α → ℕ)
    (h : (∑ i ∈ I, a i * b i) % 2 = 1) :
    ∃ i ∈ I, a i % 2 = 1 ∧ b i % 2 = 1 := by
  induction I using Finset.induction_on with
  | empty => simp at h
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi] at h
    by_cases hp : (a i * b i) % 2 = 1
    · rw [Nat.mul_mod] at hp
      have ha : a i % 2 = 1 := by
        by_contra h'
        have hz : a i % 2 = 0 := by omega
        simp [hz] at hp
      have hb : b i % 2 = 1 := by
        by_contra h'
        have hz : b i % 2 = 0 := by omega
        simp [hz] at hp
      exact ⟨i, mem_insert_self _ _, ha, hb⟩
    · have hr : (∑ j ∈ I, a j * b j) % 2 = 1 := by omega
      obtain ⟨j, hj, ha, hb⟩ := ih hr
      exact ⟨j, mem_insert_of_mem hj, ha, hb⟩

end DecimalBlocks.EvenBaseSmallDigitPremium
