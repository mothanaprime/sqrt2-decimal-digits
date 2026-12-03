import DecimalBlocks.RealDigits
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

namespace DecimalBlocks.AdjacentSums

open Finset

/-- Number of starting positions below N whose consecutive digit sum differs
from 2. Digit positions start at zero immediately after the decimal point. -/
noncomputable def exceptions (x : ℝ) (N : ℕ) : ℕ :=
  ((range N).filter (fun j => decimalDigit x j + decimalDigit x (j+1) ≠ 2)).card

/-- Two consecutive sums of 2 prevent a carry into the first position when
adding x to 10x. The first three digits are 020, 111, or 202. -/
theorem digit_of_two_sums (x : ℝ) (hx : 0 ≤ x) (n : ℕ)
    (now : decimalDigit x n + decimalDigit x (n+1) = 2)
    (next : decimalDigit x (n+1) + decimalDigit x (n+2) = 2) :
    decimalDigit (11*x) n = 2 := by
  have step (j : ℕ) : decimalPrefix x (j+1) = 10*decimalPrefix x j + decimalDigit x j := by
    have h := decimalPrefix_succ_div x j
    unfold decimalDigit
    omega
  have s0 := step n
  have s1 := step (n+1)
  have s2 := step (n+2)
  have s3 := step (n+3)
  change decimalPrefix x (n+2) = _ at s1
  change decimalPrefix x (n+3) = _ at s2
  change decimalPrefix x (n+4) = _ at s3
  let u := 1000*decimalDigit x n + 100*decimalDigit x (n+1) +
    10*decimalDigit x (n+2) + decimalDigit x (n+3)
  have hlast : decimalDigit x (n+3) < 10 := Nat.mod_lt _ (by decide)
  have repr : decimalPrefix x (n+4) = 10000*decimalPrefix x n + u := by dsimp [u]; omega
  have bound : u < 10000 := by dsimp [u]; omega
  have win : decimalWindow x n = u := by
    simp [decimalWindow,repr,Nat.mod_eq_of_lt bound]
  have intervals : 200 ≤ u ∧ u ≤ 209 ∨ 1110 ≤ u ∧ u ≤1119 ∨ 2020 ≤ u ∧ u ≤ 2029 := by
    dsimp [u]
    omega
  have arith (v : ℕ) (hv : 200 ≤ v ∧ v ≤ 209 ∨ 1110 ≤ v ∧ v ≤ 1119 ∨ 2020 ≤ v ∧ v ≤ 2029) :
      11*v/1000 = (11*(v+1)-1)/1000 ∧ 11*v/1000%10 = 2 := by
    rcases hv with ⟨lo,hi⟩|⟨lo,hi⟩|⟨lo,hi⟩ <;> interval_cases v <;> decide
  obtain ⟨h1,h2⟩ := arith u intervals
  exact decimalWindow_forces_digit x hx n 11 2 (by decide) (by simpa only [win] using h1)
    (by simpa only [win] using h2)

/-- Count the two possible starting positions covered by each defective
adjacent sum. The last look-ahead is included in exceptions x (N+1). -/
theorem count_transfer (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    ((range N).filter (fun j => decimalDigit (11*x) j ≠ 2)).card
      ≤ 2*exceptions x (N+1) := by
  classical
  let E := (range (N+1)).filter (fun j => decimalDigit x j + decimalDigit x (j+1) ≠ 2)
  let D := (range N).filter (fun j => decimalDigit (11*x) j ≠ 2)
  have cover : D ⊆ E ∪ E.image (fun j => j-1) := by
    intro j hj
    obtain ⟨lt,defect⟩ := mem_filter.mp (show j∈D from hj)
    have jlt := mem_range.mp lt
    by_cases now : decimalDigit x j + decimalDigit x (j+1) = 2
    · have badnext : decimalDigit x (j+1) + decimalDigit x (j+2) ≠ 2 :=
        fun he => defect (digit_of_two_sums x hx j now he)
      apply mem_union_right
      apply mem_image.mpr
      exact ⟨j+1,mem_filter.mpr ⟨mem_range.mpr (by omega),badnext⟩,by omega⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),now⟩)
  have cnt := (card_le_card cover).trans (card_union_le _ _)
  have small : (E.image (fun j => j-1)).card ≤ E.card := card_image_le
  change D.card ≤ 2*E.card
  omega

end DecimalBlocks.AdjacentSums
