import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

namespace DecimalBlocks.IntervalSumCover

open scoped BigOperators

/-- Each interval length occurs once for every choice of all the other
coordinates of the ordered tuple. -/
theorem ordered_tuple_total_length {ι : Type*} [Fintype ι]
    (lengths : ι → ℕ) (k : ℕ) :
    (∑ u : Fin (k+1) → ι, ∑ j, lengths (u j)) =
      (k+1) * Fintype.card ι ^ k * (∑ i, lengths i) := by
  classical
  have coord (j : Fin (k+1)) :
      (∑ u : Fin (k+1) → ι, lengths (u j)) =
        Fintype.card ι ^ k * (∑ i, lengths i) := by
    let split := Fin.insertNthEquiv (fun _ : Fin (k+1) => ι) j
    calc
      _ = ∑ p : ι × (Fin k → ι), lengths p.1 := by
        exact Fintype.sum_equiv split.symm _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp [Finset.mul_sum, Fintype.card_fun]
  rw [Finset.sum_comm]
  simp [coord, Nat.mul_assoc]

/-- The inclusive integer interval obtained by adding one interval from
each coordinate. The width is the difference between the last and first
integer, so a singleton has width zero. -/
def sumInterval {ι : Type*} {m : ℕ} (left : ι → ℤ) (width : ι → ℕ) (u : Fin m → ι) :
    Finset ℤ :=
  let a := ∑ j, left (u j)
  Finset.Icc a (a + ((∑ j, width (u j) : ℕ) : ℤ))

theorem card_sumInterval {ι : Type*} {m : ℕ}
    (left : ι → ℤ) (width : ι → ℕ) (u : Fin m → ι) :
    (sumInterval left width u).card = (∑ j, width (u j)) + 1 := by
  unfold sumInterval
  rw [Int.card_Icc]
  have cancel (a : ℤ) (s : ℕ) : a + (s : ℤ) + 1 - a = ((s+1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [cancel, Int.toNat_natCast]

/-- The union of all ordered sum intervals may overlap. Its cardinality
is at most the sum of all component lengths with their multiplicities. -/
theorem card_sumInterval_union_le {ι : Type*} [Fintype ι]
    (left : ι → ℤ) (width : ι → ℕ) (k : ℕ) :
    (Finset.univ.biUnion (sumInterval (m := k+1) left width)).card ≤
      (k+1) * Fintype.card ι ^ k * (∑ i, (width i + 1)) := by
  classical
  calc
    _ ≤ ∑ u : Fin (k+1) → ι, (sumInterval left width u).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ u : Fin (k+1) → ι, ∑ j, (width (u j) + 1) := by
      apply Finset.sum_le_sum
      intro u _
      rw [card_sumInterval, Finset.sum_add_distrib]
      simp
    _ = _ := ordered_tuple_total_length (fun i => width i + 1) k

end DecimalBlocks.IntervalSumCover
