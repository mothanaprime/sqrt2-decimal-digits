import Mathlib.Tactic

namespace DecimalBlocks.OrderedDigitHits

/-- Count edges satisfying a predicate among the first n adjacent comparisons. -/
def tally (p : ℕ → Prop) [DecidablePred p] : ℕ → ℕ
  | 0 => 0
  | n + 1 => tally p n + if p n then 1 else 0

/-- Keeping track of the two endpoint ranks avoids any assumption on their distribution. -/
theorem change_balance {b : ℕ} (x : ℕ → Fin b) (n : ℕ) :
    tally (fun i => x i ≠ x (i+1)) n + (x 0).val ≤
      b * tally (fun i => (x (i+1)).val < (x i).val) n + (x n).val := by
  have step (a z : Fin b) :
      (if a ≠ z then 1 else 0 : ℕ) + a.val ≤
        b * (if z.val < a.val then 1 else 0) + z.val := by
    by_cases h : a = z
    · subst z
      simp
    · rw [if_pos h]
      split_ifs with hd
      · simp only [Nat.mul_one]
        have := a.isLt
        omega
      · simp only [Nat.mul_zero, Nat.zero_add]
        have hne : a.val ≠ z.val := fun hh => h (Fin.ext hh)
        omega
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally, Nat.mul_add]
    have h := step (x n) (x (n+1))
    omega

/-- No descents of the ranks past some position is equivalent to an eventual constant rank.
    The ranks may be a noninjective grouping of the real digits. -/
theorem eventually_no_descent_iff {b : ℕ} (x : ℕ → Fin b) :
    (∃ K, ∀ i ≥ K, (x i).val ≤ (x (i+1)).val) ↔
    (∃ K, ∀ i ≥ K, x i = x K) := by
  constructor
  · rintro ⟨K, hK⟩
    have hm : Monotone (fun j : ℕ => (x (K+j)).val) := by
      apply monotone_nat_of_le_succ
      intro n
      simpa [Nat.add_assoc] using hK (K+n) (by omega)
    let S : Set (Fin b) := {v | ∃ j : ℕ, x (K+j) = v}
    obtain ⟨s, hmem, hs⟩ := Set.exists_max_image S Fin.val (Set.toFinite S)
      ⟨x (K+0), 0, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    refine ⟨K+j, fun i hi => Fin.ext ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show K ≤ i by omega)
    exact le_antisymm (by simpa [← hj] using hs (x (K+t)) ⟨t, rfl⟩)
      (hm (by omega : j ≤ t))
  · rintro ⟨K, hK⟩
    exact ⟨K, fun i hi => by rw [hK i hi, hK (i+1) (by omega)]⟩

end DecimalBlocks.OrderedDigitHits
