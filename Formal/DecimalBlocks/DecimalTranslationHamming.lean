import Mathlib.Tactic

namespace DecimalBlocks.DecimalTranslationHamming

/-- One ordinary base-b column of addition, including both digit bounds. -/
def Column (b a z d i o : ℕ) : Prop :=
  a < b ∧ z < b ∧ d < b ∧ i ≤ 1 ∧ o ≤ 1 ∧ a + d + i = z + b * o

/-- An unchanged column has one of the two endpoint digits, and fixes both
its incoming and its outgoing carry. -/
theorem equal_iff_endpoint {b a z d i o : ℕ} (h : Column b a z d i o) :
    a = z ↔ (d = 0 ∧ i = 0 ∧ o = 0) ∨ (d + 1 = b ∧ i = 1 ∧ o = 1) := by
  rcases h with ⟨_, _, hd, hi, ho, heq⟩
  have ci : i = 0 ∨ i = 1 := by omega
  have co : o = 0 ∨ o = 1 := by omega
  rcases ci with rfl | rfl <;> rcases co with rfl | rfl <;> simp_all <;> omega

/-- When 0 < d+i < b, either outgoing carry can be realized with unequal digits. -/
theorem both_carries_when_changed {b d i o : ℕ} (hd : d < b) (hi : i ≤ 1)
    (hpos : 0 < d + i) (hlt : d + i < b) (ho : o ≤ 1) :
    ∃ a z, Column b a z d i o ∧ a ≠ z := by
  have co : o = 0 ∨ o = 1 := by omega
  rcases co with rfl | rfl
  · refine ⟨0, d + i, ?_⟩
    simp [Column, hd, hi, hlt, Nat.ne_of_lt hpos]
    omega
  · refine ⟨b - (d + i), 0, ?_⟩
    simp [Column, hd, hi]
    omega

/-- Consecutive opposite endpoints, read from low to high, cannot both
preserve the source digit. The intermediate carry is shared. -/
theorem opposite_adjacent_force_change {b a₀ z₀ d₀ a₁ z₁ d₁ i m o : ℕ}
    (hb : 2 ≤ b) (h₀ : Column b a₀ z₀ d₀ i m) (h₁ : Column b a₁ z₁ d₁ m o)
    (hop : (d₀ = 0 ∧ d₁ + 1 = b) ∨ (d₀ + 1 = b ∧ d₁ = 0)) :
    a₀ ≠ z₀ ∨ a₁ ≠ z₁ := by
  by_contra! he
  have hlow := (equal_iff_endpoint h₀).mp he.1
  have hhigh := (equal_iff_endpoint h₁).mp he.2
  omega

/-- Value of a word supplied least significant digit first. -/
def wordValue (b L : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, a j * b^j

/-- The intermediate carries cancel on a finite word. Only its initial carry
and the carry discarded modulo b^L remain. -/
theorem columns_value (b : ℕ) (a z d c : ℕ → ℕ) (L : ℕ) :
    (∀ j < L, Column b (a j) (z j) (d j) (c j) (c (j+1))) →
    wordValue b L a + wordValue b L d + c 0 = wordValue b L z + b^L * c L := by
  induction L with
  | zero => intro _; simp [wordValue]
  | succ L ih =>
    intro hs
    have hp := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    obtain ⟨_, _, _, _, _, hc⟩ := hs L (Nat.lt_succ_self L)
    have scaled := congrArg (fun n : ℕ => n * b^L) hc
    dsimp only at scaled
    simp only [wordValue, Finset.sum_range_succ, pow_succ] at hp ⊢
    nlinarith only [hp, scaled]

/-- Six allowed decimal digits, none of them 7. -/
def alphabet : Finset (Fin 10) := {0, 1, 4, 6, 8, 9}

def difference (a z : Fin 10) : ℤ := (z.val : ℤ) - (a.val : ℤ)

/-- A given source and a signed difference determine the target uniquely. -/
def sources (d : ℤ) : Finset (Fin 10) :=
  alphabet.filter fun a => ∃ z ∈ alphabet, difference a z = d

theorem alphabet_size_and_avoidance : alphabet.card = 6 ∧ 7 ∉ alphabet := by decide

theorem represents_every_difference (d : ℤ) (hlo : -9 ≤ d) (hhi : d ≤ 9) :
    ∃ a ∈ alphabet, ∃ z ∈ alphabet, difference a z = d := by
  interval_cases d <;> decide

theorem two_distinct_sources (d : ℤ) (hlo : -5 ≤ d) (hhi : d ≤ 5) :
    2 ≤ (sources d).card := by
  interval_cases d <;> decide

theorem represents_without_nine (d : ℤ) (hlo : -8 ≤ d) (hhi : d ≤ 8) :
    ∃ a ∈ alphabet, ∃ z ∈ alphabet, a ≠ 9 ∧ z ≠ 9 ∧ difference a z = d := by
  interval_cases d <;> decide

/-- Every decimal column admits a replacement in the six-letter alphabet
with both carries and its equality/mismatch status preserved. -/
theorem replace_column {a z d i o : ℕ} (h : Column 10 a z d i o) :
    ∃ u ∈ alphabet, ∃ v ∈ alphabet,
      Column 10 u.val v.val d i o ∧ (u = v ↔ a = z) := by
  obtain ⟨ha, hz, hd, hi, ho, hsum⟩ := h
  obtain ⟨u, hu, v, hv, hdiff⟩ :=
    represents_every_difference ((z : ℤ) - (a : ℤ)) (by omega) (by omega)
  unfold difference at hdiff
  refine ⟨u, hu, v, hv, ⟨u.isLt, v.isLt, hd, hi, ho, by omega⟩, ?_⟩
  constructor
  · rintro rfl
    omega
  · intro he
    apply Fin.ext
    omega

theorem nonnegative_difference_counts :
    (List.range 10).map (fun d => (sources (d : ℤ)).card) = [6,2,2,2,2,2,1,1,2,1] := by
  decide

end DecimalBlocks.DecimalTranslationHamming
