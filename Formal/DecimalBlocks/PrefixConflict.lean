import Mathlib.Tactic

namespace DecimalBlocks.PrefixConflict

/-- A lower-bounded integer cost difference cannot keep dropping. -/
theorem stable_difference (b : ℕ → ℤ) (lower : BddBelow (Set.range b))
    (step : ∀ n, b (n+1) ≤ b n) :
    ∃ n, ∀ m ≥ n, b m = b n := by
  have h : sInf (Set.range b) ∈ Set.range b :=
    Int.csInf_mem (Set.range_nonempty b) lower
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun m hm => le_antisymm ((antitone_nat_of_succ_le step) hm) ?_⟩
  rw [hn]
  exact csInf_le lower (Set.mem_range_self m)

/-- On replacing a left-limit path by its canonical right path, equality
of the cost gap propagates conditional optimality. -/
theorem right_step (l r l' r' fee : ℤ)
    (left : l' = l + fee) (stable : r' - l' = r - l) :
    r' = r + fee := by omega

/-- If the right side is cheaper, an exact left hit is also a right hit. -/
theorem preserve_hit (g l r : ℤ) (low : g ≤ r) (better : r ≤ l)
    (hit : l = g) : r = g := by omega

/-- A simultaneous optimum at the two ends of a rising then flat pair
is optimal at its middle cut. -/
theorem middle_hit (g cost₀ cost₁ : ℕ) (first : cost₀ = g)
    (step : cost₁ ≤ cost₀ + 1) (lower : g + 1 ≤ cost₁) :
    cost₁ = g + 1 := by omega

/-- On a plateau of the minimum cost, a candidate optimal at its last
cut is optimal throughout. -/
theorem plateau {G L : ℕ → ℕ} (mono : Monotone L)
    (lower : ∀ n, G n ≤ L n) {i j : ℕ} (le : i ≤ j)
    (flat : G i = G j) (last : L j = G j) : L i = G i := by
  have := mono le
  have := lower i
  omega

/-- A uniform finite bound on cumulative misses forces eventual exactness. -/
theorem eventually_exact (hits : ℕ → Bool) (miss : ℕ → ℤ)
    (step : ∀ n, miss (n+1) = miss n + if hits n then 0 else 1)
    (bound : ∃ C, ∀ n, miss n ≤ C) :
    ∃ n, ∀ m ≥ n, hits m = true := by
  obtain ⟨C, hc⟩ := bound
  have hl : BddBelow (Set.range (fun n => -miss n)) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact neg_le_neg (hc n)
  have hs : ∀ n, -miss (n+1) ≤ -miss n := by
    intro n
    rw [step]
    split <;> omega
  obtain ⟨n, hn⟩ := stable_difference _ hl hs
  refine ⟨n, fun m hm => ?_⟩
  have h₁ : -miss m = -miss n := hn m hm
  have h₂ : -miss (m+1) = -miss n := hn (m+1) (by omega)
  rw [step] at h₂
  split at h₂
  · assumption
  · omega

end DecimalBlocks.PrefixConflict
