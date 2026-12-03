import Mathlib.Tactic

/-! Hamming loss when a run of identical reports permits at most one
disagreement about the hidden digit. The first coordinate counts changed
report columns. The second counts changes of the hidden 7 indicator. -/

namespace DecimalBlocks.EightObserverEdits

def cost (w : List (ℕ × ℕ)) : ℕ := (w.map Prod.fst).sum
def loss (w : List (ℕ × ℕ)) : ℕ := (w.map Prod.snd).sum

/-- An equal-report run followed by a possible erroneous column. -/
inductive Runs : List (ℕ × ℕ) → Prop
  | last (r) (zero : cost r = 0) (one : loss r ≤ 1) : Runs r
  | step (r w) (a : ℕ) (zero : cost r = 0) (one : loss r ≤ 1)
      (bit : a ≤ 1) (rest : Runs w) : Runs (r ++ (1,a) :: w)

theorem robust {w} (h : Runs w) : loss w ≤ 2 * cost w + 1 := by
  induction h with
  | last r hz ho => omega
  | step r w a hz ho ha _ ih =>
    simp only [loss, cost, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons] at *
    omega

/-- In a common report class, after choosing any two different possible
masks, there cannot be a third. -/
theorem two_masks {ι : Type*} {f g h : ι → Bool}
    (fg : ∀ i j, f i ≠ g i → f j ≠ g j → i = j)
    (fh : ∀ i j, f i ≠ h i → f j ≠ h j → i = j)
    (gh : ∀ i j, g i ≠ h i → g j ≠ h j → i = j)
    (ne : f ≠ g) : h = f ∨ h = g := by
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := Function.ne_iff.mp ne
  by_cases e : h i = f i
  · left
    funext j
    by_cases ij : i = j
    · exact ij ▸ e
    · have hj : f j = g j := Classical.byContradiction fun hne => ij (fg i j hi hne)
      have diff : g i ≠ h i := by rw [e]; exact Ne.symm hi
      rw [hj]
      exact Eq.symm (Classical.byContradiction fun hne => ij (gh i j diff hne))
  · have eq : h i = g i := by
      revert hi e
      cases f i <;> cases g i <;> cases h i <;> decide
    right
    funext j
    by_cases ij : i = j
    · exact ij ▸ eq
    · have hj : f j = g j := Classical.byContradiction fun hne => ij (fg i j hi hne)
      rw [← hj]
      exact Eq.symm (Classical.byContradiction fun hne => ij (fh i j (Ne.symm e) hne))

/-- Two distinct early boundary points have grid indices at least one
thousand apart in the units used by the three-column check. -/
theorem early_boundary {l u a b : ℤ} (width : u - l ≤ 909)
    (ha : l < 1000 * a) (ha' : 1000 * a ≤ u)
    (hb : l < 1000 * b) (hb' : 1000 * b ≤ u) : a = b := by
  omega

end DecimalBlocks.EightObserverEdits
