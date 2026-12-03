import Mathlib.Tactic

namespace DecimalBlocks.EightBlockSynchronization

/-- Nine individually forbidden units leave a common choice. -/
theorem free_digit (bad : Fin 9 → Fin 10) : ∃ d, ∀ i, bad i ≠ d := by
  by_contra! h
  have hsurj : Function.Surjective bad := h
  have hcard := Fintype.card_le_of_surjective bad hsurj
  simp at hcard

/-- A middle segment with a common output closes an arbitrary prescribed
seam when the two outside segments are total in the forward direction. -/
theorem close_seam {σ : Type*} {lower middle upper : σ → σ → Prop}
    (seam : σ → σ) (lo : ∀ a, ∃ b, lower a b)
    (reset : ∃ z, ∀ a, middle a z)
    (hi : ∀ a, ∃ b, upper a b) :
    ∃ out a z, lower (seam out) a ∧ middle a z ∧ upper z out := by
  obtain ⟨z,hr⟩ := reset
  obtain ⟨out,ho⟩ := hi z
  obtain ⟨a,ha⟩ := lo (seam out)
  exact ⟨out,a,z,ha,hr a,ho⟩

/-- A reference digit propagated from a central row is displaced by an
alternating sum of entering binary carries. -/
def offset : List (Fin 2) → ℤ
  | [] => 0
  | c :: cs => -(c.val : ℤ) - offset cs

theorem offset_bounds (bits : List (Fin 2)) :
    -(((bits.length+1)/2 : ℕ) : ℤ) ≤ offset bits ∧
      offset bits ≤ ((bits.length/2 : ℕ) : ℤ) := by
  induction bits with
  | nil => decide
  | cons c cs ih =>
    have hc := c.isLt
    simp only [offset, List.length_cons]
    omega

end DecimalBlocks.EightBlockSynchronization
