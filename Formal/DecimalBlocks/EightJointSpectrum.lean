import Mathlib.Tactic

/-! Arithmetic for the joint range of seven counts and report distances.
The finite transition graph and the spectral estimates are checked separately. -/
namespace DecimalBlocks.EightJointSpectrum

/-- Given the two sharp inequalities, realize the pair by exactly
min a d excursions of costs (1,1), (1,2), (2,1), and at most one
terminal cost (1,0). -/
theorem decompose_counts (a d : ℕ) (ha : a ≤ 2*d+1) (hd : d ≤ 2*a) :
    ∃ i j k t : ℕ, t ≤ 1 ∧ i+j+k = min a d ∧
      i+j+2*k+t = a ∧ i+2*j+k = d := by
  by_cases h : a ≤ d
  · exact ⟨2*a-d, d-a, 0, 0, by omega⟩
  by_cases h' : a ≤ 2*d
  · exact ⟨2*d-a, 0, a-d, 0, by omega⟩
  exact ⟨0, 0, d, 1, by omega⟩

/-- Slice the limiting polygon by the distance coordinate. -/
theorem count_interval (a d : ℝ) :
    (a ≤ 2*d ∧ 6*a - 4*d ≤ 3 ∧ 4*d ≤ 3 ∧ 8*d-4*a ≤ 3 ∧ d ≤ 2*a) ↔
    (0 ≤ d ∧ d ≤ 3/4 ∧ max (d/2) (2*d-3/4) ≤ a ∧
      a ≤ min (2*d) (1/2+2*d/3)) := by
  rw [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    repeat' constructor
    all_goals linarith
  · rintro ⟨h₁, h₂, ⟨h₃, h₄⟩, h₅, h₆⟩
    repeat' constructor
    all_goals linarith

end DecimalBlocks.EightJointSpectrum
