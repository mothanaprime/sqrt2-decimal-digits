import Mathlib.Tactic

/-! Finite estimates used in the uniform entropy gap in folded-false-branches.md.
The entropy argument and the interpretation as pairs of decimal prefixes
are separate written proofs. -/

namespace DecimalBlocks.FoldedEntropyGap

/-- Differences of 11 vs 00, 10 vs 00, or 10 vs 01, scaled by a. -/
noncomputable def gap (a : ℝ) : ℝ :=
  if a ≤ 11/100 then 11*a/10 else if a < 89/100 then a else 9*a/10

theorem margins (a : ℝ) (lo : 99/1000 ≤ a) (hi : a < 99/100) :
    (95/1000 + a/90 < gap a ∧ gap a < 1 - 95/1000 - a/90) ∧
    (1/10 + a/900 < gap a ∧ gap a < 1 - 1/10 - a/900) := by
  unfold gap
  split_ifs <;> constructor <;> constructor <;> linarith

/-- Two displacements with the indicated error cannot both fit in a
closed circle arc of length w. -/
theorem apart (d w e z : ℝ) (k : ℤ)
    (lo : w + e < d) (hi : d < 1-w-e) (hz : |z| ≤ e) :
    w < |d+z-k| := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  by_cases hk : k ≤ 0
  · have h : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    linarith [le_abs_self (d+z-k)]
  · have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [neg_le_abs (d+z-k)]

theorem both_scales (a z t : ℝ) (k : ℤ)
    (lo : 99/1000 ≤ a) (hi : a < 99/100)
    (hz : |z| ≤ a/90) (ht : |t| ≤ a/900) :
    95/1000 < |gap a + z - k| ∧ 1/10 < |gap a + t - k| := by
  obtain ⟨⟨u,v⟩,⟨p,q⟩⟩ := margins a lo hi
  exact ⟨apart _ _ _ _ _ u v hz, apart _ _ _ _ _ p q ht⟩

theorem good_arc_width (r : ℝ) (h : 1/2 < r) :
    (8/10 - r*(1111/10000)) -
      (7/10 - r*(1/10 + 1/90000)) < 95/1000 := by
  linarith

/-- Exact comparisons giving the base-two entropy estimates in the text. -/
theorem counting_constants :
    (16:ℕ)^1000 > 2^90*15^1000 ∧
    (8:ℕ)^100 > 2^19*7^100 ∧
    (20:ℕ)^20*3^19 < 2^38*19^19 ∧
    (4:ℕ)^100 < 2^90*3^75 := by
  decide +kernel

end DecimalBlocks.FoldedEntropyGap
