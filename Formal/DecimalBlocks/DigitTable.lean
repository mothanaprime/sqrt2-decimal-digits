import DecimalBlocks.DigitLowerBounds
import DecimalBlocks.Digit4Upper
import DecimalBlocks.Digit6Upper
import DecimalBlocks.Digit8Upper
import DecimalBlocks.Digit9Upper
import DecimalBlocks.ExactSeven

namespace DecimalBlocks

theorem UniformBlockBound.mono {b k M M' : ℕ} {w : ℤ}
    (h : UniformBlockBound b k w M) (le : M ≤ M') : UniformBlockBound b k w M' := by
  intro x hx
  obtain ⟨m,hm,hM,occurs⟩ := h x hx
  exact ⟨m,hm,hM.trans le,occurs⟩

/-- The threshold in decimal digit order, beginning at zero. -/
def singleDigitThreshold : Fin 10 → ℕ :=
  ![72, 32, 35, 24, 32, 32, 24, 35, 32, 72]

private theorem threshold_iff {q : ℕ} {w : ℤ} (lo : ¬UniformBlockBound 10 1 w q)
    (hi : UniformBlockBound 10 1 w (q+1)) (M : ℕ) :
    UniformBlockBound 10 1 w M ↔ q+1 ≤ M := by
  constructor
  · intro h
    by_contra! hle
    exact lo (h.mono (by omega))
  · exact hi.mono

/-- For every decimal digit and every proposed upper bound M, the table
characterizes exactly when each irrational real has one fixed positive
multiplier at most M giving the digit at unboundedly many starting positions. -/
theorem single_digit_table (d : Fin 10) (M : ℕ) :
    UniformBlockBound 10 1 (d.val : ℤ) M ↔ singleDigitThreshold d ≤ M := by
  have comp (v : ℤ) :
      UniformBlockBound 10 1 (9-v) M ↔ UniformBlockBound 10 1 v M := by
    simpa using (uniformBlockBound_complement_iff (b:=10) (by decide) 1 M v).symm
  have four := threshold_iff not_uniformBlockBound_four Digit4.upper M
  have six := threshold_iff not_uniformBlockBound_six Digit6.upper M
  have eight := threshold_iff not_uniformBlockBound_eight Digit8.upper M
  have nine := threshold_iff not_uniformBlockBound_nine Digit9.upper M
  fin_cases d
  · exact (comp 9).trans nine
  · exact (comp 8).trans eight
  · exact two_bound_iff M
  · exact (comp 6).trans six
  · exact four
  · exact (comp 4).trans four
  · exact six
  · exact seven_bound_iff M
  · exact eight
  · exact nine

/-- The tabulated value really is the least admissible positive-multiplier bound. -/
theorem single_digit_table_isLeast (d : Fin 10) :
    IsLeast {M : ℕ | UniformBlockBound 10 1 (d.val : ℤ) M} (singleDigitThreshold d) :=
  ⟨(single_digit_table d _).2 le_rfl, fun M hM => (single_digit_table d M).1 hM⟩

end DecimalBlocks
