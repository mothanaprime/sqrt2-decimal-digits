import Mathlib.Tactic

namespace DecimalBlocks.SevenBlockCarryIntervals

/-- Reading one low digit leaves the same sign on the high part and updates
the offset by Euclidean division, including for negative offsets. -/
theorem consume_low_digit (b s w t : ℤ) :
    (b+s*(10*t+w))/10 = s*t + (b+s*w)/10 := by
  rw [show b+s*(10*t+w) = b+s*w + (s*t)*10 by ring]
  omega

theorem quotient_width {lo hi : ℤ} (h : hi-lo ≤ 10) :
    hi/10 - lo/10 ≤ 1 := by omega

/-- Six changes of orientation cannot hit eight disjoint blocks. -/
theorem untouched_high_block (jump : Fin 6 → Fin 8) :
    ∃ b : Fin 8, ∀ i : Fin 6, jump i ≠ b := by
  by_contra! h
  have hs : Function.Surjective jump := h
  have hc := Fintype.card_le_of_surjective jump hs
  simp at hc

private def eightRows (e : ℤ) : List (ℤ × ℤ) :=
  [(1,0),(1,1),(1,2),(1,3),(-1,0),(-1,6),(-1,9),(-1,7+e)]

private def clean (w : ℕ) (e : ℤ) : Bool :=
  (eightRows e).all (fun (s,b) => (s * (w : ℤ) + b) % 10 != 7)

private def nextState (w : ℕ) (e : ℤ) : List ℤ :=
  (eightRows e).map (fun (s,b) => (s * (w : ℤ) + b) / 10)

/-- Even if each orientation selects its own low digit, in this example
the two sets of attainable next carry vectors do not intersect. -/
theorem eight_row_obstruction :
    ∀ x y : Fin 10, clean x.val 0 = true → clean y.val 1 = true →
      nextState x.val 0 ≠ nextState y.val 1 := by native_decide

end DecimalBlocks.SevenBlockCarryIntervals
