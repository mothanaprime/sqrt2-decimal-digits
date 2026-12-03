import Mathlib.Tactic

namespace DecimalBlocks.EightBlockPairCover

/-- The signed carry difference when the two scenarios start with an offset
of `s*e` and may choose their own units digits `x` and `y`. -/
def carryDifference (b s e x y : ℤ) : ℤ :=
  s * ((b + s*(y+e))/10 - (b+s*x)/10)

/-- Even with independent controls, every row takes the same direction of
order. This applies anew after each step of a pair coupling. -/
theorem ordered_step {ι : Type*} (b s e : ι → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (he : ∀ i, e i = 0 ∨ e i = 1)
    {x y : ℤ} (hx : 0 ≤ x ∧ x < 10) (hy : 0 ≤ y ∧ y < 10) :
    (∀ i, 0 ≤ carryDifference (b i) (s i) (e i) x y ∧
          carryDifference (b i) (s i) (e i) x y ≤ 1) ∨
    (∀ i, -1 ≤ carryDifference (b i) (s i) (e i) x y ∧
          carryDifference (b i) (s i) (e i) x y ≤ 0) := by
  by_cases h : x ≤ y
  · left
    intro i
    rcases hs i with hi | hi <;> rcases he i with ei | ei <;>
      simp [carryDifference, hi, ei] <;> omega
  · right
    intro i
    rcases hs i with hi | hi <;> rcases he i with ei | ei <;>
      simp [carryDifference, hi, ei] <;> omega

/-- The at most seven jumps of the floor vector leave a stable interval
among eight disjoint high-part intervals. -/
theorem stable_high_interval (jump : Fin 7 → Fin 8) :
    ∃ b : Fin 8, ∀ i : Fin 7, jump i ≠ b := by
  by_contra! h
  have hs : Function.Surjective jump := h
  have hc := Fintype.card_le_of_surjective jump hs
  simp at hc

/-- The moving center for the even shifts has almost the same two-step
translation as the center 98/99 for odd shifts. -/
theorem moving_center_delta (A : ℝ) (ha : A+1 ≠ 0) :
    (A-1)*(98/99 - 1/(11*(A+1))) - (A-1)*(98/99) =
      -(1/11) + 2/(11*(A+1)) := by
  field_simp
  ring

end DecimalBlocks.EightBlockPairCover
