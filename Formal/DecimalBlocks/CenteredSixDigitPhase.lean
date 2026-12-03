import Mathlib.Tactic

namespace DecimalBlocks.CenteredSixDigitPhase

/-- At a denominator B, the argument modulo one is r/B. The phase has
denominator 3 and numerator p in {1,2}. -/
private def oneScale (c B p : ℤ) : ℤ :=
  let r := c % B
  min ((540000 / (p*B)) * r) ((540000 / ((3-p)*B)) * (B-r))

/-- The weights use |c|≤5400, so from the fifth decimal scale on, the
distance is linear in 10^{-h}. Its whole tail is summed here.
All entries in this table are scaled by 180000. -/
def scaledPhaseCost (k : ℤ) (a b : Fin 10) : ℤ :=
  let c := 6 * k * ((a.val : ℤ) - 6) * ((b.val : ℤ) - 6)
  let p := (2*k) % 3
  oneScale c 10 p + oneScale c 100 p + oneScale c 1000 p + oneScale c 10000 p +
    (6 / (if 0 ≤ c then p else 3-p)) * (c.natAbs : ℤ)

/-- The convex mixture has scale 12 * 180000 = 2160000. -/
def scaledMixed (a b : Fin 10) : ℤ :=
  3 * scaledPhaseCost 1 a b + 8 * scaledPhaseCost 5 a b + scaledPhaseCost 25 a b

set_option maxHeartbeats 800000 in
theorem mixed_digit_bounds : ∀ a b : Fin 10,
    (a.val ≠ 6 ∧ a.val ≠ 7 ∧ b.val ≠ 6 ∧ b.val ≠ 7 → 40 * scaledMixed a b ≤ 61 * 2160000) ∧
    (a.val = 7 ∧ b.val ≠ 6 ∧ b.val ≠ 7 → 400 * scaledMixed a b ≤ 423 * 2160000) ∧
    (b.val = 7 ∧ a.val ≠ 6 ∧ a.val ≠ 7 → 400 * scaledMixed a b ≤ 423 * 2160000) := by decide

set_option maxHeartbeats 800000 in
theorem same_and_opposite : (∀ a b : Fin 10, 100 * scaledPhaseCost 5 a b ≤ 177 * 180000) ∧
    scaledPhaseCost 5 5 5 = 180000 ∧ scaledPhaseCost 5 7 7 = 180000 ∧
    scaledPhaseCost 5 5 7 = 90000 ∧ scaledPhaseCost 5 7 5 = 90000 ∧
    scaledPhaseCost 1 7 7 = 180000 ∧ scaledPhaseCost 25 7 7 = 180000 ∧
    scaledMixed 7 7 = 2160000 ∧ 423^2 * 40 ≤ 61 * 400^2 := by decide

end DecimalBlocks.CenteredSixDigitPhase
