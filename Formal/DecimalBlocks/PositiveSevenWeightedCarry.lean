import DecimalBlocks.WeightedDecimalCarry

/-! A positive decimal carry inequality for weights that distinguish the digit 7. -/

namespace DecimalBlocks.PositiveSevenWeightedCarry

open WeightedDecimalCarry (Digit DigitPair digit product list_cost_bound)

def weight (d : Digit) : ℚ :=
  (digit d : ℚ) + (if digit d ≤ 3 then 36 / 5 else if digit d = 7 then 9 / 5 else 0)

def weightTimes5 (d : Digit) : ℕ :=
  5 * digit d + (if digit d ≤ 3 then 36 else if digit d = 7 then 9 else 0)

def premium (p : DigitPair) : ℕ :=
  weightTimes5 p.1 * weightTimes5 p.2 - 25 * product p

def extraWeight (p : DigitPair) : ℚ := weight p.1 * weight p.2 - product p

theorem premium_exact : ∀ p : DigitPair, (premium p : ℚ) = 25 * extraWeight p := by
  native_decide

def potentialTimes5 (n : ℕ) : ℤ :=
  if n < 8 then ([0, 18, 18, 0, 198, 108, 90, 0] : List ℤ).getD n 0 else 288

def potential (n : ℕ) : ℚ := (potentialTimes5 n : ℚ) / 5

theorem potentialTimes5_nonneg (n : ℕ) : 0 ≤ potentialTimes5 n := by
  by_cases h : n < 8
  · have finite : ∀ i : Fin 8, 0 ≤ potentialTimes5 i.val := by native_decide
    exact finite ⟨n, h⟩
  · simp [potentialTimes5, h]

/-- A lower bound on the scaled weight increase for each product sum below 70. -/
def cost (q : ℕ) : ℕ :=
  [0, 1656, 1836, 2016, 720, 900, 1080, 1629, 720, 1620,
   900, 1980, 720, 1620, 1620, 900, 0, 1620, 1080, 1620,
   0, 900, 1080, 1620, 0, 0, 900, 1620, 180, 720,
   0, 900, 0, 720, 720, 225, 0, 720, 720, 900,
   0, 0, 270, 945, 0, 0, 0, 900, 0, 0,
   0, 225, 0, 180, 0, 0, 0, 0, 180, 225,
   0, 0, 0, 405, 0, 0, 0, 225, 0, 0].getD q 0

theorem cost_step : ∀ (q : Fin 70) (p : DigitPair), q.val + product p < 70 →
    cost (q.val + product p) ≤ cost q.val + premium p := by native_decide

/-- All 280 small carry endpoints, including product sum zero. -/
theorem cost_endpoints : ∀ (i : Fin 7) (q : Fin (10 * (i.val + 1))),
    (25 * 72 : ℤ) ≤ 25 * 18 * ((i.val + 1 : ℕ) : ℤ) + 2 * (cost q.val : ℤ) +
      5 * (potentialTimes5 (10 * (i.val + 1) - q.val) - potentialTimes5 (i.val + 1)) := by
  native_decide

private theorem scaled_bound (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (pairs : List DigitPair) (h : (pairs.map product).sum + t = 10 * s) :
    (25 * 72 : ℤ) ≤ 25 * 18 * (s : ℤ) + 2 * ((pairs.map premium).sum : ℤ) +
      5 * (potentialTimes5 t - potentialTimes5 s) := by
  by_cases large : 8 ≤ s
  · have hmin := potentialTimes5_nonneg t
    rw [show potentialTimes5 s = 288 by simp [potentialTimes5, Nat.not_lt.mpr large]]
    omega
  · let i : Fin 7 := ⟨s - 1, by omega⟩
    have hi : i.val + 1 = s := by dsimp [i]; omega
    let q : Fin (10 * (i.val + 1)) := ⟨(pairs.map product).sum, by rw [hi]; omega⟩
    have hend := cost_endpoints i q
    dsimp only [q] at hend
    rw [hi, show 10 * s - (pairs.map product).sum = t by omega] at hend
    have hc := list_cost_bound product premium cost (by decide) cost_step pairs (by omega)
    omega

private theorem premiums_exact (pairs : List DigitPair) :
    ((pairs.map premium).sum : ℚ) = 25 * (pairs.map extraWeight).sum := by
  induction pairs with
  | nil => simp
  | cons p tail ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, premium_exact, ih, mul_add]

theorem weighted_carry_bound (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (pairs : List DigitPair) (h : (pairs.map product).sum + t = 10 * s) :
    (72 : ℚ) ≤ 18 * (s : ℚ) + 2 * (pairs.map extraWeight).sum + potential t - potential s := by
  have hc := (Int.cast_le (R := ℚ)).2 (scaled_bound s t hs ht pairs h)
  have hr : (25 * 72 : ℚ) ≤ 25 * 18 * (s : ℚ) + 2 * ((pairs.map premium).sum : ℚ) +
      5 * ((potentialTimes5 t : ℚ) - (potentialTimes5 s : ℚ)) := by
    simpa only [Int.cast_le, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat] using hc
  rw [premiums_exact] at hr
  unfold potential
  linarith

end DecimalBlocks.PositiveSevenWeightedCarry
