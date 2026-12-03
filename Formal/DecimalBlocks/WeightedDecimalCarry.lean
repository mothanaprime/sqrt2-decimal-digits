import Mathlib.Tactic

/-! A finite potential for the decimal carry recurrence with positive digits. -/

namespace DecimalBlocks.WeightedDecimalCarry

abbrev Digit := Fin 9
abbrev DigitPair := Digit × Digit

def digit (d : Digit) : ℕ := d.val + 1

def weight (d : Digit) : ℚ :=
  match d.val with
  | 0 => 37 / 7
  | 1 => 8
  | 2 => 15 / 2
  | _ => digit d

def weightTimes14 (d : Digit) : ℕ :=
  match d.val with
  | 0 => 74
  | 1 => 112
  | 2 => 105
  | _ => 14 * digit d

def product (p : DigitPair) : ℕ := digit p.1 * digit p.2

def premium (p : DigitPair) : ℕ :=
  weightTimes14 p.1 * weightTimes14 p.2 - 196 * product p

def extraWeight (p : DigitPair) : ℚ :=
  weight p.1 * weight p.2 - product p

theorem premium_exact : ∀ p : DigitPair, (premium p : ℚ) = 196 * extraWeight p := by
  native_decide

def potential (n : ℕ) : ℤ :=
  if n < 7 then ([0, -48, -48, -60, -18, -24, -18] : List ℤ).getD n 0 else 0

theorem potential_large {n : ℕ} (h : 7 ≤ n) : potential n = 0 := by
  simp [potential, Nat.not_lt.mpr h]

theorem potential_lower (n : ℕ) : -60 ≤ potential n := by
  by_cases h : n < 7
  · have finite : ∀ j : Fin 7, -60 ≤ potential j.val := by native_decide
    exact finite ⟨n, h⟩
  · rw [potential_large (by omega)]
    norm_num

/-- Lower costs for product sums from 0 through 59. The finite edge inequalities
below verify their use as lower bounds independently of how they were computed. -/
def cost (q : ℕ) : ℕ :=
  [0, 5280, 7896, 7182, 3360, 4200, 5040, 5880, 4704, 7560,
   5880, 9240, 3528, 8808, 8232, 4410, 0, 5280, 5292, 7182,
   0, 4200, 5040, 5880, 0, 0, 5040, 5880, 0, 3360,
   0, 4410, 0, 4200, 3360, 0, 0, 3528, 4704, 3360,
   0, 0, 0, 4410, 0, 0, 0, 3528, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD q 0

theorem cost_step : ∀ (q : Fin 60) (p : DigitPair), q.val + product p < 60 →
    cost (q.val + product p) ≤ cost q.val + premium p := by
  native_decide

/-- A lower-bound table on a finite interval extends to every finite list of
parts, provided every legal one-part extension satisfies the edge inequality. -/
theorem list_cost_bound {α : Type*} {n : ℕ} (part fee : α → ℕ) (lower : ℕ → ℕ)
    (base : lower 0 = 0)
    (step : ∀ (q : Fin n) (p : α), q.val + part p < n →
      lower (q.val + part p) ≤ lower q.val + fee p)
    (pairs : List α) (h : (pairs.map part).sum < n) :
    lower (pairs.map part).sum ≤ (pairs.map fee).sum := by
  induction pairs with
  | nil => simp [base]
  | cons p tail ih =>
    simp only [List.map_cons, List.sum_cons] at h ⊢
    have ht : (tail.map part).sum < n := by omega
    have hs := step ⟨(tail.map part).sum, ht⟩ p
    change (tail.map part).sum + part p < n →
      lower ((tail.map part).sum + part p) ≤ lower (tail.map part).sum + fee p at hs
    rw [Nat.add_comm (part p)]
    exact (hs (by omega)).trans (by have H := ih ht; omega)

theorem cost_le_premiums (pairs : List DigitPair) (h : (pairs.map product).sum < 60) :
    cost (pairs.map product).sum ≤ (pairs.map premium).sum :=
  list_cost_bound product premium cost (by decide) cost_step pairs h

/-- There are 10s endpoint cases at each carry s = 1,...,6. -/
theorem cost_endpoints : ∀ (i : Fin 6) (q : Fin (10 * (i.val + 1))),
    (196 * 66 : ℤ) ≤
      196 * 18 * ((i.val + 1 : ℕ) : ℤ) + 2 * (cost q.val : ℤ) +
      196 * (potential (10 * (i.val + 1) - q.val) - potential (i.val + 1)) := by
  native_decide

theorem scaled_carry_bound (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (pairs : List DigitPair) (h : (pairs.map product).sum + t = 10 * s) :
    (196 * 66 : ℤ) ≤ 196 * 18 * (s : ℤ) + 2 * ((pairs.map premium).sum : ℤ) +
      196 * (potential t - potential s) := by
  by_cases large : 7 ≤ s
  · have hmin := potential_lower t
    rw [potential_large large]
    omega
  · let i : Fin 6 := ⟨s - 1, by omega⟩
    have hi : i.val + 1 = s := by dsimp [i]; omega
    let q : Fin (10 * (i.val + 1)) := ⟨(pairs.map product).sum, by rw [hi]; omega⟩
    have hend := cost_endpoints i q
    dsimp only [q] at hend
    rw [hi, show 10 * s - (pairs.map product).sum = t by omega] at hend
    have hc := cost_le_premiums pairs (by omega)
    omega

theorem premiums_exact (pairs : List DigitPair) :
    ((pairs.map premium).sum : ℚ) = 196 * (pairs.map extraWeight).sum := by
  induction pairs with
  | nil => simp
  | cons p tail ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, premium_exact, ih, mul_add]

/-- The local weighted inequality holds for any number of ordered positive digit
pairs, including repetitions, subject only to the stated decimal carry relation. -/
theorem weighted_carry_bound (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (pairs : List DigitPair) (h : (pairs.map product).sum + t = 10 * s) :
    (66 : ℚ) ≤ 18 * (s : ℚ) + 2 * (pairs.map extraWeight).sum +
      (potential t : ℚ) - (potential s : ℚ) := by
  have hscaled := scaled_carry_bound s t hs ht pairs h
  have hr : (196 * 66 : ℚ) ≤ 196 * 18 * (s : ℚ) +
      2 * ((pairs.map premium).sum : ℚ) + 196 * ((potential t : ℚ) - (potential s : ℚ)) := by
    have hc := (Int.cast_le (R := ℚ)).2 hscaled
    simpa only [Int.cast_le, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat] using hc
  rw [premiums_exact] at hr
  linarith

/-- No choice of potential improves 66 for all carry rows. The directed cycle
2 → 4 → 3 → 2 uses digit pairs (4,4), then (3,4) and (5,5), then (4,7).
The three uncorrected costs sum to 198. -/
theorem optimal_local_constant (K : ℚ) (v : ℕ → ℚ)
    (bound : ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t → ∀ pairs : List DigitPair,
      (pairs.map product).sum + t = 10 * s →
      K ≤ 18 * (s : ℚ) + 2 * (pairs.map extraWeight).sum + v t - v s) : K ≤ 66 := by
  let p24 : List DigitPair := [(3, 3)]
  let p43 : List DigitPair := [(2, 3), (4, 4)]
  let p32 : List DigitPair := [(3, 6)]
  have h24 := bound 2 4 (by decide) (by decide) p24 (by dsimp [p24]; decide)
  have h43 := bound 4 3 (by decide) (by decide) p43 (by dsimp [p43]; decide)
  have h32 := bound 3 2 (by decide) (by decide) p32 (by dsimp [p32]; decide)
  have w24 : (p24.map extraWeight).sum = 0 := by unfold p24; native_decide
  have w43 : (p43.map extraWeight).sum = 18 := by unfold p43; native_decide
  have w32 : (p32.map extraWeight).sum = 0 := by unfold p32; native_decide
  rw [w24] at h24
  rw [w43] at h43
  rw [w32] at h32
  norm_num at h24 h43 h32
  linarith

end DecimalBlocks.WeightedDecimalCarry
