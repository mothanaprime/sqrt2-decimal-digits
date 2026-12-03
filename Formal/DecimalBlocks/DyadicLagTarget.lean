import DecimalBlocks.NineRowForbiddenDigits
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace DecimalBlocks.DyadicLagTarget

/-- Three input digits starting at offsets zero and two of a repeated
four-digit word. The fixed width retains leading zeroes. -/
def starts (quartet : ℕ) : ℕ × ℕ :=
  (quartet / 10, (quartet % 100) * 10 + quartet / 1000)

/-- For lag two modulo four the overlapping requirements come from one tile,
so the two prescribed source positions really have compatible outputs. -/
theorem stride_two_all_digits :
    [(0,2),(1,21),(2,90),(3,324),(4,2806),(5,5544),(6,1637),
     (7,1738),(8,21),(9,20)].all (fun (e,q) =>
       !NineRowForbiddenDigits.possible 3 e (starts q).1 (starts q).2) = true := by
  native_decide

/-- Both tiles for the stride-two detector can themselves avoid seven. -/
theorem stride_two_binary_target :
    NineRowForbiddenDigits.possible 4 7 9889 8998 = false := by native_decide

/-- Truncating two copies of a cycle is sufficient for periods five and seven. -/
private def blockedCycle (digit : ℕ) (cycle : List ℕ) : Bool :=
  let rows := (cycle ++ cycle).take 9
  !(rows.foldl (NineRowForbiddenDigits.step 3 digit)
      (NineRowForbiddenDigits.initial 3 digit)).any id

theorem odd_cycles_five_and_seven :
    [(0,[640,759,550,741,519]),(1,[424,816,399,623,818]),
     (2,[707,343,234,6,792]),(3,[494,787,578,145,601]),
     (4,[364,874,334,214,34]),(0,[738,848,731,425,291,160,497]),
     (1,[821,511,868,101,835,134,211]),(2,[699,590,309,125,602,63,401]),
     (3,[333,98,561,895,276,833,143]),(4,[680,124,314,454,796,981,322])].all
      (fun (e,cycle) => blockedCycle e cycle &&
        blockedCycle (9-e) (cycle.map (fun v => 999-v))) = true := by native_decide

/-- If (A³−1)θ is integral, every lift (θ+n)/(A+1) has period
dividing six A-adic places. The right hand side is visibly integral. -/
theorem order_three_lift (A θ n : ℝ) (h : A + 1 ≠ 0) :
    (A^6-1) * ((θ+n)/(A+1)) =
      (A^2-A+1) * ((A^3-1)*θ + (A^3-1)*n) := by
  field_simp
  ring

/-- The origin uses the even-row marker by definition, independently of the
valuation attached to the zero argument by the library. -/
def usesOddRow (track block : ℕ) : Prop :=
  block ≠ 0 ∧ padicValNat 2 block % 4 = track

/-- Choosing the track from the lag works at every one of the nine rows,
for an arbitrary positive lag quotient. -/
theorem nine_rows (u i : ℕ) (hu : 0 < u) (hi : i ≤ 8) :
    usesOddRow (padicValNat 2 u % 4) (i * u) ↔ i % 2 = 1 := by
  by_cases hz : i = 0
  · simp [hz, usesOddRow]
  · have prod_ne : i * u ≠ 0 := Nat.mul_ne_zero hz (by omega)
    simp only [usesOddRow, prod_ne, true_and,
      padicValNat.mul hz (Nat.ne_of_gt hu)]
    have pos : 0 < i := Nat.pos_of_ne_zero hz
    have v3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    have v5 : padicValNat 2 5 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    have v7 : padicValNat 2 7 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    have v2 : padicValNat 2 2 = 1 := padicValNat.self (by decide)
    have v4 : padicValNat 2 4 = 2 := padicValNat.prime_pow 2
    have v8 : padicValNat 2 8 = 3 := padicValNat.prime_pow 3
    have v6 : padicValNat 2 6 = 1 := by
      change padicValNat 2 (2*3) = 1
      rw [padicValNat.mul (by decide) (by decide), v2, v3]
    interval_cases i <;> simp [v2, v3, v4, v5, v6, v7, v8] <;> omega

end DecimalBlocks.DyadicLagTarget
