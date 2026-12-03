import DecimalBlocks.PeriodicTargets
import DecimalBlocks.ShiftedSevenEntropy

namespace DecimalBlocks.ShiftedSevenCenters

/-- A symmetric integer return of the translated orbit, at one specified time. -/
def Hit (x c r : ℝ) (n : ℕ) : Prop :=
  ∃ z : ℤ, |(10 : ℝ)^n * (x - c) - z| < r

/-- Rotate the translate to the target phase, then test the interval on the original orbit. -/
theorem hit_iff {x c t r : ℝ} {n : ℕ} {m : ℤ}
    (phase : (10 : ℝ)^n * c = t + m)
    (left : 0 ≤ t - r) (right : t + r ≤ 1) :
    Hit x c r n ↔ |Int.fract ((10 : ℝ)^n * x) - t| < r := by
  constructor
  · rintro ⟨z, hz⟩
    let e := (10 : ℝ)^n * (x - c) - z
    have he : -r < e ∧ e < r := abs_lt.mp hz
    have dec : (10 : ℝ)^n * x = t + e + ((m + z : ℤ) : ℝ) := by
      dsimp [e]; push_cast; linarith only [phase]
    rw [dec, Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨by linarith [he.1], by linarith [he.2]⟩]
    simpa using hz
  · intro h
    refine ⟨⌊(10 : ℝ)^n * x⌋ - m, ?_⟩
    convert h using 2
    rw [Int.fract, mul_sub, phase]
    push_cast
    ring

/-- The numerator of a period-two rational rotates by one decimal place at odd times. -/
theorem period_two_phase (a b : ℤ) (rot : ∃ j : ℤ, 10 * b = a + 99 * j)
    (n : ℕ) :
    ∃ m : ℤ, (10 : ℝ)^n * (if n % 2 = 0 then (a : ℝ)/99 else (b : ℝ)/99)
      = (a : ℝ)/99 + m := by
  have per : (10 : ℝ)^2 * ((a : ℝ)/99) = (a : ℝ)/99 + a := by ring
  obtain ⟨v,hv⟩ := PeriodicTargets.cycle per (n/2)
  split
  next h =>
    exact ⟨v, (show n = 2*(n/2) by omega) ▸ hv⟩
  next h =>
    obtain ⟨j,hj⟩ := rot
    have hrot : 10 * ((b : ℝ)/99) = (a : ℝ)/99 + j := by
      exact_mod_cast (show (10:ℚ) * ((b:ℚ)/99) = (a:ℚ)/99 + j by
        have hq : (10:ℚ) * b = a + 99*j := by exact_mod_cast hj
        linarith)
    refine ⟨v + (10 : ℤ)^(2*(n/2))*j, ?_⟩
    conv_lhs => rw [show n = 2*(n/2)+1 by omega, pow_succ, mul_assoc, hrot, mul_add, hv]
    push_cast
    ring

noncomputable def center (a b : ℝ) (n : ℕ) := if n % 2 = 0 then a/99 else b/99

theorem left_test (x : ℝ) (n : ℕ) :
    Hit x (center 74 47 n) (47/990) n ↔
      7/10 < Int.fract ((10 : ℝ)^n*x) ∧ Int.fract ((10 : ℝ)^n*x) < 787/990 := by
  obtain ⟨m,hm⟩ := period_two_phase 74 47 ⟨4,by decide⟩ n
  push_cast at hm
  rw [center, hit_iff hm (by norm_num) (by norm_num), abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem right_test (x : ℝ) (n : ℕ) :
    Hit x (center 75 57 n) (7/165) n ↔
      118/165 < Int.fract ((10 : ℝ)^n*x) ∧ Int.fract ((10 : ℝ)^n*x) < 8/10 := by
  obtain ⟨m,hm⟩ := period_two_phase 75 57 ⟨5,by decide⟩ n
  push_cast at hm
  rw [center, hit_iff hm (by norm_num) (by norm_num), abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem fixed_test (x : ℝ) (n : ℕ) :
    Hit x (7/9) (1/45) n ↔
      34/45 < Int.fract ((10 : ℝ)^n*x) ∧ Int.fract ((10 : ℝ)^n*x) < 8/10 := by
  obtain ⟨m,hm⟩ := PeriodicTargets.cycle (t:=7/9) (P:=1) (a:=7) (by norm_num) n
  rw [one_mul] at hm
  rw [hit_iff hm (by norm_num) (by norm_num), abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

/-- Keeping the direction of the error recovers the digit using a single fixed translate.
The weak left inequality includes terminating decimals in the standard expansion. -/
theorem seven_iff_signed (x : ℝ) (n : ℕ) :
    radixBlock 10 n 1 x = 7 ↔ ∃ z : ℤ,
      -(7/90 : ℝ) ≤ 10^n * (x-7/9) - z ∧ 10^n * (x-7/9) - z < 1/45 := by
  obtain ⟨m,hm⟩ := PeriodicTargets.cycle (t:=7/9) (P:=1) (a:=7) (by norm_num) n
  rw [one_mul] at hm
  rw [radixBlock_eq_floor_fract, pow_one, Int.floor_eq_iff]
  push_cast
  constructor
  · rintro ⟨lo,hi⟩
    refine ⟨⌊(10:ℝ)^n*x⌋ - m, ?_⟩
    rw [mul_sub, hm]
    push_cast
    simp only [Int.fract] at lo hi
    constructor <;> linarith
  · rintro ⟨z,lo,hi⟩
    let e := (10:ℝ)^n * (x-7/9) - z
    change -(7/90 : ℝ) ≤ e at lo
    change e < 1/45 at hi
    have dec : (10:ℝ)^n*x = 7/9 + e + ((m+z : ℤ):ℝ) := by
      dsimp [e]; push_cast; linarith only [hm]
    rw [dec, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    constructor <;> linarith

theorem seven_iff_three_translates (x : ℝ) (n : ℕ)
    (endpoint : Int.fract ((10 : ℝ)^n * x) ≠ 7/10) :
    radixBlock 10 n 1 x = 7 ↔
      Hit x (7/9) (1/45) n ∨ Hit x (center 74 47 n) (47/990) n := by
  rw [fixed_test, left_test, radixBlock_eq_floor_fract, pow_one, Int.floor_eq_iff]
  push_cast
  constructor
  · rintro ⟨lo,hi⟩
    by_cases h : Int.fract ((10 : ℝ)^n*x) < 787/990
    · exact Or.inr ⟨lt_of_le_of_ne (by linarith) (Ne.symm endpoint),h⟩
    · exact Or.inl ⟨by linarith,by linarith⟩
  · rintro (h | h) <;> constructor <;> linarith [h.1,h.2]

/-- The only open-interval endpoint which the usual digit convention includes is 0.7000... . -/
theorem seven_iff_two_hits (x : ℝ) (n : ℕ)
    (endpoint : Int.fract ((10 : ℝ)^n * x) ≠ 7/10) :
    radixBlock 10 n 1 x = 7 ↔
      Hit x (center 74 47 n) (47/990) n ∨ Hit x (center 75 57 n) (7/165) n := by
  rw [left_test, right_test, radixBlock_eq_floor_fract, pow_one, Int.floor_eq_iff]
  push_cast
  constructor
  · rintro ⟨lo,hi⟩
    by_cases h : Int.fract ((10 : ℝ)^n*x) < 787/990
    · exact Or.inl ⟨lt_of_le_of_ne (by linarith) (Ne.symm endpoint),h⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
  · rintro (h | h) <;> constructor <;> linarith [h.1,h.2]

theorem homogeneous_hits_of_entropy (x : ℝ) (irr : Irrational x)
    (above : Real.log ShiftedSevenEntropy.rate < AffineEntropy.entropy x) (T : ℕ) :
    ∃ n ≥ T, Hit x (center 74 47 n) (47/990) n := by
  obtain ⟨n,late,lo,hi,_⟩ := ShiftedSevenEntropy.centered_seven_hits x irr above T
  exact ⟨n, late, (left_test x n).mpr ⟨lo,hi⟩⟩

end DecimalBlocks.ShiftedSevenCenters
