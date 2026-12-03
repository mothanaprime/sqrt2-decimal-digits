import DecimalBlocks.RealDigits
import Mathlib.Algebra.Order.Round

namespace DecimalBlocks.EndpointRunSigns

/-- The extreme values of a decimal block give the two possible strict signs of
the nearest-integer error at its starting position. -/
theorem decimal_run_signs (x : ℝ) (hx : Irrational x) (j h : ℕ) (hh : 1 ≤ h) :
    let y := (10 : ℝ)^j * x
    let e := y - (round y : ℝ)
    (radixBlock 10 j h x = 0 ↔ 0 < e ∧ e < 1 / (10 : ℝ)^h) ∧
    (radixBlock 10 j h x = (10 : ℤ)^h - 1 ↔ 0 < -e ∧ -e < 1 / (10 : ℝ)^h) := by
  let y := (10 : ℝ)^j * x
  let f := Int.fract y
  let B : ℝ := 10^h
  let M : ℤ := 10^h
  have hcast : (M : ℝ) = B := by simp [M, B]
  have hy : Irrational y := by
    simpa [y] using hx.natCast_mul (m := 10^j) (by positivity)
  have hf : Irrational f := hy.sub_intCast ⌊y⌋
  have hBf : Irrational (B * f) := by
    simpa [B] using hf.natCast_mul (m := 10^h) (by positivity)
  have hB : 10 ≤ B := by
    simpa [B] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hh)
  have hpos : 0 < B := by linarith
  have hhalf : 1 / B < 1 / (2 : ℝ) := by rw [div_lt_iff₀ hpos]; linarith
  have hfpos : 0 < f := lt_of_le_of_ne (Int.fract_nonneg y) (by
    simpa using (hf.ne_int 0).symm)
  have hflt : f < 1 := Int.fract_lt_one y
  have hyf : y = f + (⌊y⌋ : ℝ) := by
    change y = y - (⌊y⌋ : ℝ) + (⌊y⌋ : ℝ)
    ring
  have hgrid : (M - 1 : ℝ) ≠ B*f := by
    simpa using (hBf.ne_int (M - 1)).symm
  have zero : ⌊B*f⌋ = 0 ↔ f < 1/B := by
    rw [Int.floor_eq_iff, lt_div_iff₀ hpos]
    have : 0 ≤ B*f := (mul_pos hpos hfpos).le
    norm_num
    constructor
    · rintro ⟨_, hl⟩; linarith [mul_comm B f]
    · intro hl; exact ⟨this, by linarith [mul_comm B f]⟩
  have nine : ⌊B*f⌋ = M - 1 ↔ 1 - f < 1/B := by
    rw [Int.floor_eq_iff, lt_div_iff₀ hpos]
    push_cast
    have htop : B*f < B := by simpa using mul_lt_mul_of_pos_left hflt hpos
    constructor
    · rintro ⟨hl, _⟩
      have hs := lt_of_le_of_ne hl hgrid
      rw [hcast] at hs
      nlinarith
    · intro hl
      rw [hcast]
      constructor <;> nlinarith
  change (radixBlock 10 j h x = 0 ↔
      0 < y - (round y : ℝ) ∧ y - (round y : ℝ) < 1 / B) ∧
    (radixBlock 10 j h x = M - 1 ↔
      0 < -(y - (round y : ℝ)) ∧ -(y - (round y : ℝ)) < 1 / B)
  have block : radixBlock 10 j h x = ⌊B*f⌋ := radixBlock_eq_floor_fract 10 j h x
  rw [block, zero, nine]
  by_cases hlow : f < 1 / 2
  · have hr : round y = ⌊y⌋ := by
      rw [round_eq]; apply Int.floor_eq_iff.mpr
      constructor <;> linarith
    rw [hr]
    constructor <;> constructor <;> intro hs <;> (try constructor) <;> linarith
  · have hr : round y = ⌊y⌋ + 1 := by
      rw [round_eq]; apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [hr]
    push_cast
    constructor <;> constructor <;> intro hs <;> (try constructor) <;> linarith

end DecimalBlocks.EndpointRunSigns
