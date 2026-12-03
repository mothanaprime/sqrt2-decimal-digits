import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Ring

namespace DecimalBlocks.JointBeattyWords

/-- Translating the candidate multiplier within its residue class changes the
normalized coordinate by an integer. -/
theorem residue_offset (α : ℝ) (Q : ℕ) (a j k M : ℤ)
    (hQ : 0 < Q) (hk : k = a + (Q : ℤ) * j) :
    ((a : ℝ) - M / α) / Q = ((k : ℝ) - M / α) / Q - j := by
  have hq : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hkr : (k : ℝ) = (a : ℝ) + (Q : ℝ) * j := by exact_mod_cast hk
  rw [hkr]
  field_simp [hq]
  ring

/-- A normalized offset in the half-open unit interval is recovered by taking
the fractional part, including when the offset is zero. -/
theorem recover_offset (α t : ℝ) (Q : ℕ) (a j k M : ℤ)
    (hQ : 0 < Q) (hk : k = a + (Q : ℤ) * j)
    (ht : t = ((k : ℝ) - M / α) / Q) (h0 : 0 ≤ t) (h1 : t < 1) :
    Int.fract (((a : ℝ) - M / α) / Q) = t := by
  rw [residue_offset α Q a j k M hQ hk, ← ht, Int.fract_sub_intCast,
    Int.fract_eq_self.2 ⟨h0, h1⟩]

/-- The representative obtained from the floor produces the fractional
offset directly, without assuming a candidate k in advance. -/
theorem choose_residue_multiplier (α : ℝ) (Q : ℕ) (a M : ℤ) (hQ : 0 < Q) :
    ∃ j k : ℤ, k = a + (Q : ℤ) * j ∧
      ((k : ℝ) - M / α) / Q = Int.fract (((a : ℝ) - M / α) / Q) := by
  let j : ℤ := -⌊((a : ℝ) - M / α) / Q⌋
  let k : ℤ := a + (Q : ℤ) * j
  refine ⟨j, k, rfl, ?_⟩
  have hx := residue_offset α Q a j k M hQ rfl
  have hj : (j : ℝ) = -(⌊((a : ℝ) - M / α) / Q⌋ : ℤ) := by simp [j]
  rw [hj] at hx
  rw [Int.fract]
  linarith

/-- All real coordinates use the same k and t. -/
theorem joint_coordinate (α γ t : ℝ) (Q : ℕ) (k M : ℤ) (hQ : 0 < Q)
    (ht : t = ((k : ℝ) - M / α) / Q) :
    k * γ = M * γ / α + Q * γ * t := by
  have hq : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [ht]
  field_simp [hq]
  ring

/-- The unscaled first coordinate has integer part M exactly on this
half-open offset interval. -/
theorem first_floor_iff (α t : ℝ) (Q : ℕ) (k M : ℤ)
    (hα : 0 < α) (hQ : 0 < Q) (ht : t = ((k : ℝ) - M / α) / Q) :
    ⌊(k : ℝ) * α⌋ = M ↔ 0 ≤ t ∧ t < 1 / ((Q : ℝ) * α) := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hpos := mul_pos hq hα
  have heq := joint_coordinate α α t Q k M hQ ht
  rw [mul_div_cancel_right₀ _ hα.ne'] at heq
  rw [Int.floor_eq_iff, heq]
  constructor
  · rintro ⟨hl, hr⟩
    have htpos : 0 ≤ ((Q : ℝ) * α) * t := by linarith
    refine ⟨nonneg_of_mul_nonneg_right htpos hpos, (lt_div_iff₀ hpos).2 ?_⟩
    rw [mul_comm t]
    linarith
  · rintro ⟨hl, hr⟩
    have hx := (lt_div_iff₀ hpos).1 hr
    rw [mul_comm t] at hx
    exact ⟨by linarith [mul_nonneg hpos.le hl], by linarith⟩

/-- With D a positive integer (such as a radix power), the word with integer
value w is read from the fractional part of a second coordinate. -/
theorem joint_word_iff (α γ t : ℝ) (Q D : ℕ) (k M w : ℤ)
    (hQ : 0 < Q) (hD : 0 < D) (ht : t = ((k : ℝ) - M / α) / Q) :
    ⌊(D : ℝ) * Int.fract ((k : ℝ) * γ)⌋ = w ↔
      (w : ℝ) / D ≤ Int.fract (M * γ / α + Q * γ * t) ∧
      Int.fract (M * γ / α + Q * γ * t) < ((w : ℝ) + 1) / D := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  rw [joint_coordinate α γ t Q k M hQ ht, Int.floor_eq_iff,
    div_le_iff₀ hd, lt_div_iff₀ hd, mul_comm (D : ℝ)]

/-- For a decimal cylinder of width w = 10^(-h) filled with sevens,
translation by 7/9 gives one interval next to 1 and one next to 0. -/
theorem repeated_seven_shift {u w : ℝ} (hw : 0 < w) (hwidth : w ≤ 1)
    (hlo : 7/9 - (7/9)*w ≤ u) (hhi : u < 7/9 + (2/9)*w) :
    (u < 7/9 → 1-w ≤ Int.fract (u-7/9) ∧ Int.fract (u-7/9) < 1) ∧
    (7/9 ≤ u → 0 ≤ Int.fract (u-7/9) ∧ Int.fract (u-7/9) < w) := by
  constructor
  · intro h
    have ha : Int.fract (u-7/9+1) = u-7/9+1 :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [Int.fract_add_one] at ha
    rw [ha]
    exact ⟨by linarith, by linarith⟩
  · intro h
    rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact ⟨by linarith, by linarith⟩

end DecimalBlocks.JointBeattyWords
