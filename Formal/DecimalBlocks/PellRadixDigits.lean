import DecimalBlocks.RealDigits
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace DecimalBlocks.PellRadix

/-- A positive integral gap between two squares protects this floor against a perturbation. -/
theorem stable_floor {c : ℕ} (hc : 0 < c) {z : ℝ}
    (hlo : √2 * c ≤ z) (herr : (z - √2 * c) * (5 * c) ≤ 1) :
    ⌊z⌋ = ⌊√2 * c⌋ := by
  let M : ℤ := ⌊√2 * c⌋ + 1
  have hx : 0 ≤ √2 * (c : ℝ) := by positivity
  have hM : √2 * (c : ℝ) < (M : ℝ) := by
    exact_mod_cast Int.lt_floor_add_one (√2 * (c : ℝ))
  have hM' : (M : ℝ) ≤ √2 * (c : ℝ) + 1 := by
    simpa [M] using add_le_add_right (Int.floor_le (√2 * (c : ℝ))) 1
  have hsq : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hroot : √(2 : ℝ) < 3 / 2 := by nlinarith
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hxsq : (√2 * (c : ℝ)) ^ 2 = 2 * (c : ℝ)^2 := by rw [mul_pow, hsq]
  have hsqint : (2 : ℤ) * (c : ℤ)^2 < M^2 := by
    have h := mul_self_lt_mul_self hx hM
    rw [← sq, ← sq, hxsq] at h
    exact_mod_cast h
  have hgapint : (2 : ℤ) * (c : ℤ)^2 + 1 ≤ M^2 := by omega
  have hgap : (2 : ℝ) * (c : ℝ)^2 + 1 ≤ (M : ℝ)^2 := by exact_mod_cast hgapint
  have hsum : (M : ℝ) + √2 * (c : ℝ) < 5 * c := by
    nlinarith [mul_lt_mul_of_pos_right hroot (show (0 : ℝ) < c by linarith)]
  apply Int.floor_eq_iff.mpr
  refine ⟨(Int.floor_le _).trans hlo, ?_⟩
  change z < (⌊√2 * (c : ℝ)⌋ : ℝ) + 1
  suffices z < (M : ℝ) by simpa [M] using this
  by_contra! hz
  have h₁ := mul_lt_mul_of_pos_left hsum (sub_pos.mpr hM)
  have h₂ := mul_le_mul_of_nonneg_right (sub_le_sub_right hz (√2 * (c : ℝ)))
      (show 0 ≤ 5 * (c : ℝ) by positivity)
  nlinarith only [h₁, h₂, herr, hgap, hxsq]

/-- An integral odd-prefix trace plus the estimated tail determines the actual next digit. -/
theorem digit_of_trace {b n c : ℕ} {K : ℤ} {E : ℝ} (hc : 0 < c)
    (htrace : (b : ℝ)^n * √2 = K + E) (hE : 0 ≤ E) (hE' : E < 1)
    (hlo : √2 * c ≤ b * E) (herr : (b * E - √2 * c) * (5 * c) ≤ 1) :
    radixBlock b n 1 (√2) = ⌊√2 * c⌋ := by
  rw [radixBlock_eq_floor_fract, pow_one, htrace, add_comm (K : ℝ),
      Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hE, hE'⟩]
  exact stable_floor hc hlo herr

/-- Integer square roots give an executable formula for the actual radix digits of √2. -/
theorem actual_digit (b n : ℕ) (hb : 2 ≤ b) :
    radixBlock b n 1 (√2) = ((Nat.sqrt (2 * (b ^ (n+1))^2) % b : ℕ) : ℤ) := by
  rw [radixBlock_eq_prefix_mod _ _ _ hb _ (Real.sqrt_nonneg _), pow_one]
  have hs : (b : ℝ)^(n+1) * √2 = √((2 * (b^(n+1))^2 : ℕ) : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq (by positivity)]
    ring
  rw [hs, Real.nat_floor_real_sqrt_eq_nat_sqrt]

example : [1, 3, 5, 7, 9, 11].map (fun n => radixBlock 6726 n 1 (√2)) =
    [2, 8, 28, 98, 356, 1306] := by
  simp only [actual_digit 6726 _ (by decide), List.map_cons, List.map_nil]
  norm_num

end DecimalBlocks.PellRadix
