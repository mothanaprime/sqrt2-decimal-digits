import Mathlib.Tactic

/-! Two hits separated by one grid spacing both leave the interior word
cylinder at the next block. The half-open endpoints matter for the upper hit. -/

namespace DecimalBlocks.WordHitSwitch

def hit (M a x : ℝ) : Prop := a ≤ M * x ∧ M * x < a + 1

theorem next_ranges {M a x y : ℝ} (hM : 1 < M)
    (hx : hit M a x) (hy : hit M a y) (hsep : 1 / (M + 1) ≤ y - x) :
    (0 ≤ M * x - a ∧ M * x - a < 1 / (M + 1)) ∧
    (1 - 1 / (M + 1) ≤ M * y - a ∧ M * y - a < 1) := by
  have hp : 0 < M := by linarith
  have hi : M * (1 / (M + 1)) = 1 - 1 / (M + 1) := by
    field_simp
  have hd := mul_le_mul_of_nonneg_left hsep hp.le
  rw [hi] at hd
  obtain ⟨xl,xu⟩ := hx
  obtain ⟨yl,yu⟩ := hy
  constructor <;> constructor <;> linarith

theorem both_leave {M a x y : ℝ} (hM : 1 < M)
    (ha : 1 ≤ a) (hb : a ≤ M - 2)
    (hx : hit M a x) (hy : hit M a y) (hsep : 1 / (M + 1) ≤ y - x) :
    ¬ hit M a (M * x - a) ∧ ¬ hit M a (M * y - a) := by
  obtain ⟨⟨_,hl⟩,hu,_⟩ := next_ranges hM hx hy hsep
  have hp : 0 < M := by linarith
  have hi : M * (1 / (M + 1)) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < M + 1)]
    linarith
  have hl' := mul_lt_mul_of_pos_left hl hp
  have hu' := mul_le_mul_of_nonneg_left hu hp.le
  constructor
  · rintro ⟨h,_⟩
    linarith
  · rintro ⟨_,h⟩
    linarith

theorem switch_bound {M a x y : ℝ} (hM : 1 < M)
    (ha : 1 ≤ a) (hb : a ≤ M - 2) (hx : hit M a x) (hy : hit M a y) :
    |(M + 1) * (M * (x - a / (M - 1)) - (y - a / (M - 1)))| < M + 1 := by
  have hid : M * (x - a / (M - 1)) - (y - a / (M - 1)) = M * x - a - y := by
    have h := div_mul_cancel₀ a (sub_ne_zero.mpr hM.ne')
    linarith
  obtain ⟨xl,xu⟩ := hx
  obtain ⟨yl,yu⟩ := hy
  have hp : 0 < M := by linarith
  have yl' : 0 < y := (mul_pos_iff_of_pos_left hp).mp (by linarith)
  have yu' : y < 1 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hp.le
    linarith
  rw [hid, abs_mul, abs_of_pos (by linarith : 0 < M + 1)]
  exact (mul_lt_mul_of_pos_left (abs_lt.mpr ⟨by linarith, by linarith⟩ :
    |M * x - a - y| < 1) (by linarith : 0 < M + 1)).trans_eq (mul_one _)

/-- A pair of compatible phase differences determines at most one integer
carry, including the critical case q = b + 1. -/
theorem unique_carry {b q u v : ℝ} {m : ℤ} (hb : 0 < b)
    (hq : b + 1 ≤ q) (hu : |u| < 1 / q) (hv : |v| < 1 / q)
    (hm : (m : ℝ) = b * u - v) : m = 0 := by
  have hq' : 0 < q := by linarith
  have h : |(m : ℝ)| < 1 := by
    rw [hm]
    calc
      _ ≤ |b * u| + |v| := abs_sub _ _
      _ < b * (1 / q) + 1 / q := by
        rw [abs_mul, abs_of_pos hb]
        exact add_lt_add (mul_lt_mul_of_pos_left hu hb) hv
      _ = (b + 1) / q := by ring
      _ ≤ 1 := (div_le_one hq').2 hq
  have hi : |m| < 1 := by exact_mod_cast h
  rw [abs_lt] at hi
  omega

/-- The three separate bounds on the quadratic, linear and final terms
give the explicit square-root estimate on one chain. -/
theorem chain_bound {n s quadratic linear tail : ℝ}
    (hs : 0 ≤ s) (ht : n ≤ quadratic + linear + tail)
    (hq : 9 * quadratic ≤ 37 * s ^ 2) (hl : 9 * linear ≤ 46 * s)
    (he : 9 * tail ≤ 37) :
    3 * Real.sqrt n ≤ Real.sqrt 37 * (s + 1) := by
  have hr : 0 ≤ Real.sqrt 37 * (s + 1) := by positivity
  by_cases hn : 0 ≤ n
  · have heq : (Real.sqrt 37 * (s + 1)) ^ 2 = 37 * (s + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sq_sqrt hn]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hn), mul_zero]
    exact hr

end DecimalBlocks.WordHitSwitch
