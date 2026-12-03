import Mathlib.Tactic

namespace DecimalBlocks.IntegerTailSupport

/-- At a positive coefficient either the earlier integer tail is positive
or the later one is negative. -/
theorem positive_coefficient {b c prev next : ℤ} (hb : 0 < b)
    (hc : 0 < c) (h : b * prev = c + next) :
    0 < prev ∨ next < 0 := by
  by_cases hp : 0 < prev
  · exact Or.inl hp
  · have hle := mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt hp)
    exact Or.inr (by omega)

/-- On nonnegative coefficients, a positive tail propagates left and
a negative tail propagates right. -/
theorem propagate {b c prev next : ℤ} (hb : 0 < b)
    (hc : 0 ≤ c) (h : b * prev = c + next) :
    (0 < next → 0 < prev) ∧ (prev < 0 → next < 0) := by
  constructor
  · intro hn
    exact (mul_pos_iff_of_pos_left hb).mp (h ▸ add_pos_of_nonneg_of_pos hc hn)
  · intro hp
    have hneg := mul_neg_of_pos_of_neg hb hp
    omega

/-- Clipping at one records zero tails while leaving every nonzero
integer magnitude unchanged. -/
def clipped (z : ℤ) : ℤ := max 1 |z|

theorem clipped_pos (z : ℤ) : 0 < clipped z :=
  lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (le_max_left _ _)

/-- A nonzero starting tail earns a factor of the radix in a single
step. No sign or size restriction on the coefficient is required. -/
theorem charge_step {b c prev next : ℤ} (hb : 0 ≤ b)
    (h : b * prev = c + next) :
    b ^ (if prev = 0 then 0 else 1 : ℕ) * clipped prev ≤
      (1 + |c|) * clipped next := by
  have hone : 1 ≤ clipped next := le_max_left _ _
  have hnext : |next| ≤ clipped next := le_max_right _ _
  have hcost : |c| ≤ |c| * clipped next := by
    simpa using mul_le_mul_of_nonneg_left hone (abs_nonneg c)
  by_cases hp : prev = 0
  · subst prev
    simp only [if_pos, pow_zero, one_mul]
    have hz : clipped 0 = 1 := by norm_num [clipped]
    rw [hz, add_mul, one_mul]
    linarith [abs_nonneg c]
  · have habs : 1 ≤ |prev| := by have := abs_pos.mpr hp; omega
    have hpclip : clipped prev = |prev| := max_eq_right habs
    rw [if_neg hp, pow_one, hpclip, ← abs_of_nonneg hb, ← abs_mul, h]
    calc
      |c + next| ≤ |c| + |next| := abs_add_le _ _
      _ ≤ (1 + |c|) * clipped next := by rw [add_mul, one_mul]; linarith

/-- Multiplication along a finite interval counts each nonzero tail
once and leaves only the two endpoint magnitudes. -/
theorem charge_prefix {b : ℤ} (hb : 0 ≤ b) (c t : ℕ → ℤ)
    (rec : ∀ j, b * t j = c j + t (j+1)) (n : ℕ) :
    b ^ (∑ j ∈ Finset.range n, if t j = 0 then 0 else 1 : ℕ) * clipped (t 0) ≤
      (∏ j ∈ Finset.range n, (1 + |c j|)) * clipped (t n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let q := b ^ (if t n = 0 then 0 else 1 : ℕ)
    let P := ∏ j ∈ Finset.range n, (1 + |c j|)
    have hq : 0 ≤ q := pow_nonneg hb _
    have hP : 0 ≤ P := Finset.prod_nonneg (fun j _ => by positivity)
    have hs : q * clipped (t n) ≤ (1 + |c n|) * clipped (t (n+1)) :=
      charge_step hb (rec n)
    rw [Finset.sum_range_succ, pow_add, Finset.prod_range_succ]
    calc
      _ = q * (b ^ (∑ j ∈ Finset.range n, if t j = 0 then 0 else 1 : ℕ)
            * clipped (t 0)) := by dsimp [q]; ring
      _ ≤ q * (P * clipped (t n)) := mul_le_mul_of_nonneg_left ih hq
      _ = P * (q * clipped (t n)) := by ring
      _ ≤ P * ((1 + |c n|) * clipped (t (n+1))) := mul_le_mul_of_nonneg_left hs hP
      _ = _ := by dsimp [P]; ring

/-- A nonzero real denominator permits the usual exact telescoping factor. -/
theorem scaled_tail_ratio {b c prev next : ℝ} (hn : next ≠ 0)
    (h : b * prev = c + next) :
    b * prev = next * (1 + c / next) := by
  rw [h]
  field_simp
  ring

/-- An integral tail cannot equal the constant reference value c/(b-1)
when its numerator is not divisible by b-1. -/
theorem centered_tail_ne_zero {b c : ℤ} (hc : ¬ (b-1) ∣ c) (t : ℤ) :
    (b-1)*t - c ≠ 0 := by
  intro hz
  exact hc ⟨t, (sub_eq_zero.mp hz).symm⟩

/-- Subtracting a constant digit reference preserves the base and replaces
each coefficient by its scaled difference from c. -/
theorem centered_tail_step {b a prev next : ℤ} (c : ℤ) (h : b*prev = a + next) :
    b*((b-1)*prev-c) = (b-1)*(a-c) + ((b-1)*next-c) := by
  linear_combination (b-1)*h

end DecimalBlocks.IntegerTailSupport
