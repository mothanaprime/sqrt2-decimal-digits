import Mathlib.Tactic

namespace DecimalBlocks.HankelCarry

open Finset

/-- An integral carry cannot stay bounded through L successive decimal shifts
unless all L+1 values vanish. Only the final value needs a bound. -/
theorem bounded_zero (e : ℕ → ℤ) (L : ℕ)
    (step : ∀ i < L, e (i+1) = 10 * e i) (small : |e L| < 10^L) :
    ∀ i ≤ L, e i = 0 := by
  have form : ∀ i ≤ L, e i = 10^i * e 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [step i (by omega), ih (by omega), pow_succ]
      ring
  rw [form L le_rfl, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 10^L)] at small
  have tiny : |e 0| < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℤ) ≤ 10^L)
    simpa using small
  rw [abs_lt] at tiny
  intro i hi
  rw [form i hi, show e 0 = 0 by omega, mul_zero]

/-- Coefficients of X times B. -/
def shifted (b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => b i

/-- Coefficients of (X-10)B. -/
def diff (b : ℕ → ℤ) (i : ℕ) := shifted b i - 10*b i

def mass (d : ℕ) (b : ℕ → ℤ) := ∑ i ∈ range d, |b i|

def row (d : ℕ) (b x : ℕ → ℤ) (t : ℕ) := ∑ i ∈ range d, b i * x (t+i)

/-- B has d coefficient slots and is padded with a final zero. -/
theorem mass_diff (d : ℕ) (b : ℕ → ℤ) (pad : b d = 0) :
    9 * mass d b ≤ mass (d+1) (diff b) := by
  have h : 10 * mass (d+1) b ≤ mass (d+1) (diff b) + mass (d+1) (shifted b) := by
    unfold mass
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have z := abs_add_le (shifted b i - 10*b i) (-shifted b i)
    rw [show shifted b i - 10*b i + -shifted b i = -(10*b i) by ring,
      abs_neg, abs_mul, abs_neg] at z
    norm_num at z
    exact z
  have left : mass (d+1) b = mass d b := by
    simp [mass, sum_range_succ, pad]
  have right : mass (d+1) (shifted b) = mass d b := by
    unfold mass
    rw [sum_range_succ']
    simp [shifted]
  rw [left, right] at h
  omega

theorem row_diff (d : ℕ) (b x : ℕ → ℤ) (pad : b d = 0) (t : ℕ) :
    row (d+1) (diff b) x t = row d b x (t+1) - 10 * row d b x t := by
  have left : row (d+1) (shifted b) x t = row d b x (t+1) := by
    unfold row
    rw [sum_range_succ']
    simp [shifted, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have right : row (d+1) b x t = row d b x t := by
    simp [row, sum_range_succ, pad]
  rw [← left, ← right]
  unfold row diff
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]

theorem row_bound (d : ℕ) (b x : ℕ → ℤ) (digits : ∀ i, |x i| ≤ 9) (t : ℕ) :
    |row d b x t| ≤ 9 * mass d b := by
  unfold row mass
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul, mul_comm 9]
  exact mul_le_mul_of_nonneg_left (digits _) (abs_nonneg _)

/-- Dividing an annihilating filter by X-10 preserves all tested shifts
and adds one more shift. The quotient also has at most a ninth of the mass. -/
theorem strip (d L : ℕ) (b x : ℕ → ℤ) (pad : b d = 0)
    (digits : ∀ i, |x i| ≤ 9) (small : mass (d+1) (diff b) < 10^L)
    (kills : ∀ t < L, row (d+1) (diff b) x t = 0) :
    (∀ t ≤ L, row d b x t = 0) ∧ 9 * mass d b ≤ mass (d+1) (diff b) := by
  have h := mass_diff d b pad
  refine ⟨bounded_zero (row d b x) L ?_ ((row_bound d b x digits L).trans h |>.trans_lt small), h⟩
  intro i hi
  exact sub_eq_zero.mp (by rw [← row_diff d b x pad, kills i hi])

end DecimalBlocks.HankelCarry
