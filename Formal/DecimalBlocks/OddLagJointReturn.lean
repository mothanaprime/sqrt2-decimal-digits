import Mathlib.Tactic

/-! The integer locking threshold and the arithmetic excess over the minimax
radius for two integer multiples of the same real number. -/

namespace DecimalBlocks.OddLagJointReturn

/-- Two nearby integer lifts must lie on the same rational line after the
multipliers are divided by their gcd and the common factor is absorbed in x. -/
theorem determinant_lock (m n p r : ℤ) (x u v : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (first : |(m:ℝ)*x-p| ≤ u) (second : |(n:ℝ)*x-r| ≤ v)
    (budget : (n:ℝ)*u + (m:ℝ)*v < 1) : n*p = m*r := by
  have mp : (0:ℝ) ≤ m := by exact_mod_cast hm
  have np : (0:ℝ) ≤ n := by exact_mod_cast hn
  have identity : (n:ℝ)*p-m*r = m*((n:ℝ)*x-r)-n*((m:ℝ)*x-p) := by ring
  have small : |(n:ℝ)*p-m*r| < 1 := by
    rw [identity]
    calc
      _ ≤ |(m:ℝ)*((n:ℝ)*x-r)| + |(n:ℝ)*((m:ℝ)*x-p)| := abs_sub _ _
      _ = (m:ℝ)*|(n:ℝ)*x-r| + n*|(m:ℝ)*x-p| := by
        rw [abs_mul, abs_mul, abs_of_nonneg mp, abs_of_nonneg np]
      _ ≤ (m:ℝ)*v + n*u := add_le_add
        (mul_le_mul_of_nonneg_left second mp) (mul_le_mul_of_nonneg_left first np)
      _ < 1 := by linarith
  have smallInt : |n*p-m*r| < (1:ℤ) := by exact_mod_cast small
  obtain ⟨low, high⟩ := abs_lt.mp smallInt
  omega

/-- The rational center after the determinant vanishes has denominator
dividing the common factor of the original multipliers. -/
theorem common_numerator (m n p r : ℤ) (cop : IsCoprime m n) (locked : n*p=m*r) :
    ∃ k : ℤ, p=m*k ∧ r=n*k := by
  obtain ⟨a,b,bez⟩ := cop
  refine ⟨a*p+b*r, ?_, ?_⟩
  · linear_combination -p*bez + b*locked
  · linear_combination -r*bez - a*locked

/-- At the crossing the two signed errors are t and -t. Moving by y incurs
at least the smaller slope times |y| on top of their common absolute size. -/
theorem minimax_excess (a b t y : ℝ) :
    |t| + min a b * |y| ≤ max |t+a*y| |-t+b*y| := by
  have left := le_max_left |t+a*y| |-t+b*y|
  have right := le_max_right |t+a*y| |-t+b*y|
  rcases le_total 0 t with ht | ht <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg ht, abs_of_nonneg hy]
    linarith [mul_le_mul_of_nonneg_right (min_le_left a b) hy, le_abs_self (t+a*y)]
  · rw [abs_of_nonneg ht, abs_of_nonpos hy]
    linarith [mul_le_mul_of_nonneg_right (min_le_right a b) (neg_nonneg.mpr hy),
      neg_le_abs (-t+b*y)]
  · rw [abs_of_nonpos ht, abs_of_nonneg hy]
    linarith [mul_le_mul_of_nonneg_right (min_le_right a b) hy, le_abs_self (-t+b*y)]
  · rw [abs_of_nonpos ht, abs_of_nonpos hy]
    linarith [mul_le_mul_of_nonneg_right (min_le_left a b) (neg_nonneg.mpr hy),
      neg_le_abs (t+a*y)]

/-- Alternating quotient (X^(2k+1)+1)/(X+1), defined polynomially. -/
def oddQuot {K : Type*} [CommRing K] (x : K) : ℕ → K
  | 0 => 1
  | k+1 => x^2 * oddQuot x k + (1-x)

theorem oddQuot_factor {K : Type*} [CommRing K] (x : K) (k : ℕ) :
    (x+1)*oddQuot x k = x^(2*k+1)+1 := by
  induction k with
  | zero => simp [oddQuot]
  | succ k ih =>
    have exp : 2*(k+1)+1 = (2*k+1)+2 := by omega
    rw [oddQuot, exp, pow_add]
    linear_combination x^2*ih

theorem oddQuot_at_neg_one {K : Type*} [CommRing K] (k : ℕ) :
    oddQuot (-1 : K) k = 2*(k : K)+1 := by
  induction k with
  | zero => simp [oddQuot]
  | succ k ih => rw [oddQuot, ih, Nat.cast_succ]; ring

theorem oddQuot_at_one {K : Type*} [CommRing K] (k : ℕ) :
    oddQuot (1 : K) k = 1 := by
  induction k with
  | zero => simp [oddQuot]
  | succ k ih => simp [oddQuot, ih]

/-- After reduction modulo M, a base congruent to -1 makes the quotient
equal the odd exponent. This applies to all prime powers dividing M at once. -/
theorem oddQuot_mod {M : ℕ} (x : ℤ) (k : ℕ) (hx : (x : ZMod M) = -1) :
    ((oddQuot x k : ℤ) : ZMod M) = 2*(k : ZMod M)+1 := by
  have cast_eq (j : ℕ) : ((oddQuot x j : ℤ) : ZMod M) = oddQuot (x : ZMod M) j := by
    induction j with
    | zero => simp [oddQuot]
    | succ j ih => simp [oddQuot, ih]
  rw [cast_eq, hx, oddQuot_at_neg_one]

/-- Once the common gcd has at least two spacing units between distinct
odd lags, the two-lag norm estimate excludes the upper range 9d ≥ j+C. -/
theorem two_lag_upper_exclusion (d e g j C : ℕ)
    (ordered : d < e) (spacing : d+2*g ≤ e) (norm : 9*e ≤ j+C+2*g) :
    9*d < j+C := by omega

end DecimalBlocks.OddLagJointReturn
