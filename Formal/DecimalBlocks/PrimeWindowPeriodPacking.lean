import DecimalBlocks.PrimeWindowNormalizedPhase

namespace DecimalBlocks.PrimeWindowPeriodPacking

open Finset

/-- The consecutive gaps of a finite increasing sequence fill its span. -/
theorem adjacent_gaps_sum (n : ℕ → ℕ) (m : ℕ)
    (increasing : ∀ j < m, n j < n (j+1)) :
    (∑ j ∈ range m, (n (j+1) - n j)) + n 0 = n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (fun j hj => increasing j (Nat.lt_succ_of_lt hj))
    have step := increasing m (Nat.lt_succ_self m)
    rw [sum_range_succ]
    omega

/-- A fixed divisor of selected nonzero gaps charges its full size against
the span at each selected edge. This holds for an arbitrary subset of edges. -/
theorem divisible_gaps_bound (n : ℕ → ℕ) (m p : ℕ) (edges : Finset ℕ)
    (increasing : ∀ j < m, n j < n (j+1))
    (inside : edges ⊆ range m)
    (divides : ∀ j ∈ edges, p ∣ n (j+1) - n j) :
    edges.card * p ≤ n m - n 0 := by
  have charged : edges.card * p ≤ ∑ j ∈ range m, (n (j+1) - n j) := calc
    edges.card * p = ∑ _j ∈ edges, p := by simp
    _ ≤ ∑ j ∈ edges, (n (j+1) - n j) := by
      apply sum_le_sum
      intro j hj
      exact Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing j (mem_range.mp (inside hj))))
        (divides j hj)
    _ ≤ _ := sum_le_sum_of_subset inside
  have span := adjacent_gaps_sum n m increasing
  omega

/-- A sufficiently narrow common error interval identifies two rational
numbers with bounded positive denominators. Signed numerators are allowed. -/
theorem rational_band_unique {a b : ℤ} {Q R B : ℕ} {x ε : ℝ}
    (hQ : 0 < Q) (hR : 0 < R) (hQB : Q ≤ B) (hRB : R ≤ B)
    (ha : |(a : ℝ)/Q - x| ≤ ε) (hb : |(b : ℝ)/R - x| ≤ ε)
    (narrow : 2 * ε < 1 / ((B : ℝ) * B)) : a * (R : ℤ) = b * (Q : ℤ) := by
  by_contra distinct
  have mesh := PrimeWindowNormalizedPhase.farey_lcm hQ hR distinct
  have hdiv : Q.lcm R ∣ Q * R :=
    Nat.lcm_dvd (dvd_mul_right Q R) (dvd_mul_left R Q)
  have lm : Q.lcm R ≤ B * B :=
    (Nat.le_of_dvd (Nat.mul_pos hQ hR) hdiv).trans (Nat.mul_le_mul hQB hRB)
  have lmr : (Q.lcm R : ℝ) ≤ (B : ℝ) * B := by exact_mod_cast lm
  have lpos : (0 : ℝ) < Q.lcm R := by exact_mod_cast Nat.lcm_pos hQ hR
  have inv := one_div_le_one_div_of_le lpos lmr
  have close := abs_sub_le ((a : ℝ)/Q) x ((b : ℝ)/R)
  rw [abs_sub_comm x ((b : ℝ)/R)] at close
  linarith

/-- If a collection has total mass above a constant times the harmonic
weight, one period carries more than its share after multiplying by the period. -/
theorem exists_weighted_period (periods : Finset ℕ) (mass : ℕ → ℝ) (cut : ℝ)
    (positive : ∀ p ∈ periods, 0 < p)
    (large : cut * (∑ p ∈ periods, (1 : ℝ)/p) < ∑ p ∈ periods, mass p) :
    ∃ p ∈ periods, cut < mass p * p := by
  by_contra! small
  apply (not_le_of_gt large)
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have pos : (0 : ℝ) < p := by exact_mod_cast positive p hp
  have h := (le_div_iff₀ pos).mpr (small p hp)
  simpa [div_eq_mul_inv] using h


/-- A nonintegral rational has at least one denominator unit of separation
from both endpoints of its integer cell. -/
theorem floor_eq_of_rational_band {A : ℤ} {Q : ℕ} {y : ℝ}
    (hQ : 0 < Q) (off : ¬(Q : ℤ) ∣ A)
    (near : |y - (A : ℝ)/Q| < 1 / (Q : ℝ)) : ⌊y⌋ = ⌊(A : ℝ)/Q⌋ := by
  let n := ⌊(A : ℝ)/Q⌋
  have qr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have box := Int.floor_eq_iff.mp (show ⌊(A : ℝ)/Q⌋ = n from rfl)
  have low : n * (Q : ℤ) ≤ A := by exact_mod_cast (le_div_iff₀ qr).mp box.1
  have high : A < (n+1) * (Q : ℤ) := by exact_mod_cast (div_lt_iff₀ qr).mp box.2
  have ne : n * (Q : ℤ) ≠ A := by
    intro eq
    exact off ⟨n, by simpa [mul_comm] using eq.symm⟩
  have lo' : (n : ℝ) * Q + 1 ≤ A := by
    exact_mod_cast (show n * (Q : ℤ) + 1 ≤ A by omega)
  have hi' : (A : ℝ) + 1 ≤ ((n : ℝ)+1) * Q := by
    exact_mod_cast (show A + 1 ≤ (n+1) * (Q : ℤ) by omega)
  obtain ⟨left, right⟩ := abs_lt.mp near
  have l := mul_lt_mul_of_pos_right left qr
  have r := mul_lt_mul_of_pos_right right qr
  field_simp [qr.ne'] at l r
  change ⌊y⌋ = n
  apply Int.floor_eq_iff.mpr
  exact ⟨(le_of_mul_le_mul_right (by linarith : (n : ℝ)*Q ≤ y*Q) qr),
    (lt_of_mul_lt_mul_right (by linarith : y*Q < ((n : ℝ)+1)*Q) qr.le)⟩

/-- A reduced rational of denominator greater than one and coprime to ten
never falls on any decimal grid, including with a negative numerator. -/
theorem rational_off_decimal_grid {Q : ℕ} {a : ℤ}
    (hQ : 1 < Q) (base : Q.Coprime 10) (reduced : Q.Coprime a.natAbs) (L : ℕ) :
    ¬ (Q : ℤ) ∣ (10 : ℤ)^L * a := by
  intro divides
  have dn : Q ∣ (10 : ℕ)^L * a.natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp divides
  have cop := (base.pow_right L).mul_right reduced
  have one : Q = 1 := (Nat.gcd_eq_left dn).symm.trans cop
  omega

/-- Decimal prefixes agree at the strict one-grid-unit error threshold. -/
theorem decimal_prefix_stable {Q : ℕ} {a : ℤ} {x : ℝ}
    (hQ : 1 < Q) (base : Q.Coprime 10) (reduced : Q.Coprime a.natAbs) (L : ℕ)
    (near : |x - (a : ℝ)/Q| < 1 / ((Q : ℝ) * 10^L)) :
    ⌊(10 : ℝ)^L*x⌋ = ⌊(10 : ℝ)^L*((a : ℝ)/Q)⌋ := by
  have qpos : 0 < Q := by omega
  have qr : (0 : ℝ) < Q := by exact_mod_cast qpos
  have pos : (0 : ℝ) < 10^L := by positivity
  have eq : ((((10 : ℤ)^L * a : ℤ) : ℝ) / Q) =
      (10 : ℝ)^L * ((a : ℝ)/Q) := by push_cast; ring
  rw [← eq]
  apply floor_eq_of_rational_band qpos (rational_off_decimal_grid hQ base reduced L)
  rw [eq, ← mul_sub, abs_mul, abs_of_pos pos]
  calc
    (10 : ℝ)^L * |x - (a : ℝ)/Q| < 10^L * (1 / ((Q : ℝ) * 10^L)) :=
      mul_lt_mul_of_pos_left near pos
    _ = 1 / (Q : ℝ) := by field_simp; ring

/-- The integer congruence for a period makes the rational decimal tail
repeat from every position, including position zero. -/
theorem rational_decimal_tail_period {Q : ℕ} {a : ℤ} (hQ : 0 < Q) (p i : ℕ)
    (period : (Q : ℤ) ∣ ((10 : ℤ)^p-1)*a) :
    Int.fract ((10 : ℝ)^(i+p) * ((a : ℝ)/Q)) =
      Int.fract ((10 : ℝ)^i * ((a : ℝ)/Q)) := by
  obtain ⟨m, hm⟩ := period
  have hr : ((10 : ℝ)^p-1)*(a : ℝ) = (Q : ℝ)*m := by exact_mod_cast hm
  have qr : (0 : ℝ) < Q := by exact_mod_cast hQ
  apply Int.fract_eq_fract.mpr
  refine ⟨(10 : ℤ)^i*m, ?_⟩
  push_cast
  rw [pow_add]
  field_simp [qr.ne']
  linear_combination (10 : ℝ)^i * hr

/-- Reading the next decimal digit from either periodic tail gives the same
integer. The index `i` counts digits skipped before this digit. -/
theorem rational_decimal_digit_period {Q : ℕ} {a : ℤ} (hQ : 0 < Q) (p i : ℕ)
    (period : (Q : ℤ) ∣ ((10 : ℤ)^p-1)*a) :
    ⌊10 * Int.fract ((10 : ℝ)^(i+p) * ((a : ℝ)/Q))⌋ =
      ⌊10 * Int.fract ((10 : ℝ)^i * ((a : ℝ)/Q))⌋ := by
  rw [rational_decimal_tail_period hQ p i period]

/-- Near an integer the first decimal block is on one of the two sides of
the grid boundary, giving a block of zeroes or a block of nines. -/
theorem decimal_prefix_near_integer {x : ℝ} (m : ℤ) (L : ℕ)
    (near : |x - m| < 1/(10 : ℝ)^L) :
    ⌊(10 : ℝ)^L*x⌋ = (10 : ℤ)^L*m-1 ∨ ⌊(10 : ℝ)^L*x⌋ = (10 : ℤ)^L*m := by
  have pos : (0 : ℝ) < 10^L := by positivity
  have dist := mul_lt_mul_of_pos_left near pos
  rw [← abs_of_pos pos, ← abs_mul, mul_sub, abs_of_pos pos] at dist
  have unit : (10 : ℝ)^L * (1/10^L) = 1 := by field_simp
  rw [unit] at dist
  obtain ⟨lo, hi⟩ := abs_lt.mp dist
  by_cases below : (10 : ℝ)^L*x < 10^L*m
  · left
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  · right
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith

end DecimalBlocks.PrimeWindowPeriodPacking
