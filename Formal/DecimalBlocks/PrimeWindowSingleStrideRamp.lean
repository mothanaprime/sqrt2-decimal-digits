import DecimalBlocks.PrimeWindowRampFactors

namespace DecimalBlocks.PrimeWindowSingleStrideRamp

/-- One short successor suffices at a fixed prime stride: apply rational
separation to y=q*rho itself. The resulting denominator divides every
subsequent label difference in units of s. -/
theorem one_anchor_locks {u w d : ℕ} {M n c : ℤ} {y eps : ℝ} (hu : 0 < u)
    (short : ((u:ℝ)+w)*eps < 1) (anchor : |(u:ℝ)*y-M| ≤ eps)
    (other : |(w:ℝ)*y-n| ≤ eps)
    (reduced : IsCoprime (d:ℤ) c) (anchorFraction : (d:ℤ)*M=(u:ℤ)*c) :
    (d:ℤ)*n=(w:ℤ)*c ∧ d ∣ w := by
  have cross := PrimeWindowRampSieve.common_fraction anchor other short
  have scaled : (u:ℤ)*((d:ℤ)*n-(w:ℤ)*c)=0 := by
    linear_combination (w:ℤ)*anchorFraction - (d:ℤ)*cross
  have nz : (u:ℤ) ≠ 0 := by exact_mod_cast hu.ne'
  have exactCross := sub_eq_zero.mp ((mul_eq_zero.mp scaled).resolve_left nz)
  refine ⟨exactCross,?_⟩
  have divides : (d:ℤ) ∣ c*(w:ℤ) := ⟨n,by simpa [mul_comm] using exactCross.symm⟩
  exact_mod_cast reduced.dvd_of_dvd_mul_left divides

/-- Once q*rho is in lowest terms, a nonzero quantized discrepancy
requires the reduced denominator to be at least N/4. -/
theorem reduced_height {den d u N : ℕ} {A c : ℤ}
    (hden : 0 < den) (hd : 0 < d) (hu : 0 < u) (hN : 0 < N)
    (divides : d ∣ u) (shortDen : d < den) (cop : IsCoprime (den:ℤ) A)
    (error : |((A:ℝ)/den-c/d)| ≤ 4/((N:ℝ)*u)) : (N:ℝ) ≤ 4*den := by
  have diff := PrimeWindowRampSieve.larger_reduced_distinct (c := c) hd shortDen cop
  have bound := PrimeWindowRampSieve.denominator_height (q := 1) hden hd
    (by decide) hu hN divides diff (by simpa using error)
  simpa using bound

/-- The exponential and affine pieces of a single-stride ramp yield an
integer at every new index, with no factor q required in the numerator
of the linear correction. -/
theorem single_ramp_integral {a b V c : ℤ} (hb : b ≠ 0) (flat : b ∣ V^2)
    (q d n : ℕ) :
    ∃ m : ℤ, (m:ℚ) = (a:ℚ)/b*((1+(V:ℚ))^(q*d*n)-1) +
      (n:ℚ)*(c-(q:ℚ)*d*V*((a:ℚ)/b)) := by
  obtain ⟨k,hk⟩ := flat.trans (PrimeWindowRampSieve.binomial_remainder V (q*d*n))
  refine ⟨a*k + (n:ℤ)*c, ?_⟩
  have hk' : (1+(V:ℚ))^(q*d*n)-1-(q:ℚ)*d*n*V=(b:ℚ)*k := by exact_mod_cast hk
  have bn : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  linear_combination -(a:ℚ)*hk'

/-- In the two-label gcd bound the shared stride occurs to the first
power only, even when it divides the lift denominator. -/
theorem pay_stride_once {den q C D t u : ℕ}
    (first : den ∣ q*C*(10^t-1)) (second : den ∣ q*D*(10^u-1)) :
    den ∣ (q*C*D)*(10^(t.gcd u)-1) := by
  have left : den ∣ (q*C*D)*(10^t-1) := by
    obtain ⟨k,hk⟩ := first
    exact ⟨k*D,by linear_combination D*hk⟩
  have right : den ∣ (q*C*D)*(10^u-1) := by
    obtain ⟨k,hk⟩ := second
    exact ⟨k*C,by linear_combination C*hk⟩
  simpa [Nat.gcd_mul_left,Nat.pow_sub_one_gcd_pow_sub_one] using Nat.dvd_gcd left right

/-- A lower bound for the true normalized drift limits the entire label
span by using only the two endpoint intercepts. -/
theorem slope_bounds_span {n : ℕ} {C drift eps threshold : ℝ}
    (positive : 0 < threshold) (steep : threshold ≤ |drift|)
    (first : |C| ≤ eps) (last : |C+n*drift| ≤ eps) :
    (n:ℝ) ≤ (2*eps)/threshold := by
  apply (le_div_iff₀ positive).mpr
  have bound : |(n:ℝ)*drift| ≤ 2*eps := calc
    _ = |(C+n*drift)-C| := by congr 1; ring
    _ ≤ |C+n*drift|+|C| := abs_sub _ _
    _ ≤ _ := by linarith
  rw [abs_mul,Nat.abs_cast] at bound
  exact (mul_le_mul_of_nonneg_left steep (Nat.cast_nonneg n)).trans bound

/-- A strictly larger reduced denominator forces a nonzero drift of
at least one mesh, even at a single stride. -/
theorem one_mesh {den d : ℕ} {A c : ℤ} (hd : 0 < d) (large : d < den)
    (reduced : IsCoprime (den : ℤ) A) :
    1 / (den : ℝ) ≤ |(c : ℝ) - (d : ℝ) * ((A : ℝ) / den)| := by
  have hpos : 0 < (den : ℝ) := by exact_mod_cast lt_trans hd large
  have nz := PrimeWindowRampSieve.larger_reduced_distinct (c := c) hd large reduced
  have h : (1 : ℤ) ≤ |c * (den : ℤ) - A * (d : ℤ)| := by
    have pos := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm nz))
    omega
  have lower : (1 : ℝ) ≤ |(c : ℝ) * den - A * d| := by exact_mod_cast h
  have normalize : (c : ℝ) - (d : ℝ) * ((A : ℝ) / den) =
      ((c : ℝ) * den - A * d) / den := by field_simp; ring
  rw [normalize, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right lower hpos.le

end DecimalBlocks.PrimeWindowSingleStrideRamp
