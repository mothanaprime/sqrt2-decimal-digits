import DecimalBlocks.PrimeWindowThreePackets

namespace DecimalBlocks.PrimeWindowManyPackets

/-- Exact cancellations survive when changing the scalar for each *whole*
frequency fiber. The second lifting may merge old fibers. -/
theorem move_cancellations {ι κ F : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Field F] (label : ι → κ) (x : ι → F) (factor : κ → F)
    (fibers : ∀ a, (∑ i : ι, if label i=a then x i else 0)=0) :
    (∑ i : ι, factor (label i)*x i)=0 := by
  calc
    _ = ∑ i : ι, ∑ a : κ, if label i=a then factor a*x i else 0 := by simp
    _ = ∑ a : κ, ∑ i : ι, if label i=a then factor a*x i else 0 := Finset.sum_comm
    _ = ∑ a : κ, factor a * (∑ i : ι, if label i=a then x i else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> simp_all
    _ = 0 := by simp [fibers]

/-- Transport the actual exponential sums. Applied with exponents measured
in units of log 10, the offsets are the old and new grid frequencies. -/
theorem transport_exponential {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (label : ι → κ) (c v old newGrid : ι → ℝ) (offset : κ → ℝ)
    (shift : ∀ i, old i-newGrid i=offset (label i))
    (cancel : ∀ a, (∑ i : ι, if label i=a then c i*Real.exp (v i-old i) else 0)=0) :
    (∑ i : ι, c i*Real.exp (v i-newGrid i))=0 := by
  have term (i : ι) : c i*Real.exp (v i-newGrid i) =
      Real.exp (offset (label i)) * (c i*Real.exp (v i-old i)) := by
    rw [← shift i, ← mul_assoc, mul_comm (Real.exp _ ) (c i), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [term]
  exact move_cancellations label _ (fun a => Real.exp (offset a)) cancel

/-- Trace orthogonality singles out the rational coefficient of a normalized
radical basis vector. -/
theorem normalized_coordinate {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Algebra ℚ K] (tr : K →ₗ[ℚ] ℚ) (D : ℚ) (c : ι → ℚ)
    (X : ι → K) (a : ι)
    (orth : ∀ b, tr (X b / X a) = if b=a then D else 0) :
    tr ((∑ b, c b • X b) / X a) = D*c a := by
  rw [Finset.sum_div, map_sum]
  simp_rw [smul_div_assoc, map_smul, orth]
  simp [mul_ite, mul_comm]

/-- Multiplying consecutive moments by the coefficients of an isolating
polynomial eliminates every other Vandermonde column. -/
theorem extract_from_moments {ι ν F : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [Field F] (a : ι) (c : ν → F) (weight : ι → F)
    (basis : ν → ι → F) (y : ν → F) (normalizer : F)
    (moments : ∀ j, y j = ∑ i, weight i * basis j i)
    (isolates : ∀ i, (∑ j, c j * basis j i) = if i=a then normalizer else 0) :
    (∑ j, c j * y j) = weight a * normalizer := by
  simp_rw [moments, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : ι, weight i * (∑ j : ν, c j * basis j i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by simp [isolates, mul_ite]

/-- Clearing the small-prime multiplier gives b ≤ N; being prime to ten
excludes the endpoint N itself at every positive decimal scale. -/
theorem strict_decimal_denominator {b k : ℕ} (hk : 0<k) (hb : Nat.Coprime b 10)
    (hsq : b^2 < (10^k+1)^2) : b < 10^k := by
  have bound : b < 10^k+1 := by
    by_contra! h
    exact (not_le_of_gt hsq) (Nat.pow_le_pow_left h 2)
  have hten : 10 ∣ 10^k := dvd_pow_self 10 (Nat.ne_of_gt hk)
  by_contra! late
  have same : b=10^k := by omega
  have htenb : 10 ∣ b := same ▸ hten
  have one : 10 ∣ Nat.gcd b 10 := Nat.dvd_gcd htenb (dvd_refl 10)
  rw [hb.gcd_eq_one] at one
  omega

/-- A normalized primitive square is still nonzero after reduction at an
unramified prime. This is applied to the quotient by a squarefree polynomial. -/
theorem primitive_square {R : Type*} [CommRing R] [IsReduced R] {x : R} (hx : x ≠ 0) :
    x^2 ≠ 0 := by
  intro h
  exact hx ((isNilpotent_iff_eq_zero).mp ⟨2,h⟩)

/-- At a prime dividing the first field degree, rounding half of the
denominator exponent and the trace divisor cost at most three degree factors. -/
theorem trace_denominator {d v z : ℕ} (hd : 0<d) (hz : z ≤ d + (v+1)/2) :
    2*z ≤ 3*d+v := by omega

/-- An integer index difference smaller than one grid interval must vanish. -/
theorem same_wrapping_index {a b D n : ℤ} {q : ℝ} (hq : 0<q)
    (close : |((a-b-D*n : ℤ):ℝ)*q| < q) : a-b=D*n := by
  by_contra ne
  have nz : a-b-D*n ≠ 0 := sub_ne_zero.mpr ne
  have one : (1:ℤ) ≤ |a-b-D*n| := by
    rcases lt_or_gt_of_ne nz with neg | pos
    · rw [abs_of_neg neg]; omega
    · rw [abs_of_pos pos]; omega
  have rone : (1:ℝ) ≤ |((a-b-D*n : ℤ):ℝ)| := by exact_mod_cast one
  rw [abs_mul, abs_of_pos hq] at close
  exact (not_lt_of_ge (by simpa using mul_le_mul_of_nonneg_right rone hq.le)) close

end DecimalBlocks.PrimeWindowManyPackets
