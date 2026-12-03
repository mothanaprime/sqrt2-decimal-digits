import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Prime-stride Fourier averaging: the finite common-resonance alternative
and the packing of nonzero temporal frequencies. -/
namespace DecimalBlocks.PrimeStrideSpectrum

open Finset

/-- The rectangular Fourier multiplier is bounded both trivially and by the
reciprocal distance of its phase from one, in multiplicative form. -/
theorem geom_kernel_bounds (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖∑ t ∈ range n, z ^ t‖ ≤ n ∧
    ‖∑ t ∈ range n, z ^ t‖ * ‖z-1‖ ≤ 2 := by
  constructor
  · calc
      _ ≤ ∑ t ∈ range n, ‖z ^ t‖ := norm_sum_le _ _
      _ = n := by simp [norm_pow, hz]
  · calc
      _ = ‖z ^ n - 1‖ := by rw [← norm_mul, geom_sum_mul]
      _ ≤ ‖z ^ n‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, hz]; norm_num

/-- For the even length used to cover the unweighted lags, the multiplier
vanishes exactly where the nearest numerator switches between zero and nonzero. -/
theorem even_kernel_half (r : ℕ) :
    (∑ t ∈ range (2*r), (-1:ℂ)^t) = 0 := by
  have h := geom_sum_mul (-1:ℂ) (2*r)
  rw [pow_mul] at h
  norm_num at h ⊢

/-- Two inner fractions on distinct prime grids have nonzero integer
determinant. Negative frequencies are covered by symmetry. -/
theorem distinct_prime_det {p q a b : ℕ} (hp : p.Prime) (hpq : p ≠ q)
    (hq : q.Prime) (ha : 0 < a) (hap : a < p) :
    (a:ℤ)*q ≠ (b:ℤ)*p := by
  intro eq
  have hh : a*q = b*p := by exact_mod_cast eq
  have dh : p ∣ a*q := ⟨b, hh.trans (Nat.mul_comm b p)⟩
  rcases hp.dvd_mul.mp dh with d|d
  · exact (Nat.not_dvd_of_pos_of_lt ha hap) d
  · rcases hq.eq_one_or_self_of_dvd p d with e|e
    · exact hp.ne_one e
    · exact hpq e

/-- A Farey gap at bounded height; the estimate uses the actual upper
bound Q, allowing the frequencies and their numerators to vary. -/
theorem resonance_gap {p q : ℕ} {a b : ℤ} {Q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpQ : (p:ℝ) ≤ Q) (hqQ : (q:ℝ) ≤ Q)
    (hne : a*q ≠ b*p) :
    1 ≤ Q^2 * |(a:ℝ)/p - (b:ℝ)/q| := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have det : (1:ℤ) ≤ |a*q-b*p| := by
    have h : a*q-b*p ≠ 0 := sub_ne_zero.mpr hne
    have h' : 0 < |a*q-b*p| := abs_pos.mpr h
    omega
  have det' : (1:ℝ) ≤ |(a:ℝ)*q-(b:ℝ)*p| := by exact_mod_cast det
  have fac : (a:ℝ)*q-(b:ℝ)*p = (p*q)*((a:ℝ)/p-(b:ℝ)/q) := by
    field_simp
    ring
  rw [fac, abs_mul, abs_of_pos (mul_pos hp' hq')] at det'
  have product : (p:ℝ)*q ≤ Q^2 := by
    rw [sq]; exact mul_le_mul hpQ hqQ hq'.le (hp'.le.trans hpQ)
  exact det'.trans (mul_le_mul_of_nonneg_right product (abs_nonneg _))

/-- Count the primes that can produce a nonzero resonance in one prescribed
interval. With w = 2*u/Q, the right side is at most 1 + 4*u*Q. -/
theorem prime_resonance_count (P : Finset ℕ) (a : ℕ → ℕ) {θ w Q : ℝ}
    (prime : ∀ q ∈ P, q.Prime) (upper : ∀ q ∈ P, (q:ℝ) ≤ Q)
    (inner : ∀ q ∈ P, 0 < a q ∧ a q < q)
    (close : ∀ q ∈ P, |(a q:ℝ) / q - θ| ≤ w) :
    P.card ≤ ⌊2*w*Q^2⌋₊ + 1 := by
  classical
  let y := fun (q : ℕ) => (a q:ℝ) / q
  let v := fun q => (y q - θ + w) * Q^2
  let code := fun q => ⌊v q⌋₊
  have bounds (q : ℕ) (hq : q ∈ P) : 0 ≤ v q ∧ v q ≤ 2*w*Q^2 := by
    obtain ⟨l,h⟩ := abs_le.mp (close q hq)
    change -w ≤ y q - θ at l
    change y q - θ ≤ w at h
    exact ⟨mul_nonneg (by linarith) (sq_nonneg Q),
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Q)⟩
  have counts : P.card ≤ (range (⌊2*w*Q^2⌋₊ + 1)).card := by
    apply card_le_card_of_injOn code
    · intro q hq
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (bounds q hq).2))
    · intro p hp q hq eq
      by_contra neq
      have gap := resonance_gap (prime p hp).pos (prime q hq).pos
        (upper p hp) (upper q hq)
        (distinct_prime_det (prime p hp) neq (prime q hq) (inner p hp).1 (inner p hp).2 (b:=a q))
      push_cast at gap
      change 1 ≤ Q^2*|y p-y q| at gap
      have scaled : 1 ≤ |v p-v q| := by
        have e : v p-v q = (y p-y q)*Q^2 := by dsimp [v]; ring
        rw [e,abs_mul,abs_of_nonneg (sq_nonneg Q),mul_comm]
        exact gap
      have p1 := Nat.floor_le (bounds p hp).1
      have q1 := Nat.floor_le (bounds q hq).1
      have p2 := Nat.lt_floor_add_one (v p)
      have q2 := Nat.lt_floor_add_one (v q)
      change ⌊v p⌋₊ = ⌊v q⌋₊ at eq
      rw [eq] at p1 p2
      have le : |v p-v q| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
      linarith
  simpa using counts

end DecimalBlocks.PrimeStrideSpectrum
