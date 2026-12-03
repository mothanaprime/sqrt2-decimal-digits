import DecimalBlocks.ShiftedNormWordPrimes

namespace DecimalBlocks.ShiftedNormPrimePowerRuns

open DecimalBlocks.ShiftedNormWordPrimes

theorem same_root_forces_equality {p u v T Q : ℤ} {h : ℕ} (hp : Prime p)
    (root : p ∣ v-T*u) (unit : ¬p ∣ 2*(T*u))
    (left : p^h ∣ u^2-2*Q^2) (right : p^h ∣ v^2-2*(T*Q)^2)
    (short : |v-T*u| < p^h) : v=T*u := by
  have other : ¬p ∣ v+T*u := by
    intro h
    apply unit
    convert dvd_sub h root using 1
    ring
  have product : p^h ∣ (v-T*u)*(v+T*u) := by
    convert dvd_sub right (dvd_mul_of_dvd_right left (T^2)) using 1
    ring
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd
    (hp.pow_dvd_of_dvd_mul_right h other product) short)

theorem seven_run_identity (x : ℝ) (n d : ℕ) :
    numerator x 10 (n+d) 1 7 - (10:ℤ)^d * numerator x 10 n 1 7 =
    9 * radixBlock 10 n d x - 7*(10^d-1) := by
  simp [numerator, radixBlock]
  ring

/-- Equal oriented prime labels across a short interval force its actual
decimal word to be the integer with all digits seven. -/
theorem recognized_run (x : ℝ) (n d h : ℕ) (p : ℤ) (hp : Prime p)
    (Q : ℤ)
    (root : p ∣ numerator x 10 (n+d) 1 7 - 10^d*numerator x 10 n 1 7)
    (unit : ¬p ∣ 2*(10^d*numerator x 10 n 1 7))
    (left : p^h ∣ (numerator x 10 n 1 7)^2-2*Q^2)
    (right : p^h ∣ (numerator x 10 (n+d) 1 7)^2-2*(10^d*Q)^2)
    (cap : 7*((10:ℤ)^d-1) < p^h)
    (word_min : 0 ≤ radixBlock 10 n d x)
    (word_max : radixBlock 10 n d x < 10^d) :
    9*radixBlock 10 n d x = 7*(10^d-1) := by
  have delta := seven_run_identity x n d
  have size : |numerator x 10 (n+d) 1 7-10^d*numerator x 10 n 1 7| < p^h := by
    rw [delta,abs_lt]
    omega
  have eqn := same_root_forces_equality hp root unit left right size
  rw [eqn,sub_self] at delta
  omega

end DecimalBlocks.ShiftedNormPrimePowerRuns
