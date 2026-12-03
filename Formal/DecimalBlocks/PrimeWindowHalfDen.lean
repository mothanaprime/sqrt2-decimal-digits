import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GeomSum

namespace DecimalBlocks.PrimeWindowHalfDen

/-- Round every prime multiplicity up after halving it. -/
private noncomputable def halfFactors (b : ℕ) : ℕ →₀ ℕ :=
  b.factorization.mapRange (fun e => (e+1)/2) (by decide)

private theorem supported_on_primes (b p : ℕ) (hp : p ∈ (halfFactors b).support) :
    p.Prime := by
  apply Nat.prime_of_mem_primeFactors (n := b)
  by_contra outside
  have zero : b.factorization p = 0 := by
    by_contra ne
    exact outside (Finsupp.mem_support_iff.mpr ne)
  have nonzero := Finsupp.mem_support_iff.mp hp
  simp [halfFactors, zero] at nonzero

/-- The smallest positive integer whose square is divisible by b, for b>0. -/
noncomputable def halfDen (b : ℕ) : ℕ := (halfFactors b).prod (· ^ ·)

theorem halfDen_pos (b : ℕ) : 0 < halfDen b := by
  apply Nat.prod_pow_pos_of_zero_not_mem_support
  intro h
  exact Nat.not_prime_zero (supported_on_primes b 0 h)

theorem halfDen_factor (b p : ℕ) :
    (halfDen b).factorization p = (b.factorization p + 1)/2 := by
  unfold halfDen
  rw [Nat.prod_pow_factorization_eq_self (supported_on_primes b)]
  rfl

/-- The valuation description gives the universal square-multiple property. -/
theorem halfDen_dvd_iff {b z : ℕ} (hb : b ≠ 0) : halfDen b ∣ z ↔ b ∣ z^2 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [← Nat.factorization_le_iff_dvd (halfDen_pos b).ne' hz,
      ← Nat.factorization_le_iff_dvd hb (pow_ne_zero _ hz)]
  constructor <;> intro hi p <;> have h := hi p
  · rw [halfDen_factor] at h
    simp only [Nat.factorization_pow, two_nsmul, Finsupp.add_apply]
    omega
  · rw [halfDen_factor]
    simp only [Nat.factorization_pow, two_nsmul, Finsupp.add_apply] at h
    omega

theorem dvd_halfDen_square {b : ℕ} (hb : b ≠ 0) : b ∣ (halfDen b)^2 :=
  (halfDen_dvd_iff hb).mp dvd_rfl

/-- Each factor divides the lcm, so the product divides its square. -/
theorem halfDen_dvd_lcm {b X Y : ℕ} (hb : b ≠ 0) (h : b ∣ X*Y) :
    halfDen b ∣ X.lcm Y := by
  apply (halfDen_dvd_iff hb).mpr
  rw [pow_two]
  exact h.trans (Nat.mul_dvd_mul (Nat.dvd_lcm_left X Y) (Nat.dvd_lcm_right X Y))

private theorem repunit_monotone {u v : ℕ} (h : u ∣ v) :
    (10:ℕ)^u-1 ∣ 10^v-1 := by
  obtain ⟨w, rfl⟩ := h
  exact nat_pow_one_sub_dvd_pow_mul_sub_one 10 u w

/-- Common exponent for the decimal order modulo the rounded half denominator. -/
theorem half_order_dvd_lcm {b u v : ℕ} (hb : b ≠ 0)
    (h : b ∣ ((10:ℕ)^u-1)*(10^v-1)) :
    orderOf (10 : ZMod (halfDen b)) ∣ u.lcm v := by
  have dv := (halfDen_dvd_lcm hb h).trans
    (Nat.lcm_dvd (repunit_monotone (Nat.dvd_lcm_left u v))
      (repunit_monotone (Nat.dvd_lcm_right u v)))
  have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr dv
  have pos : 1 ≤ (10:ℕ)^(u.lcm v) := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub pos] at hz
  push_cast at hz
  exact orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp hz)

/-- Removing a coprime stride preserves the lcm, hence preserves full prime powers. -/
theorem half_order_dvd_label_lcm {b q t s : ℕ} (hb : b ≠ 0) (prime : q.Prime)
    (excluded : ¬ q ∣ orderOf (10 : ZMod (halfDen b)))
    (h : b ∣ ((10:ℕ)^(q*t)-1)*(10^s-1)) :
    orderOf (10 : ZMod (halfDen b)) ∣ t.lcm s := by
  have lift : (q*t).lcm s ∣ q*(t.lcm s) := Nat.lcm_dvd
    (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_left t s))
    ((Nat.dvd_lcm_right t s).trans (dvd_mul_left _ _))
  exact ((prime.coprime_iff_not_dvd.mpr excluded).symm).dvd_of_dvd_mul_left
    ((half_order_dvd_lcm hb h).trans lift)

/-- A full prime power in the ordinary period must occur in one label.
This implication also covers zero labels. -/
theorem prime_power_in_one_label {p t s a : ℕ} (hp : p.Prime)
    (hh : p^a ∣ t.lcm s) : p^a ∣ t ∨ p^a ∣ s := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ht hs),
    Nat.factorization_lcm ht hs, Finsupp.sup_apply, le_sup_iff] at hh
  simpa [hp.pow_dvd_iff_le_factorization ht, hp.pow_dvd_iff_le_factorization hs] using hh

/-- A square-zero second difference gives an exact arithmetic progression in
the residue ring, with no assumption on the order or on invertibility. -/
theorem affine_orbit {R : Type*} [CommRing R] (T x : R)
    (flat : (T-1)^2*x=0) (n : ℕ) :
    T^n*x = x+(n:R)*(T-1)*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    rw [mul_assoc, ih, Nat.cast_succ]
    linear_combination (n:R)*flat

/-- Removing a prime stride from the lcm constraint leaves a genuine label divisor. -/
theorem half_order_dvd_label_product {b q t s : ℕ} (hb : b ≠ 0) (prime : q.Prime)
    (excluded : ¬ q ∣ orderOf (10 : ZMod (halfDen b)))
    (h : b ∣ ((10:ℕ)^(q*t)-1)*(10^s-1)) :
    orderOf (10 : ZMod (halfDen b)) ∣ t*s := by
  exact (half_order_dvd_label_lcm hb prime excluded h).trans (Nat.lcm_dvd_mul t s)

end DecimalBlocks.PrimeWindowHalfDen
