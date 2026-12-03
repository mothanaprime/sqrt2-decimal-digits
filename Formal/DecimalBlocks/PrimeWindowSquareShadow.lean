import DecimalBlocks.PrimeWindowRampSieve
import DecimalBlocks.UnitWindowResolution
import Mathlib.FieldTheory.Finite.Basic

namespace DecimalBlocks.PrimeWindowSquareShadow

/-- The cubic remainder after doubling the quadratic binomial coefficient. -/
theorem doubled_binomial (B : ℤ) (j : ℕ) :
    B^3 ∣ 2*((1+B)^j-1-(j:ℤ)*B)-(j:ℤ)*((j:ℤ)-1)*B^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(1+B)*z+(j:ℤ)*((j:ℤ)-1), ?_⟩
    rw [pow_succ, Nat.cast_succ]
    linear_combination (1+B)*hz

/-- For the shadow denominator Q, the integer correction has an explicit
residue modulo B. The doubled formulation also applies to even B. -/
theorem square_shadow_correction {B : ℤ} (hb : B ≠ 0) (n j : ℕ) :
    ∃ R : ℤ,
      B^2*R=(1+B)^n*((1+B)^j-1)-(j:ℤ)*B ∧
      B ∣ 2*R-(j:ℤ)*(2*(n:ℤ)+(j:ℤ)-1) := by
  obtain ⟨a,ha⟩ := PrimeWindowRampSieve.binomial_remainder B n
  obtain ⟨t,ht⟩ := PrimeWindowRampSieve.binomial_remainder B j
  obtain ⟨z,hz⟩ := doubled_binomial B j
  have hc : 2*t-(j:ℤ)*((j:ℤ)-1)=B*z := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination hz-2*ht
  refine ⟨(1+B)^n*t+((n:ℤ)+B*a)*j, ?_, ?_⟩
  · linear_combination -((1+B)^n)*ht - (j:ℤ)*B*ha
  · refine ⟨2*((n:ℤ)+B*a)*t+2*a*j+z, ?_⟩
    linear_combination 2*t*ha+hc

private theorem coprime_shift {a b : ℤ} (h : IsCoprime a b) (k : ℤ) :
    IsCoprime (a+k*b) b := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨u,v-u*k, by linear_combination h⟩

/-- Two explicit congruences and three coprimality tests suffice for full
reduction of the shadow numerator. -/
theorem primitive_numerator {B Q R j c : ℤ}
    (cleared : B^2*R=Q-j*B) (residue : B ∣ 2*R-j*c)
    (jQ : IsCoprime j Q) (jB : IsCoprime j B) (cB : IsCoprime c B) :
    IsCoprime (Q+R) Q := by
  obtain ⟨z,hz⟩ := residue
  have twice : 2*R=j*c+z*B := by linear_combination hz
  have rB : IsCoprime R B := by
    have h := coprime_shift (jB.mul_left cB) z
    rw [←twice] at h
    exact h.of_mul_left_right
  have rj : IsCoprime R j := by
    have h := coprime_shift jQ.symm (-B)
    rw [show Q+-B*j=B^2*R by linear_combination -cleared] at h
    exact h.of_mul_left_right
  have h := coprime_shift (rj.mul_right rB).symm (B^2)
  rw [show j*B+B^2*R=Q by linear_combination cleared] at h
  simpa [add_comm] using coprime_shift h.symm 1

/-- The exact perturbation contributes only its product with the denominator
to the approximation error. -/
theorem exact_error {B R Q j : ℤ} (hb : B ≠ 0) (cleared : B^2*R=Q-j*B)
    (δ : ℝ) :
    (1+1/(B:ℝ)^2+δ)*(Q:ℝ)-((Q+R:ℤ):ℝ)=(j:ℝ)/B+δ*Q := by
  have h : (B:ℝ)^2*R=(Q:ℝ)-j*B := by exact_mod_cast cleared
  have hn : (B:ℝ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  linear_combination -(B:ℝ)*h

/-- At a fixed stride outside the support of the base repunit, at most one
prime lag introduces that stride as a divisor. -/
theorem unique_bad_prime_label {q A l m : ℕ} (pl : l.Prime) (pm : m.Prime)
    (base : ¬q ∣ A-1) (first : q ∣ A^l-1) (second : q ∣ A^m-1) : l=m := by
  by_contra h
  have common := Nat.dvd_gcd first second
  rw [Nat.pow_sub_one_gcd_pow_sub_one, (Nat.coprime_primes pl pm).mpr h, pow_one] at common
  exact base common

/-- A prime less than the prime stride cannot first enter the repunit when
the exponent is multiplied by that stride. -/
theorem smaller_prime_stays_out {p q A : ℕ} (pp : p.Prime) (pq : q.Prime)
    (ltq : p<q) (pos : 0<A) (base : ¬p ∣ A-1) : ¬p ∣ A^q-1 := by
  letI : Fact p.Prime := ⟨pp⟩
  intro bad
  have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr bad
  rw [Nat.cast_sub (Nat.one_le_pow _ _ pos), Nat.cast_pow, Nat.cast_one,
    sub_eq_zero] at hz
  have ne : (A:ZMod p) ≠ 0 := by
    intro z
    rw [z, zero_pow pq.ne_zero] at hz
    exact zero_ne_one hz
  have h1 := orderOf_dvd_of_pow_eq_one hz
  have h2 := ZMod.orderOf_dvd_card_sub_one ne
  have hc : q.Coprime (p-1) := pq.coprime_iff_not_dvd.mpr (by
    intro dv
    have lower := Nat.le_of_dvd (by have := pp.two_le; omega : 0<p-1) dv
    omega)
  have orderone : orderOf (A:ZMod p) ∣ 1 := hc ▸ Nat.dvd_gcd h1 h2
  have one : (A:ZMod p)=1 := by simpa using (orderOf_dvd_iff_pow_eq_one.mp orderone)
  apply base
  apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Nat.cast_sub pos, Nat.cast_one, one, sub_self]

/-- Raising a repunit's underlying power to the test prime itself does not
introduce that prime as a new divisor. -/
theorem own_prime_repunit {p A : ℕ} (pp : p.Prime) (pos : 0<A) :
    p ∣ A^p-1 ↔ p ∣ A-1 := by
  letI : Fact p.Prime := ⟨pp⟩
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd, ← ZMod.natCast_zmod_eq_zero_iff_dvd,
    Nat.cast_sub (Nat.one_le_pow _ _ pos), Nat.cast_sub pos, Nat.cast_pow, ZMod.pow_card]

/-- Both surviving primes are coprime to the entire repunit at their joint
lag. The only stride-dependent test is the bad-label exclusion. -/
theorem prime_pair_repunit {p q A : ℕ} (pp : p.Prime) (pq : q.Prime)
    (ltq : p<q) (pos : 0<A) (base : ¬p ∣ A-1) (label : ¬q ∣ A^p-1) :
    (q*p).Coprime (A^(q*p)-1) := by
  rw [Nat.coprime_mul_iff_left, pq.coprime_iff_not_dvd, pp.coprime_iff_not_dvd]
  constructor
  · rwa [mul_comm, pow_mul, own_prime_repunit pq (pow_pos pos _)]
  · rw [pow_mul, own_prime_repunit pp (pow_pos pos _)]
    exact smaller_prime_stays_out pp pq ltq pos base

/-- The same integer numerator yields both full coprimality and isolation
of the perturbed real hit, using the original near-integer predicate. -/
theorem primitive_isolated {B Q : ℤ} (hb : B ≠ 0) (n j : ℕ)
    (den : Q=(1+B)^n*((1+B)^j-1)) (ten : (10:ℤ) ∣ Q)
    (jQ : IsCoprime (j:ℤ) Q) (jB : IsCoprime (j:ℤ) B)
    (cB : IsCoprime (2*(n:ℤ)+(j:ℤ)-1) B)
    {δ ρ : ℝ} (positive : 0<ρ) (small : 11*ρ<1)
    (lo : ρ/3 ≤ (j:ℝ)/B) (hi : (j:ℝ)/B ≤ ρ/2)
    (perturb : 0 ≤ δ*Q ∧ δ*Q ≤ ρ/4) :
    let u : ℝ := (1+1/(B:ℝ)^2+δ)*Q
    ∃ P : ℤ, IsCoprime P Q ∧ |u-(P:ℝ)|<ρ ∧
      ¬PellLagCounts.Near (u/10) ρ ∧ ¬PellLagCounts.Near (10*u) ρ := by
  dsimp only
  obtain ⟨R,cleared,residue⟩ := square_shadow_correction hb n j
  rw [←den] at cleared
  have cop := primitive_numerator cleared residue jQ jB cB
  have err := exact_error hb cleared δ
  simp only [Int.cast_natCast] at err
  have digit : ¬(10:ℤ) ∣ Q+R := by
    intro divides
    obtain ⟨a,b,h⟩ := cop
    have impossible : (10:ℤ) ∣ 1 := h ▸ dvd_add (dvd_mul_of_dvd_right divides a)
      (dvd_mul_of_dvd_right ten b)
    norm_num at impossible
  have errorBound : |(1+1/(B:ℝ)^2+δ)*Q-((Q+R:ℤ):ℝ)|<ρ := by
    rw [err, abs_of_nonneg (by linarith [perturb.1] : 0 ≤ (j:ℝ)/B+δ*Q)]
    linarith [perturb.2]
  have exitBound : ρ<10*|(1+1/(B:ℝ)^2+δ)*Q-((Q+R:ℤ):ℝ)| := by
    rw [err, abs_of_nonneg (by linarith [perturb.1] : 0 ≤ (j:ℝ)/B+δ*Q)]
    linarith [perturb.1]
  exact ⟨Q+R,cop,errorBound,
    (UnitWindowResolution.isolated_neighbors small digit errorBound exitBound).2⟩

/-- Arbitrary rational translation by a/10^h preserves full reduction when
the denominator already contains at least one more explicit decimal factor.
The numerator is translated by the exact integer a Q/10^h. -/
theorem prefix_translation {P U : ℤ} (a : ℤ) (h d : ℕ)
    (cop : IsCoprime P ((10:ℤ)^(h+d+1)*U)) :
    IsCoprime (P+a*(10:ℤ)^(d+1)*U) ((10:ℤ)^(h+d+1)*U) := by
  have pTen := (IsCoprime.pow_right_iff (Nat.zero_lt_succ (h+d))).mp cop.of_mul_right_left
  have translated := coprime_shift pTen (a*(10:ℤ)^d*U)
  rw [show P+a*(10:ℤ)^d*U*10=P+a*10^(d+1)*U by ring] at translated
  exact translated.pow_right.mul_right (coprime_shift cop.of_mul_right_right (a*10^(d+1)))

end DecimalBlocks.PrimeWindowSquareShadow
