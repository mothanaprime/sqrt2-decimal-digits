import DecimalBlocks.PrimeWindowTemplateBridges

namespace DecimalBlocks.PrimeWindowParentTemplates

/-- Transporting the two physical edges to rational phases preserves the
actual two numerators and the common signed intercept. -/
theorem endpoint_phases (y c a b : ℚ) :
    y - (y-a+c) = a-c ∧ (y+(b-a))-(y-a+c)=b-c := by
  constructor <;> ring

/-- Reduction in a common ring identifies the two endpoint templates:
the scale at the source is a unit and both decimal powers agree. -/
theorem public_template_equality {R : Type*} [CommRing R] (u : Rˣ)
    (left right P c : R) (edge : (u : R)*right - u*left = P-c)
    (hit : P=c) : right=left := by
  have eq : (u : R) * right = u * left := sub_eq_zero.mp (by simpa [hit] using edge)
  exact u.isUnit.mul_left_cancel eq

/-- Integer shifts preserve the positive reduced denominator. -/
theorem translate_den (x : ℚ) (p : ℤ) : ((p : ℚ)+x).den=x.den := by
  apply Nat.dvd_antisymm
  · simpa using Rat.add_den_dvd_lcm (p : ℚ) x
  · have h := Rat.add_den_dvd_lcm ((-p : ℤ) : ℚ) ((p : ℚ)+x)
    simpa [← add_assoc] using h

/-- Exact denominator of the signed correction on a transported parent. -/
theorem intercept_den (x : ℚ) (p : ℤ) (D : ℕ) :
    ((p : ℚ) - x*D).den = x.den / (D.gcd x.den) := by
  rw [sub_eq_add_neg, translate_den, Rat.neg_den, Rat.mul_den]
  simp [Int.natAbs_mul, Nat.Coprime.gcd_mul_left_cancel _ x.reduced]

/-- Equal signed corrections at two labels force the period to divide
their label difference, even if the integer numerators are different. -/
theorem label_period {b q t : ℕ} (cop : (orderOf (10 : ZMod b)).Coprime q)
    (phase : (10 : ZMod b) ^ (q*t) = 1) : orderOf (10 : ZMod b) ∣ t :=
  cop.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one phase)

/-- Lifting one full period in a square-zero orbit increases the actual
period by exactly the additive denominator of the first difference. -/
theorem return_iff_step_dvd {b h : ℕ} (hp : 0 < b)
    (zero : b ∣ (10^h-1)^2) (n : ℕ) :
    (10 : ZMod b)^(h*n)=1 ↔ b / b.gcd (10^h-1) ∣ n := by
  have pos : 1 ≤ 10^h := Nat.one_le_pow h 10 (by decide)
  let V := 10^h-1
  have castV : (V : ZMod b) = (10 : ZMod b)^h - 1 := by
    dsimp [V]
    push_cast [Nat.cast_sub pos]
    rfl
  have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd (V^2) b).mpr zero
  push_cast at hz
  have binom (m : ℕ) : (10 : ZMod b)^(h*m)=1+m*(V : ZMod b) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, ih]
      have hv : (10 : ZMod b)^h=1+V := by rw [castV]; ring
      rw [hv, Nat.cast_succ]
      linear_combination (m : ZMod b)*hz
  rw [binom]
  have conv : (1+(n : ZMod b)*(V : ZMod b)=1) ↔ ((n*V : ℕ) : ZMod b)=0 := by
    push_cast
    simp
  rw [conv, ZMod.natCast_zmod_eq_zero_iff_dvd]
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left b V) (Nat.gcd_ne_zero_left hp.ne')]
  simpa [Nat.mul_comm] using
    (Nat.dvd_gcd_mul_iff_dvd_mul (k := b) (n := V) (m := n)).symm

end DecimalBlocks.PrimeWindowParentTemplates
