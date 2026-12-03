import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowCommonResolution

/-- A bounded signed coefficient divisible by the base vanishes. -/
theorem zero_of_digit_dvd {a G : ℤ} (small : |a| < G)
    (dv : G ∣ a) : a = 0 := by
  by_contra h
  have hd : G ∣ |a| := by
    rcases le_total 0 a with ha | ha
    · rwa [abs_of_nonneg ha]
    · rwa [abs_of_nonpos ha, dvd_neg]
  have ha : 0 < |a| := abs_pos.mpr h
  exact (not_le_of_gt small) (Int.le_of_dvd ha hd)

/-- One exact division step in recovering Taylor coefficients from a
congruence at G. The second output permits iteration to arbitrary depth. -/
theorem strip_coefficient {G a tail : ℤ} (h : ℕ) (pos : 0 < G)
    (small : |a| < G) (dv : G^(h+1) ∣ a + G*tail) :
    a = 0 ∧ G^h ∣ tail := by
  have hd : G ∣ a+G*tail := dvd_trans (by simp [pow_succ]) dv
  have ha : G ∣ a := (dvd_add_left (dvd_mul_right G tail)).mp hd
  have az := zero_of_digit_dvd small ha
  subst a
  rw [zero_add, pow_succ, mul_comm (G^h) G] at dv
  exact ⟨rfl, (mul_dvd_mul_iff_left (ne_of_gt pos)).1 dv⟩

/-- Comparing first coefficients at the decimal end forces equal subset
sizes when their difference is strictly smaller than the base. -/
theorem equal_sizes {G x y : ℤ} (pos : 0 < G) (small : |x-y| < G)
    (dv : G^2 ∣ (1-y*G)-(1-x*G)) : x=y := by
  have eq : (1-y*G)-(1-x*G)=G*(x-y) := by ring
  rw [eq, pow_two] at dv
  have d := (mul_dvd_mul_iff_left (ne_of_gt pos)).1 dv
  exact sub_eq_zero.mp (zero_of_digit_dvd small d)

/-- Four factors on each side agree through three derivatives at T=1
and through the first eleven decimal-base coefficients at T=0. -/
theorem four_factor_example {R : Type*} [CommRing R] (x y : R) :
    (1+x)*(1+x*y^3)*(1+x*y^5)*(1+x*y^6) -
    (1+x*y)*(1+x*y^2)*(1+x*y^4)*(1+x*y^7) =
      x*(1-y)*(1-y^2)*(1-y^4)*(1-x^2*y^7) := by ring

end DecimalBlocks.PrimeWindowCommonResolution
