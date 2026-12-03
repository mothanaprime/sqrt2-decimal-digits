import DecimalBlocks.LocalNormSeparation
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowNormSums

/-- The common radix may be squared: each later denominator enters
quadratically, and the first denominator is coprime to the radix. -/
theorem first_square_double_radix {ι : Type*} (S : Finset ι)
    (B h c : ℤ) (u w : ι → ℤ) (hfirst : IsCoprime B h) (hc : ¬ B^2 ∣ c)
    (hlater : ∀ j ∈ S, B ∣ u j) :
    c*h^2 + ∑ j ∈ S, w j*(u j)^2 ≠ 0 := by
  have ht : B^2 ∣ ∑ j ∈ S, w j*(u j)^2 := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨d, hd⟩ := hlater j hj
    exact ⟨w j*d^2, by rw [hd]; ring⟩
  intro he
  have hn : c*h^2 = -(∑ j ∈ S, w j*(u j)^2) := by linarith only [he]
  have hpow : IsCoprime (B^2) (h^2) := hfirst.pow
  apply hc
  apply hpow.dvd_of_dvd_mul_right
  rw [hn]
  exact dvd_neg.mpr ht

/-- Every repunit-like first denominator is coprime to any decimal radix. -/
theorem decimal_coprime (s m : ℕ) : IsCoprime ((10:ℤ)^s) (10^(m+1)-1) := by
  apply IsCoprime.pow_left
  exact ⟨10^m, -1, by ring⟩

/-- The first three moments distinguish coefficients on three separate
abscissas. This is the Vandermonde step for a bin of nearby lags. -/
theorem three_moments (a b c x y z : ℤ) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (h₀ : a+b+c=0) (h₁ : a*x+b*y+c*z=0)
    (h₂ : a*x^2+b*y^2+c*z^2=0) : a=0 ∧ b=0 ∧ c=0 := by
  have ha : a * ((x-y)*(x-z)) = 0 := by
    linear_combination h₂ - (y+z)*h₁ + y*z*h₀
  have az := (mul_eq_zero.mp ha).resolve_right (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz))
  have hb : b*(y-z) = 0 := by linear_combination h₁ - z*h₀ - (x-z)*az
  have bz := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr hyz)
  exact ⟨az,bz,by omega⟩

/-- Evaluating three squared decimal denominators is the same as
evaluating their quadratic moment polynomial at the common power. -/
theorem squares_at_power (a b c x y z T : ℤ) :
    a*(T-x)^2+b*(T-y)^2+c*(T-z)^2 =
      (a+b+c)*T^2-2*(a*x+b*y+c*z)*T+(a*x^2+b*y^2+c*z^2) := by ring

/-- An integer quadratic whose three signed digits are strictly shorter
than the radix cannot vanish there unless all digits vanish. -/
theorem short_quadratic_digits (T u v w : ℤ)
    (hu : |u| < |T|) (hv : |v| < |T|) (h : u+v*T+w*T^2=0) :
    u=0 ∧ v=0 ∧ w=0 := by
  have ht : T ≠ 0 := by
    intro eq
    rw [eq, abs_zero] at hu
    exact (not_lt_of_ge (abs_nonneg u)) hu
  have zero_small (j : ℤ) (hj : |j| < |T|) (hd : T ∣ j) : j=0 := by
    by_cases hzero : j = 0
    · exact hzero
    · have hn := Int.natAbs_le_of_dvd_ne_zero hd hzero
      have he : |T| ≤ |j| := by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hn)
      exact False.elim ((not_le_of_gt hj) he)
  have uz := zero_small u hu ⟨-v-w*T, by linear_combination h⟩
  have he : T*(v+w*T)=0 := by linear_combination h - uz
  have hc := (mul_eq_zero.mp he).resolve_left ht
  have vz := zero_small v hv ⟨-w, by linear_combination hc⟩
  have hwt : w*T=0 := by linarith only [hc,vz]
  exact ⟨uz,vz,(mul_eq_zero.mp hwt).resolve_right ht⟩

/-- Up to three physical denominators in a short lag bin cannot
cancel. The two low coefficient bounds are the precise digit budget. -/
theorem three_squared_denominators (a b c x y z T : ℤ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hn : ¬(a=0 ∧ b=0 ∧ c=0))
    (hlow : |a*x^2+b*y^2+c*z^2| < |T|)
    (hmiddle : |-(2*(a*x+b*y+c*z))| < |T|) :
    a*(T-x)^2+b*(T-y)^2+c*(T-z)^2 ≠ 0 := by
  intro he
  rw [squares_at_power] at he
  have hd := short_quadratic_digits T _ _ (a+b+c) hlow hmiddle (by linear_combination he)
  apply hn
  exact three_moments a b c x y z hxy hxz hyz hd.2.2 (by linarith [hd.2.1]) hd.1

/-- After the earliest start is divided out, exactly one squared
denominator is a unit congruent to 1 modulo the decimal spacing. -/
theorem first_square_survives {ι : Type*} (S : Finset ι)
    (B h c : ℤ) (u w : ι → ℤ) (hfirst : B ∣ h-1) (hc : ¬ B ∣ c)
    (hlater : ∀ j ∈ S, B ∣ u j) :
    c*h^2 + ∑ j ∈ S, w j*(u j)^2 ≠ 0 := by
  have ht : B ∣ ∑ j ∈ S, w j*(u j)^2 := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨d,hd⟩ := hlater j hj
    exact ⟨w j * B * d^2, by rw [hd]; ring⟩
  obtain ⟨v,hv⟩ := hfirst
  obtain ⟨z,hz⟩ := ht
  intro he
  apply hc
  refine ⟨-z - c*v*(h+1), ?_⟩
  linear_combination he - c*(h+1)*hv - hz

/-- Decimal powers of the two relevant types, after dividing by the
earliest start. The sign convention makes the first one 1 modulo B. -/
theorem decimal_first (m L : ℕ) (hm : L ≤ m) :
    (10:ℤ)^L ∣ (1-10^m)-1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨-10^t, by rw [pow_add]; ring⟩

theorem decimal_later (m n L : ℕ) (hm : L ≤ m) (hn : L ≤ n) :
    (10:ℤ)^L ∣ 10^m-10^n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨10^t-10^u, by simp only [pow_add]; ring⟩

/-- The finite-sum Ridout reduction has no bound on the number of rows. -/
theorem weighted_norm_identity {ι : Type*} (S : Finset ι) (b x : ℝ)
    (p h c : ι → ℝ) (hx : x^2=2) :
    (∑ j ∈ S, c j*((p j)^2-2*(b*h j)^2)) =
      2*x*b*((∑ j ∈ S, c j*h j*p j)-x*b*(∑ j ∈ S, c j*(h j)^2))+
      ∑ j ∈ S, c j*(p j-x*b*h j)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    linear_combination ih + c i*b^2*(h i)^2*hx

/-- Three indices in one real arithmetic progression give a short
integer relation, even if both its step and its origin depend on the star. -/
theorem affine_three (a d j k l : ℝ) :
    (k-l)*(a+d*j)+(l-j)*(a+d*k)+(j-k)*(a+d*l)=0 := by ring

/-- The same relation on three approximate members costs only the
coordinate differences times the approximation errors. -/
theorem affine_three_error (a d j k l e f g : ℝ) :
    (k-l)*(a+d*j+e)+(l-j)*(a+d*k+f)+(j-k)*(a+d*l+g) =
      (k-l)*e+(l-j)*f+(j-k)*g := by ring

/-- A common perturbation of the quadratic norm also linearizes after
centering the numerator on the rounded decimal multiple of sqrt(2). -/
theorem centered_norm (p h n b : ℤ) :
    (p+n*h)^2-2*(b*h)^2 = p^2+2*n*p*h+(n^2-2*b^2)*h^2 := by ring

/-- The two irrational leading terms collapse back to one Pell norm. -/
theorem complete_square (n b u v w : ℤ) :
    (n*w+v)^2-2*(b*w)^2 =
      w*(u+2*n*v+(n^2-2*b^2)*w)+v^2-w*u := by ring

end DecimalBlocks.PrimeWindowNormSums
