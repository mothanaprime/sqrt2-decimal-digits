import DecimalBlocks.PrimeWindowInteriorInterpolation

namespace DecimalBlocks.PrimeWindowNativeGridPhases

/-- The closest integers at the last grid points propagate all the way to the
right endpoint, even though the polynomial has no coefficient at mark t. -/
theorem last_grid_point {n : ℤ} (q : ℕ) (x ε : ℝ)
    (near : |x-(n : ℝ)| ≤ ε) :
    |(10 : ℝ)^q*x-(((10 : ℤ)^q*n : ℤ) : ℝ)| ≤ (10 : ℝ)^q*ε := by
  push_cast
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0 : ℝ) ≤ 10^q)]
  exact mul_le_mul_of_nonneg_left near (by positivity)

/-- The two equal intercepts leave the exact difference of the original
integer numerators after the endpoint integers are read. -/
theorem exact_endpoint_difference {M p₁ p₂ n₁ n₂ : ℤ} {x₁ x₂ ε₁ ε₂ η : ℝ}
    (h₁ : |(M : ℝ)*x₁-n₁| ≤ ε₁) (h₂ : |(M : ℝ)*x₂-n₂| ≤ ε₂)
    (difference : |(x₂-x₁)-((p₂-p₁ : ℤ) : ℝ)| ≤ η)
    (small : ε₂+ε₁+|(M : ℝ)| *η<1) : n₂-n₁=M*(p₂-p₁) := by
  have hr : |(((n₂-n₁-M*(p₂-p₁) : ℤ) : ℝ))| < 1 := by
    have eqn : (((n₂-n₁-M*(p₂-p₁) : ℤ) : ℝ)) =
        -((M : ℝ)*x₂-n₂) + ((M : ℝ)*x₁-n₁) + M*((x₂-x₁)-((p₂-p₁ : ℤ) : ℝ)) := by
      push_cast; ring
    rw [eqn]
    apply lt_of_le_of_lt (abs_add_le ..)
    have ha := abs_add_le (-((M : ℝ)*x₂-n₂)) ((M : ℝ)*x₁-n₁)
    rw [abs_neg] at ha
    rw [abs_mul]
    have hm := mul_le_mul_of_nonneg_left difference (abs_nonneg (M : ℝ))
    linarith
  have hi : |n₂-n₁-M*(p₂-p₁)|<1 := by exact_mod_cast hr
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hi
  omega

/-- The complete decimal power and the original group divisor can now both
be removed from the actual numerator difference. -/
theorem remove_both_divisors {T G M P n₁ n₂ : ℤ} (cop : IsCoprime T M)
    (sep : IsCoprime T G) (left : T ∣ n₁) (right : T ∣ n₂)
    (eqn : n₂-n₁=M*P) (public : G ∣ P) : T*G ∣ P := by
  apply sep.mul_dvd _ public
  apply cop.dvd_of_dvd_mul_left
  rw [← eqn]
  exact dvd_sub right left

/-- The peeled integer yields an actual rational approximation, with its
complete original denominator in the precision. -/
theorem native_rational_error (x e m T G w : ℝ) (hT : 0<T) (hG : 0<G) (hw : 0<w)
    (err : |T*G*w*x - T*G*m| ≤ e) :
    |x-m/w| ≤ e/(T*G*w) := by
  apply (le_div_iff₀ (by positivity : 0 < T*G*w)).2
  rw [← abs_of_pos (mul_pos (mul_pos hT hG) hw), ← abs_mul]
  convert err using 2
  field_simp; ring

/-- A second prime different from q and bigger than its small label removes
q from the multiplicative period. -/
theorem small_label_period {q q' p h h' : ℕ} (prime : q.Prime) (other : q'.Prime)
    (ne : q≠q') (small : 0<h') (label : h'<q) (first : p ∣ q*h)
    (second : p ∣ q'*h') : p ∣ h := by
  have no : ¬q ∣ p := by
    intro divides
    rcases prime.dvd_mul.mp (divides.trans second) with l|r
    · rcases (Nat.dvd_prime other).mp l with eq|eq
      · exact prime.ne_one eq
      · exact ne eq
    · exact (Nat.not_le_of_gt label) (Nat.le_of_dvd small r)
  exact (prime.coprime_iff_not_dvd.mpr no).symm.dvd_of_dvd_mul_left first

/-- The denominator of the reduced intercept divides the product of the
two reduced native phase denominators. -/
theorem intercept_divides_phase_product {a B c b d u t z : ℤ}
    (cop : IsCoprime B a) (matchPhase : u*b*B=d*(t*c*B-z*b*B+a*b)) :
    B ∣ b*d := by
  apply cop.dvd_of_dvd_mul_left
  refine ⟨u*b-d*t*c+d*z*b, ?_⟩
  linear_combination -matchPhase

theorem one_large_phase (B b d : ℕ) (hbd : 0 < b*d)
    (divides : B ∣ b*d) : B ≤ max b d ^ 2 := by
  exact (Nat.le_of_dvd hbd divides).trans (by
    rw [pow_two]
    exact Nat.mul_le_mul (le_max_left ..) (le_max_right ..))

/-- Agreement of global templates identifies both actual physical
numerators on the same affine line. -/
theorem both_rows_on_template (Z X₀ X₁ X₂ c p₁ p₂ : ℝ)
    (first : Z*X₀=Z*X₁-p₁+c) (second : p₂-p₁=Z*(X₂-X₁)) :
    p₁-Z*(X₁-X₀)=c ∧ p₂-Z*(X₂-X₀)=c := by
  constructor <;> linarith [first,second]

end DecimalBlocks.PrimeWindowNativeGridPhases
