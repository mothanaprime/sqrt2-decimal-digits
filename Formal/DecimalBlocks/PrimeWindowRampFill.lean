import DecimalBlocks.PrimeWindowRampFactors

namespace DecimalBlocks.PrimeWindowRampFill

/-- At every intermediate coordinate the affine intercept stays inside the
same centered interval as its two observed endpoints. -/
theorem fill_intercept {C drift n last e : ℝ} (hn : 0 ≤ n) (order : n ≤ last)
    (first : |C| ≤ e) (final : |C + last*drift| ≤ e) :
    |C+n*drift| ≤ e := by
  obtain ⟨lo,hi⟩ := abs_le.mp first
  obtain ⟨lo',hi'⟩ := abs_le.mp final
  rcases le_total 0 drift with nonneg | nonpos
  · have scale := mul_le_mul_of_nonneg_right order nonneg
    have pos := mul_nonneg hn nonneg
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have scale := mul_le_mul_of_nonpos_right order nonpos
    have neg := mul_nonpos_of_nonneg_of_nonpos hn nonpos
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The last genuinely observed denominator bounds every interpolated true
error by five units: two from its own intercept and three from the slope. -/
theorem fill_true_error {P Plast Q Qlast z x e : ℝ}
    (nonneg : 0 ≤ Q) (order : Q ≤ Qlast)
    (intercept : |P-z*Q| ≤ 2*e) (lastIntercept : |Plast-z*Qlast| ≤ 2*e)
    (lastTrue : |Plast-x*Qlast| ≤ e) :
    |P-x*Q| ≤ 5*e := by
  have final : |(z-x)*Qlast| ≤ 3*e := calc
    _ = |(Plast-x*Qlast)-(Plast-z*Qlast)| := by congr 1; ring
    _ ≤ |Plast-x*Qlast|+|Plast-z*Qlast| := abs_sub _ _
    _ ≤ _ := by linarith
  have scale : |(z-x)*Q| ≤ |(z-x)*Qlast| := by
    rw [abs_mul,abs_mul,abs_of_nonneg nonneg,abs_of_nonneg (nonneg.trans order)]
    exact mul_le_mul_of_nonneg_left order (abs_nonneg _)
  calc
    _ = |(P-z*Q)+(z-x)*Q| := by congr 1; ring
    _ ≤ |P-z*Q|+|(z-x)*Q| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Subtracting the rational ramp at two indices gives the exact integral
identity used for transfer modulo ten. -/
theorem clear_ramp_difference {a b e lam T q P P' : ℤ} {C : ℚ} {m n : ℕ}
    (hb : b ≠ 0) (hl : lam ≠ 0)
    (left : (P:ℚ) = C+(a:ℚ)/b*((T:ℚ)^n-1)+(q:ℚ)*e/lam*n)
    (right : (P':ℚ) = C+(a:ℚ)/b*((T:ℚ)^m-1)+(q:ℚ)*e/lam*m) :
    (b*lam)*(P-P') = (a*lam)*(T^n-T^m)+(b*q*e)*((n:ℤ)-m) := by
  have bq : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have lq : (lam:ℚ) ≠ 0 := by exact_mod_cast hl
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [left,right]
  field_simp
  ring

/-- Both exponents are positive, so their large exponential parts vanish
modulo ten. In one label residue even the linear part cancels. -/
theorem fill_same_residue {a c M T P P' : ℤ} {m n : ℕ}
    (cop : IsCoprime (10:ℤ) M) (ten : (10:ℤ) ∣ T)
    (hn : 0 < n) (hm : 0 < m) (labels : (10:ℤ) ∣ (n:ℤ)-m)
    (ramp : M*(P-P') = a*(T^n-T^m) + c*((n:ℤ)-m)) :
    (10:ℤ) ∣ P-P' := by
  have pn : (10:ℤ) ∣ T^n := ten.trans (dvd_pow_self _ (by omega))
  have pm : (10:ℤ) ∣ T^m := ten.trans (dvd_pow_self _ (by omega))
  apply cop.dvd_of_dvd_mul_left
  rw [ramp]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_sub pn pm) a) (dvd_mul_of_dvd_right labels c)

/-- The congruence from a primitive last numerator gives the unit condition
used for the time-spacing count on all filled rows in its residue class. -/
theorem carry_unit {P P' : ℤ} (same : (10:ℤ) ∣ P-P')
    (unit : IsCoprime (10:ℤ) P') : IsCoprime (10:ℤ) P := by
  obtain ⟨k,hk⟩ := same
  obtain ⟨a,b,bez⟩ := unit
  refine ⟨a-b*k,b,?_⟩
  linear_combination bez + b*hk

/-- At a fixed physical lag, integer numerators with errors shorter than a
unit after rescaling must be exact rescalings at any short time gap. -/
theorem short_gap_rescales {P P' V : ℤ} {x e : ℝ} (pos : 0 ≤ V)
    (first : |(P:ℝ)-x| ≤ e) (later : |(P':ℝ)-(V:ℝ)*x| ≤ e)
    (short : (1+(V:ℝ))*e < 1) : P' = V*P := by
  have vr : 0 ≤ (V:ℝ) := by exact_mod_cast pos
  have real : |(P':ℝ)-(V:ℝ)*P| < 1 := calc
    _ = |((P':ℝ)-V*x)-(V:ℝ)*((P:ℝ)-x)| := by congr 1; ring
    _ ≤ |(P':ℝ)-V*x|+|(V:ℝ)*((P:ℝ)-x)| := abs_sub _ _
    _ ≤ e+(V:ℝ)*e := by
      rw [abs_mul,abs_of_nonneg vr]
      exact add_le_add later (mul_le_mul_of_nonneg_left first vr)
    _ < 1 := by linarith
  have integer : |P'-V*P| < (1:ℤ) := by exact_mod_cast real
  have noneg := abs_nonneg (P'-V*P)
  have zero : |P'-V*P|=0 := by omega
  exact sub_eq_zero.mp (abs_eq_zero.mp zero)

/-- Every full ten indices before a positive endpoint provide at least
one positive representative of its residue class, including the endpoint. -/
theorem positive_residue_capacity (last : ℕ) :
    last/10 ≤ ((Finset.Icc 1 last).filter (fun n => n%10=last%10)).card := by
  let f (j : ℕ) := last-10*j
  have lands : ∀ j ∈ Finset.range (last/10),
      f j ∈ (Finset.Icc 1 last).filter (fun n => n%10=last%10) := by
    intro j hj
    have h := Finset.mem_range.mp hj
    apply Finset.mem_filter.mpr
    dsimp [f]
    exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  have inj : (↑(Finset.range (last/10)) : Set ℕ).InjOn f := by
    intro j hj l hl eq
    have jlt := Finset.mem_range.mp hj
    have llt := Finset.mem_range.mp hl
    dsimp [f] at eq
    omega
  simpa using Finset.card_le_card_of_injOn f lands inj

/-- A retained unit rules out any positive decimal scale factor satisfying
the short-gap error inequality. -/
theorem filled_gap_excluded {P P' V : ℤ} {x e : ℝ} (pos : 0 ≤ V)
    (ten : (10:ℤ) ∣ V) (unit : ¬(10:ℤ) ∣ P')
    (first : |(P:ℝ)-x| ≤ e) (later : |(P':ℝ)-(V:ℝ)*x| ≤ e) :
    1 ≤ (1+(V:ℝ))*e := by
  by_contra! short
  have scaled := short_gap_rescales pos first later short
  exact unit (scaled ▸ dvd_mul_of_dvd_left ten P)

end DecimalBlocks.PrimeWindowRampFill
