import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowNormalizedPhase

/-- The ratio of absolute conjugate to first embedding after removing the
unit power. The quadratic application uses `c = Real.sqrt 2`. -/
noncomputable def phase (η : ℝ) (m : ℤ) (c s : ℝ) : ℝ :=
  η ^ (2 * m) * |(s - c) / (s + c)|

theorem phase_of_embeddings {η c p Q : ℝ} (m : ℤ) (hη : 0 < η)
    (hQ : 0 < Q) (hx : 0 < p + c * Q) :
    |(p - c * Q) * η ^ m| / ((p + c * Q) / η ^ m) =
      phase η m c (p / Q) := by
  have hu := zpow_pos hη m
  have hfrac : (p / Q - c) / (p / Q + c) = (p - c * Q) / (p + c * Q) := by
    rw [show p / Q - c = (p - c * Q) / Q by field_simp; ring,
      show p / Q + c = (p + c * Q) / Q by field_simp]
    field_simp
  rw [phase, hfrac, abs_div, abs_of_pos hx, abs_mul, abs_of_pos hu,
    show (2:ℤ) * m = m + m by ring, zpow_add₀ hη.ne']
  field_simp
  ring

/-- In a balanced representative the parameter is the absolute norm divided
by the squared first embedding. -/
theorem balanced_parameter {η P z : ℝ} (hη : 0 < η) (hP : 0 < P)
    (lo : Real.sqrt P ≤ z) (hi : z < η * Real.sqrt P) :
    1 / η^2 < P/z^2 ∧ P/z^2 ≤ 1 := by
  have hroot := Real.sqrt_pos.mpr hP
  have hrootSq := Real.sq_sqrt hP.le
  have hz := hroot.trans_le lo
  constructor
  · rw [div_lt_div_iff₀ (sq_pos_of_pos hη) (sq_pos_of_pos hz)]
    nlinarith only [sq_lt_sq' (by linarith [mul_pos hη hroot]) hi,
      congrArg (fun x => η^2*x) hrootSq]
  · rw [div_le_iff₀ (sq_pos_of_pos hz)]
    nlinarith only [sq_le_sq' (by linarith) lo, hrootSq]

/-- The norm quotient agrees exactly with the ratio of the two embeddings. -/
theorem norm_ratio {z w : ℝ} (hz : 0 < z) : |z*w|/z^2 = |w|/z := by
  rw [abs_mul, abs_of_pos hz]
  field_simp
  ring

/-- Same-side slopes give the exact fractional-linear difference. -/
theorem phase_gap {η c s t : ℝ} (m : ℤ) (hη : 0 < η) (hc : 0 < c)
    (hs : 0 < s + c) (ht : 0 < t + c)
    (side : (c ≤ s ∧ c ≤ t) ∨ (s ≤ c ∧ t ≤ c)) :
    |phase η m c s - phase η m c t| =
      η ^ (2*m) * (2*c*|s-t| / ((s+c)*(t+c))) := by
  have signed : (s-c)/(s+c) - (t-c)/(t+c) = 2*c*(s-t)/((s+c)*(t+c)) := by
    field_simp
    ring
  have same : abs (|(s-c)/(s+c)| - |(t-c)/(t+c)|) =
      |(s-c)/(s+c) - (t-c)/(t+c)| := by
    rcases side with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₁) hs.le),
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₂) ht.le)]
    · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) hs.le),
        abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂) ht.le),
        neg_sub_neg, abs_sub_comm]
  rw [phase, phase, ← mul_sub, abs_mul, abs_of_pos (zpow_pos hη _), same, signed,
    abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2*c), abs_of_pos (mul_pos hs ht)]

/-- Every common divisor of the denominators divides the cross determinant. -/
theorem common_dvd_det {Q R : ℕ} (p u : ℤ) :
    (Q.gcd R : ℤ) ∣ p * R - u * Q := by
  have hR : (Q.gcd R : ℤ) ∣ (R : ℤ) := by exact_mod_cast Nat.gcd_dvd_right Q R
  have hQ : (Q.gcd R : ℤ) ∣ (Q : ℤ) := by exact_mod_cast Nat.gcd_dvd_left Q R
  exact dvd_sub (dvd_mul_of_dvd_right hR p) (dvd_mul_of_dvd_right hQ u)

/-- Exact common factor of two physical denominators in any integral base,
including different starting times and different positive lags. -/
theorem gcd_denominators {b d f : ℕ} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (i j : ℕ) :
    Nat.gcd (b^i * (b^d-1)) (b^j * (b^f-1)) =
      b^(min i j) * (b^(Nat.gcd d f)-1) := by
  have ordered (a e t v : ℕ) (ha : 0 < a) (htv : t ≤ v) :
      Nat.gcd (b^t * (b^a-1)) (b^v * (b^e-1)) = b^t * (b^(Nat.gcd a e)-1) := by
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le htv
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have cop : Nat.gcd (b^(a'+1)-1) b = 1 := by
      rw [pow_succ, Nat.gcd_mul_right_sub_left (Nat.mul_pos (pow_pos hb a') hb),
        Nat.gcd_one_left]
    rw [pow_add, Nat.mul_assoc, Nat.gcd_mul_left,
      Nat.gcd_mul_right_right_of_gcd_eq_one (Nat.gcd_pow_right_of_gcd_eq_one cop),
      Nat.pow_sub_one_gcd_pow_sub_one]
  rcases le_total i j with h | h
  · simpa [min_eq_left h] using ordered d f i j hd h
  · rw [Nat.gcd_comm, Nat.gcd_comm d f, min_eq_right h]
    exact ordered f d j i hf h

/-- The full Farey mesh uses the lcm, even for unreduced presentations. -/
theorem farey_lcm {p u : ℤ} {Q R : ℕ} (hQ : 0 < Q) (hR : 0 < R)
    (distinct : p * R ≠ u * Q) :
    1 / (Q.lcm R : ℝ) ≤ |(p : ℝ)/Q - (u : ℝ)/R| := by
  obtain ⟨k, hk⟩ := common_dvd_det (Q:=Q) (R:=R) p u
  have kn : k ≠ 0 := by
    rintro rfl
    exact distinct (sub_eq_zero.mp (by simpa using hk))
  have hk1 : (1 : ℤ) ≤ |k| := by have := abs_pos.mpr kn; omega
  have hki : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk1
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hL : (0 : ℝ) < Q.lcm R := by exact_mod_cast Nat.lcm_pos hQ hR
  have hprod : (Q.gcd R : ℝ) * (Q.lcm R : ℝ) = (Q : ℝ) * R := by
    exact_mod_cast Nat.gcd_mul_lcm Q R
  have det : (p : ℝ)*R - (u : ℝ)*Q = (Q.gcd R : ℝ)*k := by exact_mod_cast hk
  have frac : (p : ℝ)/Q - (u : ℝ)/R = (k : ℝ)/(Q.lcm R : ℝ) := by
    rw [div_sub_div _ _ hQR.ne' hRR.ne', div_eq_div_iff (mul_pos hQR hRR).ne' hL.ne']
    linear_combination (Q.lcm R : ℝ)*det + (k : ℝ)*hprod
  rw [frac, abs_div, abs_of_pos hL]
  exact div_le_div_of_nonneg_right hki hL.le

/-- Same-unit, same-side phase spacing at the exact lcm mesh. -/
theorem phase_farey_lcm {η c : ℝ} (m : ℤ) {p u : ℤ} {Q R : ℕ}
    (hη : 0 < η) (hc : 0 < c) (hQ : 0 < Q) (hR : 0 < R)
    (distinct : p * R ≠ u * Q)
    (hs : 0 < (p : ℝ)/Q + c) (ht : 0 < (u : ℝ)/R + c)
    (side : (c ≤ (p : ℝ)/Q ∧ c ≤ (u : ℝ)/R) ∨
      ((p : ℝ)/Q ≤ c ∧ (u : ℝ)/R ≤ c)) :
    η ^ (2*m) * (2*c*(1/(Q.lcm R : ℝ)) / (((p : ℝ)/Q+c)*((u : ℝ)/R+c))) ≤
      |phase η m c ((p : ℝ)/Q) - phase η m c ((u : ℝ)/R)| := by
  rw [phase_gap m hη hc hs ht side]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (farey_lcm hQ hR distinct) (by positivity))
    (mul_pos hs ht).le) (zpow_pos hη _).le

/-- With abscissas X,Y,1 and errors bounded by w times the abscissa,
the affine part cancels and the sharp triangle bound is 2 w Y (X-1). -/
theorem weighted_triangle {X Y a b w P U V : ℝ} (hY : 1 ≤ Y) (hXY : Y ≤ X)
    (hp : |P-(a*X+b)| ≤ w*X) (hu : |U-(a*Y+b)| ≤ w*Y)
    (hv : |V-(a+b)| ≤ w) :
    |(Y-1)*P - (X-1)*U + (X-Y)*V| ≤ 2*w*Y*(X-1) := by
  have hp' := abs_le.mp hp
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have nY := sub_nonneg.mpr hY
  have nX := sub_nonneg.mpr (hY.trans hXY)
  have nXY := sub_nonneg.mpr hXY
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hp'.1 nY,
      mul_le_mul_of_nonneg_left hu'.2 nX, mul_le_mul_of_nonneg_left hv'.1 nXY]
  · linarith only [mul_le_mul_of_nonneg_left hp'.2 nY,
      mul_le_mul_of_nonneg_left hu'.1 nX, mul_le_mul_of_nonneg_left hv'.2 nXY]

/-- If the error bound lies below a common modulus of the three
integer coefficients, the three points are exactly collinear. -/
theorem triangle_vanishes {X Y L P U V : ℤ} {a b w : ℝ}
    (hY : 1 ≤ Y) (hXY : Y ≤ X) (dX : L ∣ X-1) (dY : L ∣ Y-1)
    (hp : |(P:ℝ)-(a*X+b)| ≤ w*X) (hu : |(U:ℝ)-(a*Y+b)| ≤ w*Y)
    (hv : |(V:ℝ)-(a+b)| ≤ w) (small : 2*w*Y*((X:ℝ)-1) < L) :
    (Y-1)*P - (X-1)*U + (X-Y)*V = 0 := by
  have dXY : L ∣ X-Y := by simpa using dvd_sub dX dY
  have dv := dvd_add (dvd_sub (dvd_mul_of_dvd_left dY P) (dvd_mul_of_dvd_left dX U))
    (dvd_mul_of_dvd_left dXY V)
  have bd := (weighted_triangle (by exact_mod_cast hY) (by exact_mod_cast hXY) hp hu hv).trans_lt small
  have strict : |(Y-1)*P - (X-1)*U + (X-Y)*V| < L := by exact_mod_cast bd
  by_contra ne
  exact (not_le_of_gt strict) (Int.le_of_dvd (abs_pos.mpr ne) (by
    rcases le_or_gt 0 ((Y-1)*P - (X-1)*U + (X-Y)*V) with h | h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_neg h, dvd_neg]))

/-- The available modulus is the decimal repunit at the gcd of the
two exponent differences. -/
theorem triangle_modulus (u v : ℕ) :
    (10:ℤ)^(u.gcd v)-1 ∣ 10^u-1 ∧ (10:ℤ)^(u.gcd v)-1 ∣ 10^v-1 := by
  have mono {e f : ℕ} (h : e ∣ f) : (10:ℤ)^e-1 ∣ 10^f-1 := by
    obtain ⟨n, rfl⟩ := h
    rw [pow_mul]
    exact sub_one_dvd_pow_sub_one _ _
  exact ⟨mono (Nat.gcd_dvd_left _ _), mono (Nat.gcd_dvd_right _ _)⟩

/-- For any common modulus L, the integer-valued determinant vanishes at
the stronger threshold 2 A 10^(d₃-d₂) < L 10^d₁. -/
theorem decimal_triangle_at_modulus {d₁ d₂ d₃ : ℕ} {P U V L : ℤ} {a b A : ℝ}
    (h₁ : d₁ ≤ d₂) (h₂ : d₂ ≤ d₃) (hA : 0 ≤ A)
    (dX : L ∣ (10:ℤ)^(d₃-d₁)-1) (dY : L ∣ (10:ℤ)^(d₃-d₂)-1)
    (small : 2*A*10^(d₃-d₂) < (L:ℝ)*10^d₁)
    (hp : |(P:ℝ)-(a*10^(d₃-d₁)+b)| ≤ A/10^d₁)
    (hu : |(U:ℝ)-(a*10^(d₃-d₂)+b)| ≤ A/10^d₂)
    (hv : |(V:ℝ)-(a+b)| ≤ A/10^d₃) :
    ((10:ℤ)^(d₃-d₂)-1)*P - (10^(d₃-d₁)-1)*U +
      (10^(d₃-d₁)-10^(d₃-d₂))*V = 0 := by
  have factor (d : ℕ) (hd : d ≤ d₃) :
      A / (10:ℝ)^d = (A/10^d₃)*10^(d₃-d) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
  apply triangle_vanishes (L:=L) (a:=a) (b:=b) (w:=A/10^d₃)
  · exact one_le_pow₀ (by norm_num)
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  · exact dX
  · exact dY
  · push_cast
    rwa [← factor d₁ (h₁.trans h₂)]
  · push_cast
    rwa [← factor d₂ h₂]
  · exact hv
  · push_cast
    have nn : 0 ≤ 2*(A/(10:ℝ)^d₃)*10^(d₃-d₂) := by positivity
    calc
      2*(A/10^d₃)*10^(d₃-d₂)*(10^(d₃-d₁)-1) ≤
          2*(A/10^d₃)*10^(d₃-d₂)*10^(d₃-d₁) := by linarith
      _ = 2*(A/10^d₁)*10^(d₃-d₂) := by rw [factor d₁ (h₁.trans h₂)]; ring
      _ = (2*A*10^(d₃-d₂))/10^d₁ := by ring
      _ < L := (div_lt_iff₀ (by positivity)).mpr small

/-- Direct critical-window theorem with integer decimal abscissas
10^(d₃-d₁), 10^(d₃-d₂), 1. Here A=C/N. -/
theorem decimal_triangle {d₁ d₂ d₃ : ℕ} {P U V : ℤ} {a b A : ℝ}
    (h₁ : d₁ ≤ d₂) (h₂ : d₂ ≤ d₃) (h₃ : d₃ ≤ d₁+d₂)
    (hA : 0 ≤ A) (small : 2*A < 1)
    (hp : |(P:ℝ)-(a*10^(d₃-d₁)+b)| ≤ A/10^d₁)
    (hu : |(U:ℝ)-(a*10^(d₃-d₂)+b)| ≤ A/10^d₂)
    (hv : |(V:ℝ)-(a+b)| ≤ A/10^d₃) :
    ((10:ℤ)^(d₃-d₂)-1)*P - (10^(d₃-d₁)-1)*U +
      (10^(d₃-d₁)-10^(d₃-d₂))*V = 0 := by
  apply decimal_triangle_at_modulus h₁ h₂ hA (L:=1) (one_dvd _) (one_dvd _) _ hp hu hv
  have hh : (10:ℝ)^(d₃-d₂) ≤ 10^d₁ :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  push_cast
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_lt
    (mul_lt_mul_of_pos_right small (by positivity))

end DecimalBlocks.PrimeWindowNormalizedPhase
