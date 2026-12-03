import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace DecimalBlocks.UnitWindowPrimePhase

/-- Multiplication by any integral power of the totally positive unit moves the
logarithmic phase by that integer, including for negative powers. -/
theorem unit_phase {u η : ℝ} (hu : 0 < u) (hη : 1 < η) (m : ℤ) :
    Real.log (u * η ^ m) / Real.log η = Real.log u / Real.log η + m := by
  have pos : 0 < η := by linarith
  have den := (Real.log_pos hη).ne'
  rw [Real.log_mul hu.ne' (zpow_pos pos m).ne', Real.log_zpow]
  field_simp

/-- The actual real numerator has a one-sided relative correction, with
the endpoint power U and the earlier power V. -/
theorem relative_correction {C U V e p : ℝ} (hU : 0 < U) (hC : 0 < C)
    (he : |e| ≤ C * V / 10) (hp : p = C * (U-V) + e) :
    9/10 * (V/U) ≤ 1-p/(C*U) ∧ 1-p/(C*U) ≤ 11/10 * (V/U) := by
  obtain ⟨lo,hi⟩ := abs_le.mp he
  have hCU := mul_pos hC hU
  have norm : 1-p/(C*U)=(C*U-p)/(C*U) := by field_simp
  have scale (a : ℝ) : a*(V/U) = (a*C*V)/(C*U) := by
    field_simp
    ring
  rw [norm, scale, scale, div_le_div_iff_of_pos_right hCU,
    div_le_div_iff_of_pos_right hCU]
  constructor
  · nlinarith
  · nlinarith

/-- Bounds for the one-sided logarithmic error on an endpoint cluster. -/
theorem log_correction {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/8) :
    z ≤ -Real.log (1-z) ∧ -Real.log (1-z) ≤ 8/7*z := by
  have pos : 0 < 1-z := by linarith
  constructor
  · linarith [Real.log_le_sub_one_of_pos pos]
  · have h := Real.one_sub_inv_le_log_of_pos pos
    have hx : (1-z)⁻¹ ≤ 1+8/7*z := by
      rw [inv_le_iff_one_le_mul₀ pos]
      nlinarith [mul_nonneg hz (show 0 ≤ 1/8-z by linarith)]
    linarith

/-- A uniform separation of ideal rotation points transfers to the measured
phases. Quantification over all integers makes this a circle estimate. -/
theorem different_endpoints {x y a b ρ ε : ℝ}
    (hx : |x-a| ≤ ε) (hy : |y-b| ≤ ε)
    (sep : ∀ z : ℤ, ρ ≤ |a-b-z|) (z : ℤ) :
    ρ - 2*ε ≤ |x-y-z| := by
  have bound : |a-b-z| ≤ |a-x| + |x-y-z| + |y-b| := by
    calc
      _ = |(a-x+(x-y-z))+(y-b)| := by congr 1; ring
      _ ≤ |a-x+(x-y-z)|+|y-b| := abs_add_le _ _
      _ ≤ _ := by linarith [abs_add_le (a-x) (x-y-z)]
  rw [abs_sub_comm a x] at bound
  linarith [sep z]

/-- A reduced approximant alone proves the orbit gap on a half denominator.
This verifies the finite arithmetic input to the common-scale estimate
without invoking the best-approximation theorem. -/
theorem rational_rotation_gap {a b h : ℤ} {β : ℝ} (cop : IsCoprime b a)
    (hp : 0 < h) (short : 2*h ≤ b)
    (approx : |(b:ℝ)*β-a| ≤ 1/b) (z : ℤ) :
    1/(2*(b:ℝ)) ≤ |(h:ℝ)*β-z| := by
  have nz : a*h-b*z ≠ 0 := by
    intro he
    have dv : b ∣ h := cop.dvd_of_dvd_mul_left ⟨z,sub_eq_zero.mp he⟩
    have := Int.le_of_dvd hp dv
    omega
  have zi : (1:ℤ) ≤ |a*h-b*z| := by
    have := abs_pos.mpr nz
    omega
  have one : (1:ℝ) ≤ |(a:ℝ)*h-b*z| := by exact_mod_cast zi
  have hh : (0:ℝ) < h := by exact_mod_cast hp
  have small : (2:ℝ)*h ≤ b := by exact_mod_cast short
  have hb : (0:ℝ) < b := by linarith
  have pro : |(h:ℝ)*((b:ℝ)*β-a)| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos hh]
    calc
      _ ≤ (h:ℝ)*(1/b) := mul_le_mul_of_nonneg_left approx hh.le
      _ = (h:ℝ)/b := by ring
      _ ≤ 1/2 := (div_le_div_iff₀ hb (by norm_num)).2 (by linarith)
  have bound : |(a:ℝ)*h-b*z| ≤ (b:ℝ)*|(h:ℝ)*β-z|+1/2 := by
    calc
      _ = |(b:ℝ)*(h*β-z)-h*(b*β-a)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos hb]; linarith)
  apply (div_le_iff₀ (by positivity : 0 < 2*(b:ℝ))).2
  nlinarith

/-- Lags at a common endpoint are separated at the larger of their two
correction scales, even when the endpoint rotation is identical. -/
theorem same_endpoint {x y s t : ℝ} (ht : t ≤ s/10)
    (hx : 9/10*s ≤ x) (hy : y ≤ 13/10*t) :
    77/100*s ≤ x-y := by linarith

/-- A difference of quadratic integers has nonzero integer norm. Bounding its
conjugate therefore spaces its first real embedding, uniformly in the strip. -/
theorem embedding_gap {u v u' v' R : ℝ} (hR : 0 < R)
    (norm : 1 ≤ |(u-u')*(v-v')|) (width : |v-v'| ≤ R) :
    1/R ≤ |u-u'| := by
  rw [div_le_iff₀ hR]
  rw [abs_mul] at norm
  exact norm.trans (mul_le_mul_of_nonneg_left width (abs_nonneg _))

/-- The lift has a plus sign in front of the residue exponent. Replacing
the representative and adding a full period changes it by an integer. -/
theorem conductor_phase_lift {u η : ℝ} (hu : 0 < u) (hη : 1 < η)
    (j h k R : ℤ) (hR : R ≠ 0) :
    (Real.log (u*η^h) / Real.log η + ((j-h+R*k:ℤ):ℝ)) / R =
      (Real.log u / Real.log η + j) / R + k := by
  rw [unit_phase hu hη]
  push_cast
  have nz : (R:ℝ) ≠ 0 := by exact_mod_cast hR
  field_simp
  ring

/-- With equal signed norm, the error in the second coefficient is given
exactly by the first-embedding error and a bounded factor. -/
theorem numerator_gap {u v U V F : ℝ} (hn : u*v=F) (hN : U*V=F) :
    (u-U)*(u*U+F) = u*U*((u-v)-(U-V)) := by
  linear_combination U*hn-u*hN

/-- A lifted element and the prescribed denominator have second coordinates
in the same integer lattice. Its mesh gives a strict recovery threshold. -/
theorem recover_multiple {f b Q : ℤ} (hf : 0 < f) (hb : f ∣ b)
    (hQ : f ∣ Q) (close : |b-Q| < f) : b=Q := by
  obtain ⟨k,h⟩ := dvd_sub hb hQ
  rw [h,abs_mul,abs_of_pos hf] at close
  by_contra ne
  have kn : k ≠ 0 := by
    intro hk
    rw [hk,mul_zero] at h
    exact ne (sub_eq_zero.mp h)
  have kp := abs_pos.mpr kn
  have kge : 1 ≤ |k| := by omega
  nlinarith [mul_le_mul_of_nonneg_left kge hf.le]

/-- Compatibility of the corrected phase through the tower of decimal
conductors, where consecutive projective orders differ by a factor ten. -/
theorem tenfold_phase {x : ℝ} {j j' R : ℤ} (hR : R ≠ 0)
    (lift : R ∣ j'-j) : ∃ k : ℤ,
    10*((x+j')/(10*R))=(x+j)/R+k := by
  obtain ⟨k,h⟩ := lift
  refine ⟨k,?_⟩
  have eq : j'=j+R*k := by linarith
  rw [eq]
  push_cast
  have nz : (R:ℝ) ≠ 0 := by exact_mod_cast hR
  field_simp
  ring

/-- The scalar lift in the full embedding strip recovers the specified
physical denominator, with any mark on the original pair of integers.
The mark may impose the signed prime norm and the lower edge of the band. -/
theorem exact_strip_iff (mark : ℤ → ℤ → Prop) {f Q : ℤ} (hf : 0 < f)
    (divQ : f ∣ Q) {rad : ℝ} (small : rad ≤ (f:ℝ)/4) :
    (∃ A B : ℤ, f ∣ B ∧ mark A B ∧ |(A:ℝ)-Real.sqrt 2*B| < rad ∧
      |((A:ℝ)+Real.sqrt 2*B)-2*Real.sqrt 2*Q| < (f:ℝ)/4) ↔
    (∃ A : ℤ, mark A Q ∧ |(A:ℝ)-Real.sqrt 2*Q| < rad) := by
  constructor
  · rintro ⟨A,B,divB,hmark,err,arch⟩
    have sqrtOne : (1:ℝ) ≤ Real.sqrt 2 := by
      have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      nlinarith [Real.sqrt_nonneg 2]
    have eq : 2*Real.sqrt 2*((B:ℝ)-Q) =
        (((A:ℝ)+Real.sqrt 2*B)-2*Real.sqrt 2*Q)-((A:ℝ)-Real.sqrt 2*B) := by ring
    have gap : |2*Real.sqrt 2*((B:ℝ)-Q)| < (f:ℝ)/4 + rad := by
      rw [eq]
      have tri := abs_sub_le (((A:ℝ)+Real.sqrt 2*B)-2*Real.sqrt 2*Q)
        (0:ℝ) ((A:ℝ)-Real.sqrt 2*B)
      simp only [sub_zero, zero_sub, abs_neg] at tri
      exact tri.trans_lt (add_lt_add arch err)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt 2)] at gap
    have smallGap : |(B:ℝ)-Q| < f := by
      have nn := abs_nonneg ((B:ℝ)-Q)
      have bound := mul_le_mul_of_nonneg_right sqrtOne nn
      have fp : (0:ℝ) < f := by exact_mod_cast hf
      nlinarith
    have same := recover_multiple hf divB divQ (by exact_mod_cast smallGap)
    exact ⟨A, same ▸ hmark, same ▸ err⟩
  · rintro ⟨A,hmark,err⟩
    refine ⟨A,Q,divQ,hmark,err,?_⟩
    convert err.trans_le small using 1
    ring_nf

/-- The defect of a power on the unit interval grows by at most its exponent. -/
theorem one_sub_power_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    1 - x^n ≤ (n:ℝ)*(1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hn : x^n ≤ 1 := pow_le_one₀ hx hx'
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hx')]

/-- The polynomial cutoff remains in the unit interval for every exponent. -/
theorem cutoff_range {K : ℝ} (hK : 0 ≤ K) (hK' : K ≤ 1) (s : ℕ) :
    0 ≤ 1-(1-K^s)^s ∧ 1-(1-K^s)^s ≤ 1 := by
  have kp : 0 ≤ K^s := pow_nonneg hK _
  have kn : K^s ≤ 1 := pow_le_one₀ hK hK'
  have hp : 0 ≤ 1-K^s := sub_nonneg.mpr kn
  have hn : 1-K^s ≤ 1 := by linarith
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hp hn), by linarith [pow_nonneg hp s]⟩

/-- Near each endpoint the cutoff error is bounded by a power of the
distance to that endpoint. -/
theorem cutoff_errors {K : ℝ} (hK : 0 ≤ K) (hK' : K ≤ 1) (s : ℕ) :
    let w := 1-(1-K^s)^s
    1-w ≤ ((s:ℝ)*(1-K))^s ∧ w ≤ (s:ℝ)*K^s := by
  dsimp only
  have kp : 0 ≤ K^s := pow_nonneg hK _
  have kn : K^s ≤ 1 := pow_le_one₀ hK hK'
  have hp : 0 ≤ 1-K^s := sub_nonneg.mpr kn
  constructor
  · simpa only [sub_sub_cancel] using
      pow_le_pow_left₀ hp (one_sub_power_bound hK hK' s) s
  · simpa only [sub_sub_cancel] using
      one_sub_power_bound hp (by linarith : 1-K^s ≤ 1) s

/-- Shifting a finite Fourier window to an integer carrier does not amplify
false points. At a genuine point the loss in its real part is quadratic. -/
theorem carrier_bounds {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (y : ℝ) :
    |w*Real.cos y| ≤ w ∧ 1-w*Real.cos y ≤ (1-w)+y^2/2 := by
  constructor
  · rw [abs_mul, abs_of_nonneg hw.1]
    simpa using mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨Real.neg_one_le_cos y, Real.cos_le_one y⟩) hw.1
  · have cosBound : 1-Real.cos y ≤ y^2/2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x:=y)]
    have h := mul_le_mul_of_nonneg_left cosBound hw.1
    have t := mul_le_mul_of_nonneg_right hw.2 (sq_nonneg y)
    nlinarith

end DecimalBlocks.UnitWindowPrimePhase
