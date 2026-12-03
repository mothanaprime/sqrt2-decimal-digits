import Mathlib.Tactic

namespace DecimalBlocks.GapLayerUniform

/-- A coefficient for one deletion step, independent of the dilation and radius. -/
def nextCoefficient (C c : ℝ) : ℝ := C * (1 + c + (1 + 2*c)^3)

/-- The linear term keeps its inverse dilation; the cubic already has one outside. -/
theorem deletion_step {C c R d E E' : ℝ} {t : ℕ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hR : 1 ≤ R) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hE : 0 ≤ E) (hprev : E ≤ c * (R + R^t / d))
    (hstep : E' ≤ C * (R + E + (R + E)^3 / d)) :
    E' ≤ nextCoefficient C c * (R + R^(t*3) / d) := by
  have hdpos : 0 < d := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hRt : R ≤ R^t := (pow_one R).symm.le.trans (pow_le_pow_right₀ hR ht)
  have hdt : R^t / d ≤ R^t := div_le_self (pow_nonneg hR0 _) hd
  have hmono : R^t / d ≤ R^(t*3) / d :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hR (by omega)) hdpos.le
  have hP : 0 ≤ R^(t*3) / d := by positivity
  have hlinear : R + E ≤ (1+c) * (R + R^(t*3)/d) := by
    nlinarith only [hprev, mul_le_mul_of_nonneg_left hmono hc, hP]
  have hcubic : R + E ≤ (1+2*c)*R^t := by
    nlinarith only [hprev,hRt,mul_le_mul_of_nonneg_left hRt hc,
      mul_le_mul_of_nonneg_left hdt hc]
  have hp := pow_le_pow_left₀ (add_nonneg hR0 hE) hcubic 3
  rw [mul_pow, ← pow_mul] at hp
  have hs : 0 ≤ (1+2*c)^3 := by positivity
  calc
    E' ≤ C * (R+E+(R+E)^3/d) := hstep
    _ ≤ C * ((1+c)*(R+R^(t*3)/d) + ((1+2*c)^3*R^(t*3))/d) :=
      mul_le_mul_of_nonneg_left (add_le_add hlinear
        (div_le_div_of_nonneg_right hp hdpos.le)) hC
    _ ≤ nextCoefficient C c * (R+R^(t*3)/d) := by
      unfold nextCoefficient
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        _ = (1+c)*(R+R^(t*3)/d) + (1+2*c)^3*(R^(t*3)/d) := by ring
        _ ≤ (1+c)*(R+R^(t*3)/d) + (1+2*c)^3*(R+R^(t*3)/d) := by
          exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) hs) _
        _ = _ := by ring

def coefficient (C a : ℝ) : ℕ → ℝ
  | 0 => a
  | i+1 => nextCoefficient C (coefficient C a i)

private theorem coefficient_nonneg {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (i : ℕ) :
    0 ≤ coefficient C a i := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    change 0 ≤ C * (1+coefficient C a i+(1+2*coefficient C a i)^3)
    positivity

/-- Uniform over all dilation factors. Each fixed depth has its own coefficient. -/
theorem deletion_layers {C a R d : ℝ} (E : ℕ → ℝ) (m : ℕ)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hE : ∀ i, 0 ≤ E i) (hinit : E 0 ≤ a * (R + R/d))
    (hstep : ∀ i < m, E (i+1) ≤ C * (R+E i+(R+E i)^3/d)) :
    E m ≤ coefficient C a m * (R + R^(3^m)/d) := by
  have ind : ∀ i ≤ m, E i ≤ coefficient C a i * (R + R^(3^i)/d) := by
    intro i
    induction i with
    | zero => intro _; simpa [coefficient] using hinit
    | succ i ih =>
      intro him
      have hi : i < m := by omega
      simpa only [coefficient, pow_succ 3 i] using
        deletion_step hC (coefficient_nonneg hC ha i) hR hd
          (show 1 ≤ (3:ℕ)^i from Nat.one_le_pow _ _ (by decide)) (hE i)
          (ih hi.le) (hstep i hi)
  exact ind m le_rfl

/-- The square-root lower bound for the count A and an interval cover
together eliminate the dilation from the final power bound. -/
theorem eliminate_dilation {R d A M C K : ℝ} {t : ℕ}
    (hR : 1 ≤ R) (hd : 0 < d) (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (ht : 1 ≤ t) (hcount : A ≤ C*(R+R^t/d))
    (hsquare : M ≤ K*A^2) (hcover : M ≤ C*R*d*(A+R)) :
    M ≤ (C*(2*C+1)+K*(2*C)^2) * R^(t+1) := by
  have hR0 : 0 ≤ R := by linarith
  have hp : 0 ≤ R^(t+1) := by positivity
  by_cases h : d*R ≤ R^t
  · have hbound : d*(A+R) ≤ (2*C+1)*R^t := by
      have hh := mul_le_mul_of_nonneg_right hcount hd.le
      have heq : C*(R+R^t/d)*d = C*(R*d+R^t) := by
        field_simp
      rw [heq] at hh
      nlinarith only [hh,h,mul_le_mul_of_nonneg_left h hC]
    calc
      M ≤ C*R*d*(A+R) := hcover
      _ = C*R*(d*(A+R)) := by ring
      _ ≤ C*R*((2*C+1)*R^t) := mul_le_mul_of_nonneg_left hbound (mul_nonneg hC hR0)
      _ = (C*(2*C+1))*R^(t+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp
  · have hratio : R^t/d ≤ R := (div_le_iff₀ hd).mpr (by linarith)
    have hbound : A ≤ (2*C)*R := by
      nlinarith only [hcount,mul_le_mul_of_nonneg_left hratio hC]
    have hs := pow_le_pow_left₀ hA hbound 2
    rw [mul_pow] at hs
    have hpow : R^2 ≤ R^(t+1) := pow_le_pow_right₀ hR (by omega)
    calc
      M ≤ K*A^2 := hsquare
      _ ≤ K*((2*C)^2*R^2) := mul_le_mul_of_nonneg_left hs hK
      _ = (K*(2*C)^2)*R^2 := by ring
      _ ≤ (K*(2*C)^2)*R^(t+1) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hp


/-- The exponent of the auxiliary scale U after processing i layers. -/
def auxiliaryExponent : ℕ → ℕ
  | 0 => 0
  | i+1 => 3 * auxiliaryExponent i + 1

theorem auxiliaryExponent_identity (i : ℕ) : 2 * auxiliaryExponent i + 1 = 3^i := by
  induction i with
  | zero => decide
  | succ i ih => rw [auxiliaryExponent, pow_succ, ← ih]; omega

def auxiliaryCoefficient (C : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => C * (auxiliaryCoefficient C i + (auxiliaryCoefficient C i)^3)

private theorem auxiliaryCoefficient_nonneg {C : ℝ} (hC : 0 ≤ C) (i : ℕ) :
    0 ≤ auxiliaryCoefficient C i := by
  induction i with
  | zero => norm_num [auxiliaryCoefficient]
  | succ i ih => rw [auxiliaryCoefficient]; positivity

/-- Keep residual savings when d is large compared to R².
The choice U = 1 + R²/d meets both hypotheses on U. -/
theorem auxiliary_layers {C R d U : ℝ} (Z : ℕ → ℝ) (m : ℕ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hd : 0 < d) (hU : 1 ≤ U) (hscale : R^2/d ≤ U)
    (hZ : ∀ i, 0 ≤ Z i) (hinit : Z 0 ≤ R)
    (hstep : ∀ i < m, Z (i+1) ≤ C*(Z i + (Z i)^3/d)) :
    Z m ≤ auxiliaryCoefficient C m * R * U^(auxiliaryExponent m) := by
  have ind : ∀ i ≤ m, Z i ≤ auxiliaryCoefficient C i * R * U^(auxiliaryExponent i) := by
    intro i
    induction i with
    | zero => intro _; simpa [auxiliaryCoefficient, auxiliaryExponent] using hinit
    | succ i ih =>
      intro him
      have hi : i < m := by omega
      let c := auxiliaryCoefficient C i
      let k := auxiliaryExponent i
      have hc : 0 ≤ c := auxiliaryCoefficient_nonneg hC i
      have hprev : Z i ≤ c*R*U^k := ih hi.le
      have hpow : U^k ≤ U^(3*k+1) := pow_le_pow_right₀ hU (by omega)
      have hlinear : Z i ≤ c*R*U^(3*k+1) :=
        hprev.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hc hR))
      have hcub := div_le_div_of_nonneg_right (pow_le_pow_left₀ (hZ i) hprev 3) hd.le
      have hU0 : 0 ≤ U := by linarith
      have hbound : (Z i)^3/d ≤ c^3*R*U^(3*k+1) := by
        calc
          _ ≤ (c*R*U^k)^3/d := hcub
          _ = (c^3*R*U^(3*k))*(R^2/d) := by
            rw [show 3*k=k*3 by omega, pow_mul]
            ring
          _ ≤ (c^3*R*U^(3*k))*U := mul_le_mul_of_nonneg_left hscale (by positivity)
          _ = c^3*R*U^(3*k+1) := by rw [pow_succ]; ring
      change Z (i+1) ≤ C*(c+c^3)*R*U^(3*k+1)
      calc
        _ ≤ C*(Z i+(Z i)^3/d) := hstep i hi
        _ ≤ C*(c*R*U^(3*k+1)+c^3*R*U^(3*k+1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hlinear hbound) hC
        _ = _ := by ring
  exact ind m le_rfl


section ModNine

/-- The scaled cube is additive in characteristic nine, including in the
polynomial ring where the decimal shape filter is applied. -/
theorem scaled_cube_add {S : Type*} [CommRing S] (h9 : (9:S) = 0) (u v : S) :
    3*(u+v)^3 = 3*u^3 + 3*v^3 := by
  calc
    3*(u+v)^3 = 3*u^3 + 3*v^3 + 9*(u*v*(u+v)) := by ring
    _ = _ := by rw [h9, zero_mul, add_zero]

/-- Modulo nine the decimal weights in a cutoff all become one. -/
theorem decimal_cut_mod_nine (c : ℕ → ℤ) (j : ℕ) :
    ((∑ i ∈ Finset.range (j+1), c i * (10:ℤ)^(j-i) : ℤ) : ZMod 9) =
      ∑ i ∈ Finset.range (j+1), (c i : ZMod 9) := by
  push_cast
  simp only [show (10:ZMod 9) = 1 by decide, one_pow, mul_one]

/-- A detected row in the quotient modulo three remains nonzero after a
single multiplication by three, now tested modulo nine. -/
theorem detected_mod_nine {a u : ℤ} (ha : ¬(3:ℤ) ∣ a) (hu : ¬(3:ℤ) ∣ u) :
    ((3*a*u : ℤ) : ZMod 9) ≠ 0 := by
  intro hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*a*u) 9).mp hz
  obtain ⟨k,hk⟩ := hd
  norm_num at hk
  have hprod : (3:ℤ) ∣ a*u := ⟨k,by nlinarith only [hk]⟩
  have hp : Prime (3:ℤ) := by norm_num
  exact (hp.dvd_mul.mp hprod).elim ha hu

end ModNine

end DecimalBlocks.GapLayerUniform
