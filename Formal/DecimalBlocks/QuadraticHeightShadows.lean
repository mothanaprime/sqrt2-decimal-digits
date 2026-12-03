import Mathlib.Tactic

namespace DecimalBlocks.QuadraticHeightShadows

/-- The discriminant of the pullback of X²−2Y² by the adjugate of a matrix. -/
theorem pullback_discriminant (p u q v : ℤ) :
    (-2*v*u + 4*q*p)^2 - 4*(v^2-2*q^2)*(u^2-2*p^2) =
    8*(p*v-u*q)^2 := by ring

/-- The value at the primitive rational column of the matrix detects the optimal gap. -/
theorem pullback_value (p u q v : ℤ) :
    (v^2-2*q^2)*p^2 + (-2*v*u+4*q*p)*p*q + (u^2-2*p^2)*q^2 =
      (p*v-u*q)^2 := by ring

theorem pullback_zero {z : ℝ} (hz : z^2 = 2) (p u q v : ℝ) :
    (v^2-2*q^2)*(p*z+u)^2 + (-2*v*u+4*q*p)*(p*z+u)*(q*z+v) +
    (u^2-2*p^2)*(q*z+v)^2 = 0 := by
  calc
    _ = (p*v-u*q)^2*(z^2-2) := by ring
    _ = 0 := by rw [hz]; ring

/-- Distortion at the chosen rational endpoint of a continued-fraction cylinder. -/
theorem rational_column_error (p u q v z : ℝ) (hq : q ≠ 0) (h : q*z+v ≠ 0) :
    (p*z+u)/(q*z+v)-p/q = -(p*v-u*q)/(q*(q*z+v)) := by
  field_simp
  ring

/-- The derivative at a root of a quadratic of discriminant eight has fixed absolute value. -/
theorem fixed_discriminant_gap (a b c x y : ℝ) (hx : a*x^2+b*x+c=0)
    (hd : b^2-4*a*c=8) :
    |a*y^2+b*y+c| ≤ |a| * |y-x|^2 + Real.sqrt 8 * |y-x| := by
  have hs : (2*a*x+b)^2 = 8 := by
    calc
      _ = 4*a*(a*x^2+b*x+c)+(b^2-4*a*c) := by ring
      _ = 8 := by rw [hx, hd]; ring
  have hp : |2*a*x+b| = Real.sqrt 8 := by rw [← Real.sqrt_sq_eq_abs, hs]
  have h : a*y^2+b*y+c = a*(y-x)^2+(2*a*x+b)*(y-x) := by
    calc
      _ = a*(y-x)^2+(2*a*x+b)*(y-x)+(a*x^2+b*x+c) := by ring
      _ = _ := by rw [hx, add_zero]
  rw [h]
  calc
    _ ≤ |a*(y-x)^2|+|(2*a*x+b)*(y-x)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul, abs_pow, hp]

/-- Digits of twice all eligible multipliers. A nonzero contribution is always present. -/
theorem isolated_twos_digits :
    (∀ m : Fin 35, (2*m.val)/10 ≠ 7 ∧ (2*m.val)%10 ≠ 7 ∧
      (2*m.val)/10 ≤ 6 ∧ (2*m.val)%10 ≤ 8) ∧
    (2*35 / 10 = 7 ∧ 2*35 % 10 = 0) := by decide

private def decimalSevens : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, a => (if a % 10 = 7 then 1 else 0) + decimalSevens n (a / 10)

private def endpointFloor (m z : ℕ) : ℕ :=
  let p := 2718544572455427450881365418087282
  let u := 389085297536923943632380849755611
  let q := 13591349999999908640864086408640865
  let v := 1945230000000354805480548054805477
  m * 10^60 * (p*z+u) / (q*z+v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The two rational endpoints enclose all 35 products in common decimal cylinders.
    In the last 60 places of their scaled floors the first 34 products give zero
    sevens, and the last gives eighteen. -/
theorem sixty_digit_endpoints :
    (List.range 35).all (fun i =>
      let m := i+1
      let a := endpointFloor m 1
      let b := endpointFloor m 2
      (a == b) && (decimalSevens 60 a == (if m = 35 then 18 else 0))) = true := by
  decide

end DecimalBlocks.QuadraticHeightShadows
