import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowPellRampContent

/-- Exact remainder of any binary quadratic form after clearing a rational slope. -/
theorem coefficient_remainder {R : Type*} [CommRing R] (a h c P B A D X : R) :
    B^2*(a*P^2 + h*P*(D*X) + c*(D*X)^2) =
      (a*A^2+h*A*(B*D)+c*(B*D)^2)*X^2 +
      (B*P-A*X)*(a*(B*P-A*X)+(2*a*A+h*B*D)*X) := by ring

/-- When the constant Pell coefficient vanishes in a residue field, its
two linear factors give exactly the forbidden values for the row. -/
theorem pell_roots {F : Type*} [Field F] (P B A D X : F)
    (hb : B ≠ 0) (coefficient : A^2=2*(B*D)^2) :
    P^2-2*(D*X)^2=0 ↔ B*P-A*X=0 ∨ B*P+A*X=0 := by
  have h : B^2*(P^2-2*(D*X)^2)=(B*P-A*X)*(B*P+A*X) := by
    linear_combination X^2*coefficient
  rw [← mul_eq_zero, ← h, mul_eq_zero]
  simp [hb]

/-- For fixed exponential residue, a nonzero drift leaves no more than
two forbidden residues of the label. -/
theorem affine_roots {F : Type*} [Field F] (n c b u : F) (hb : b ≠ 0) :
    (c+b*n)*(c+b*n+u)=0 ↔ n= -c/b ∨ n= -(c+u)/b := by
  rw [mul_eq_zero]
  constructor
  · rintro (h|h)
    · left; apply (eq_div_iff hb).mpr; linear_combination h
    · right; apply (eq_div_iff hb).mpr; linear_combination h
  · rintro (h|h)
    · left; rw [h]; field_simp; ring
    · right; rw [h]; field_simp

/-- Extrapolating an integer intercept from one true row and the
difference of two rows gives zero at the grid origin. -/
theorem origin_intercept {p : ℤ} {n : ℕ} {drift eps : ℝ}
    (row : |(p:ℝ)+n*drift| ≤ eps) (slope : |drift| ≤ 2*eps)
    (small : eps + n*(2*eps) < 1) : p=0 := by
  have tri : |(p:ℝ)| ≤ |(p:ℝ)+n*drift|+|(n:ℝ)*drift| := by
    simpa using abs_sub ((p:ℝ)+n*drift) ((n:ℝ)*drift)
  rw [abs_mul, Nat.abs_cast] at tri
  have b := mul_le_mul_of_nonneg_left slope (show 0 ≤ (n : ℝ) by positivity)
  have lt : |(p:ℝ)| < 1 := by linarith
  have lt' : |p| < (1:ℤ) := by exact_mod_cast lt
  have := abs_lt.mp lt'
  omega

/-- On a through-origin ramp, any common prime factor of the defect and
the drift would also divide a much larger prime row norm. -/
theorem through_origin_coprime {defect drift norm : ℕ} (positive : 0 < defect)
    (size : defect < norm) (prime : norm.Prime)
    (shared : ∀ p, p.Prime → p ∣ defect → p ∣ drift → p ∣ norm) :
    defect.Coprime drift := by
  apply Nat.coprime_of_dvd
  intro p hp hdef hdiff
  have eq := (Nat.prime_dvd_prime_iff_eq hp prime).mp (shared p hp hdef hdiff)
  exact (not_le_of_gt size) (eq ▸ Nat.le_of_dvd positive hdef)

/-- Orders smaller than the two prime label factors must divide the
template period if they divide a physical lag. -/
theorem small_order_iff {o u q l : ℕ} (ho : 0 < o) (hq : q.Prime) (hl : l.Prime)
    (oq : o < q) (ol : o < l) : o ∣ u*q*l ↔ o ∣ u := by
  have cq : o.Coprime q := (hq.coprime_iff_not_dvd.mpr (fun h =>
    (not_le_of_gt oq) (Nat.le_of_dvd ho h))).symm
  have cl : o.Coprime l := (hl.coprime_iff_not_dvd.mpr (fun h =>
    (not_le_of_gt ol) (Nat.le_of_dvd ho h))).symm
  constructor
  · intro h; exact cq.dvd_of_dvd_mul_right (cl.dvd_of_dvd_mul_right h)
  · intro h; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _

/-- A finite projective direction rules out one and only one free prefix
when the public factor of the denominator is invertible. -/
theorem one_forbidden_prefix {F : Type*} [Field F] (A C X D t : F) (hx : X ≠ 0) :
    A*X+C=t*(D*X) ↔ A=t*D-C/X := by
  constructor
  · intro h; field_simp; linear_combination h
  · intro h; rw [h]; field_simp; ring

/-- Product of the values at the two conjugate roots of the reference Pell form. -/
theorem reference_resultant {R : Type*} [CommRing R] (a h c w : R) (hw : w^2=2) :
    (a*w^2+h*w+c)*(a*(-w)^2+h*(-w)+c) = (2*a+c)^2-2*h^2 := by
  calc
    _ = (a*w^2+c)^2-w^2*h^2 := by ring
    _ = _ := by rw [hw]; ring

end DecimalBlocks.PrimeWindowPellRampContent
