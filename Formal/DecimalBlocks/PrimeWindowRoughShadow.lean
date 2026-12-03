import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowRoughShadow

/-- When the public factor is zero the quadratic norm is a fixed nonzero
square, independently of all free prefix digits. -/
theorem safe_divisor {F : Type*} [Field F] (A C Q X : F)
    (hx : X=0) (hq : Q=0) (hc : C≠0) : (A*X+C)^2-2*Q^2≠0 := by
  simp [hx,hq,hc]

/-- The nonzero affine coefficient makes the two possible excluded prefix
classes explicit at every split prime. -/
theorem split_classes {F : Type*} [Field F] (A C u X s : F) (hx : X≠0)
    (hs : s^2=2) : (A*X+C)^2-2*(u*X)^2=0 ↔ A=s*u-C/X ∨ A= -s*u-C/X := by
  have roots : (A*X+C)^2-2*(u*X)^2=0 ↔
      (A*X+C-s*u*X)*(A*X+C+s*u*X)=0 := by
    have eq : (A*X+C-s*u*X)*(A*X+C+s*u*X)=(A*X+C)^2-2*(u*X)^2 := by
      linear_combination -(u*X)^2*hs
    rw [eq]
  rw [roots,mul_eq_zero]
  constructor
  · rintro (h|h)
    · left; apply (eq_sub_iff_add_eq).mpr; field_simp; linear_combination h
    · right; apply (eq_sub_iff_add_eq).mpr; field_simp; linear_combination h
  · rintro (h|h)
    · left; rw [h]; field_simp
    · right; rw [h]; field_simp

/-- An inert prime has no bad class when the physical denominator is nonzero. -/
theorem inert_classes {F : Type*} [Field F] (A C X Q : F) (hq : Q≠0)
    (inert : ∀ s : F, s^2≠2) : (A*X+C)^2-2*Q^2≠0 := by
  intro h
  apply inert ((A*X+C)/Q)
  rw [div_pow, div_eq_iff (pow_ne_zero _ hq)]
  linear_combination h

/-- The integer parabolic matrix is unimodular over any commutative ring. -/
theorem parabolic_determinant {R : Type*} [CommRing R] (u v T : R) :
    (1+T*u*v)*(1-T*u*v)-(-T*u^2)*(T*v^2)=1 := by ring

/-- The exact distance after a Mobius transformation to its rational fixed
point, in denominator-cleared form. -/
theorem parabolic_gap {R : Type*} [CommRing R] (u v T a : R) :
    v*((1+T*u*v)*a-T*u^2)-u*(T*v^2*a+1-T*u*v)=v*a-u ∧
    T*v^2*a+1-T*u*v=1+T*v*(v*a-u) := by constructor <;> ring

/-- Congruence to the identity preserves the evaluated Pell form for every
numerator and denominator, even when they are chosen later. -/
theorem preserved_pell_form {R : Type*} [CommRing R] (u v T P Q : R) (hT : T=0) :
    ((1-T*u*v)*P+T*u^2*Q)^2-2*(-T*v^2*P+(1+T*u*v)*Q)^2=P^2-2*Q^2 := by
  simp [hT]

/-- Around a root the linear error coefficient is the signed square root
of the discriminant; the quadratic contribution is retained. -/
theorem root_error {R : Type*} [CommRing R] (a b c x Q e : R)
    (root : a*x^2+b*x+c=0) :
    a*(Q*x+e)^2+b*(Q*x+e)*Q+c*Q^2 = a*e^2+(2*a*x+b)*Q*e ∧
    (2*a*x+b)^2=b^2-4*a*c := by
  constructor
  · linear_combination Q^2*root
  · linear_combination 4*a*root

/-- Doubling the absolute linear contribution suffices to certify that
every screened value exceeds the lower size threshold. -/
theorem positive_norm_floor (main linear threshold : ℝ)
    (dominates : 2*|linear| ≤ main) (size : 2*threshold < main) :
    threshold < main+linear := by
  have := neg_abs_le linear
  linarith

end DecimalBlocks.PrimeWindowRoughShadow
