import Mathlib.Tactic
import Mathlib.Data.Rat.Sqrt

namespace DecimalBlocks.PrimeWindowShortMantissas

/-- Eliminate both choices of a square root without division in a residue ring. -/
theorem pair_quartic {R : Type*} [CommRing R] (B Z T p y a b : R)
    (first : B*p^2 = Z*a) (last : B*y^2 = Z*b) :
    (B*(y-T*p)^2-Z*(T^2*a+b))^2 = 4*Z^2*T^2*a*b := by
  have cross : B*(y-T*p)^2-Z*(T^2*a+b) = -2*B*T*p*y := by
    linear_combination T^2*first + last
  rw [cross]
  calc (-2*B*T*p*y)^2 = 4*T^2*(B*p^2)*(B*y^2) := by ring
       _ = _ := by rw [first,last]; ring

/-- For exponents near the middle of an odd period, use 10 Z² = 1
before bounding the size of the integer representative. -/
theorem midpoint_eliminant {R : Type*} [CommRing R] (B Z T h a b : R)
    (root : 10*Z^2 = 1)
    (quartic : (B*h^2-Z*(T^2*a+b))^2 = 4*Z^2*T^2*a*b) :
    (10*B^2*h^4+(T^2*a-b)^2)^2 = 40*(B*h^2*(T^2*a+b))^2 := by
  have linear : 10*B^2*h^4+(T^2*a-b)^2 = 20*Z*(B*h^2*(T^2*a+b)) := by
    linear_combination 10*quartic - (T^2*a-b)^2*root
  rw [linear]
  linear_combination 40*(B*h^2*(T^2*a+b))^2 * root

/-- The central eliminant cannot vanish over the integers when its second factor is nonzero. -/
theorem forty_obstruction (x y : ℤ) (hy : y ≠ 0) : x^2 ≠ 40*y^2 := by
  intro eq
  have yr : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have eqr : (x : ℚ)^2 = 40*(y : ℚ)^2 := by exact_mod_cast eq
  have hs : IsSquare ((40:ℕ) : ℚ) := by
    refine ⟨(x:ℚ)/y, ?_⟩
    field_simp
    nlinarith only [eqr]
  exact (by decide : ¬ IsSquare (40:ℕ)) (Rat.isSquare_natCast_iff.mp hs)

/-- Lifting the first quartic on an outer phase interval supplies rational
square roots for both individual targets, even if their short factors differ. -/
theorem rational_roots (T h a b : ℚ) (ht : T ≠ 0) (hh : h ≠ 0)
    (quartic : (h^2-(T^2*a+b))^2 = 4*T^2*a*b) :
    ∃ u v : ℚ, u^2=a ∧ v^2=b ∧ v-T*u=h := by
  let u := (b-T^2*a-h^2)/(2*T*h)
  have first : u^2 = a := by
    dsimp [u]; field_simp; linear_combination quartic
  have slope : 2*T*h*u = b-T^2*a-h^2 := by
    dsimp [u]; field_simp
  refine ⟨u,h+T*u,first,?_,by ring⟩
  linear_combination T^2*first + slope

/-- At the first excluded square denominator, the same affine identity gives
both a primitive numerator and a norm in the specified residue class. -/
theorem sharp_example (B P Q u G : ℤ) (eq : B*P-u*Q=1) (factor : G ∣ Q) :
    IsCoprime P Q ∧ G ∣ B^2*(P^2-2*Q^2)-1 := by
  refine ⟨⟨B, -u, by linarith only [eq]⟩, ?_⟩
  have form : B^2*(P^2-2*Q^2)-1 = Q*(u*(B*P+1)-2*B^2*Q) := by
    linear_combination (B*P+1)*eq
  rw [form]
  exact dvd_mul_of_dvd_left factor _

/-- After the denominator has been cleared at 2 and 5, a positive
reciprocal with denominator less than N leaves a usable margin. -/
theorem middle_margin (N T Z : ℝ) (hn : 2 ≤ N) (hz : 1 ≤ Z)
    (gap : 3*N^2*Z < T) : (T+1)/N < T/(N-1)-Z := by
  have npos : 0 < N := by linarith
  have denpos : 0 < N-1 := by linarith
  have reduced : (T+1)*(N-1) < N*(T-Z*(N-1)) := by
    nlinarith only [gap, mul_nonneg npos.le (sub_nonneg.mpr hz),
      mul_nonneg (sq_nonneg N) (show 0 ≤ Z by linarith)]
  rw [lt_sub_iff_add_lt, lt_div_iff₀ denpos]
  have res := (div_lt_iff₀ npos).mpr (show (T+1)*(N-1) < (T-Z*(N-1))*N by
    simpa only [mul_comm N] using reduced)
  rw [add_mul, div_mul_eq_mul_div]
  linarith only [res]

end DecimalBlocks.PrimeWindowShortMantissas
