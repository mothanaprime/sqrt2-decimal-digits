import DecimalBlocks.UnitWindowResolution

namespace DecimalBlocks.PrimeWindowTemplateIndices

/-- An additive perturbation smaller than the distances to both neighboring
integers keeps the balanced logarithmic index unchanged. -/
theorem index_of_gap {x y δ : ℝ} (close : |x-y| < δ)
    (lower : (⌊y⌋ : ℝ)+δ ≤ y) (upper : y+δ ≤ (⌊y⌋ : ℝ)+1) :
    ⌊x⌋ = ⌊y⌋ := by
  rcases abs_lt.mp close with ⟨lo,hi⟩
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith

/-- Relative error for the two factors in the reconstruction of the balanced index. -/
theorem product_relative {x y a b : ℝ} (hx : |x-1| ≤ a) (hy : |y-1| ≤ b) :
    |x*y-1| ≤ a + b + a*b := by
  have h : x*y-1 = ((x-1)+(y-1))+(x-1)*(y-1) := by ring
  have ha : 0 ≤ a := (abs_nonneg _).trans hx
  rw [h]
  calc
    _ ≤ (|x-1|+|y-1|)+|(x-1)*(y-1)| :=
      (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
    _ ≤ _ := by rw [abs_mul]; gcongr

/-- Once the decimal modulus is cleared, the scalar correction determines
the full reduced generator in the residue ring, before projectivization. -/
theorem generator_residue {R : Type*} [CommRing R] {U p c Q : R}
    (hu : IsUnit U) (zero : U*(p-c)=0) (qzero : Q=0) (root unitInv : R) :
    (p+Q*root)*unitInv = c*unitInv := by
  have h := hu.mul_right_eq_zero.mp zero
  rw [sub_eq_zero.mp h, qzero, zero_mul, add_zero]

/-- Clearing a reduced template denominator writes the two coordinates
as multiples of v. Bezout for its numerator and g gives the converse. -/
theorem maximal_scalar_modulus {a g v A G M : ℤ} (bezout : A*a+G*g=1) :
    (M ∣ a*v ∧ M ∣ g*v) ↔ M ∣ v := by
  constructor
  · rintro ⟨ha, hg⟩
    have hv : M ∣ A*(a*v)+G*(g*v) :=
      dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hg _)
    rwa [← mul_assoc, ← mul_assoc, ← add_mul, bezout, one_mul] at hv
  · intro h
    exact ⟨dvd_mul_of_dvd_right h _, dvd_mul_of_dvd_right h _⟩

/-- An inhomogeneous phase can have at most one exceptional endpoint
among endpoints whose pairwise homogeneous phases stay separated. -/
theorem unique_phase_exception {slope c x y a b ε : ℝ}
    (hx : |slope*x+c-a| ≤ ε) (hy : |slope*y+c-b| ≤ ε)
    (sep : x ≠ y → 2*ε < |slope*(x-y)-(a-b)|) : x=y := by
  by_contra h
  have key : slope*(x-y)-(a-b)=(slope*x+c-a)-(slope*y+c-b) := by ring
  have hs := sep h
  rw [key] at hs
  linarith [abs_sub (slope*x+c-a) (slope*y+c-b)]

/-- Backward propagation of the error relative to the alternating particular
solution in a chain of exactly k-digit jumps. -/
theorem tight_deviation {N : ℝ} (e a : ℕ → ℝ)
    (step : ∀ j, e (j+1)-a (j+1)=N*(e j-a j)) (j L : ℕ) :
    e (j+L)-a (j+L)=N^L*(e j-a j) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.add_succ, step, ih, pow_succ]
    ring

/-- When the signed scalar and the balancing unit coincide at one
endpoint, both generators lie on the same explicitly parametrized line. -/
theorem common_endpoint_difference {R : Type*} [CommRing R]
    (template root unitInv endpoint x y c : R) :
    (template*(endpoint-x)+c+root*(endpoint-x))*unitInv -
    (template*(endpoint-y)+c+root*(endpoint-y))*unitInv =
      unitInv*(template+root)*(y-x) := by ring

/-- The determinant of an integral line gives its norm discriminant. -/
theorem line_discriminant (p Q a B : ℤ) :
    (2*(p*a-2*Q*B))^2-4*(a^2-2*B^2)*(p^2-2*Q^2)=8*(B*p-a*Q)^2 := by
  ring

/-- On a conductor where the template denominator is a unit and Q
vanishes, the signed norm is the prescribed scalar square. -/
theorem norm_on_common_modulus {R : Type*} [CommRing R] {p Q c B : R}
    (hu : IsUnit B) (clear : B*(p-c)=0) (zero : Q=0) :
    p^2-2*Q^2=c^2 := by
  rw [sub_eq_zero.mp (hu.mul_right_eq_zero.mp clear), zero]
  ring

end DecimalBlocks.PrimeWindowTemplateIndices
