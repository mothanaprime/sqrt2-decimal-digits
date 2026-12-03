import DecimalBlocks.PrimeStrideNormOverlap

namespace DecimalBlocks.LocalNormIsolated

/-- The Cauchy bounds for degrees and common-neighbor counts turn the
per-edge rectangle cap into the two alternatives for a single time window.
Here E, W and F count edges, unordered wedges and unoriented four-cycles. -/
theorem rectangle_moments {n E W F b : ℝ} (hn : 1 ≤ n) (he : 0 ≤ E)
    (hw : 0 ≤ W) (first : (2*E)^2 ≤ n*(2*W+2*E))
    (second : W^2 ≤ n^2*(4*F+W)) (cap : 4*F ≤ b*E) :
    E^2 ≤ 4*n^3 ∨ E^3 ≤ 2*b*n^4 := by
  by_cases small : E^2 ≤ 4*n^3
  · exact Or.inl small
  right
  have npos : 0 < n := by linarith
  have big : n ≤ E := by
    by_contra! h
    have le := mul_self_le_mul_self he h.le
    nlinarith [mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hn)]
  have high : E^2 ≤ n*W := by
    nlinarith [mul_nonneg he (sub_nonneg.mpr big)]
  have wedge : 2*n^2 ≤ W := by
    by_contra! h
    have less := mul_lt_mul_of_pos_left h npos
    nlinarith [pow_pos npos 3]
  have cycles : W^2 ≤ 8*n^2*F := by
    nlinarith [mul_nonneg hw (sub_nonneg.mpr wedge)]
  have epos := lt_of_lt_of_le npos big
  apply (mul_le_mul_iff_of_pos_left epos).mp
  calc
    E*E^3 = (E^2)*(E^2) := by ring
    _ ≤ (n*W)*(n*W) := mul_self_le_mul_self (sq_nonneg E) high
    _ = n^2 * W^2 := by ring
    _ ≤ n^2 * (8*n^2*F) := mul_le_mul_of_nonneg_left cycles (sq_nonneg n)
    _ = (2*n^4)*(4*F) := by ring
    _ ≤ (2*n^4)*(b*E) := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = E*(2*b*n^4) := by ring

/-- Oriented volume after translating one vertex of a four-cycle to the origin. -/
def volume (a b c : Fin 3 → ℝ) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0)
    + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Coefficient of sqrt(2) in the numerator of a cross ratio after
multiplication by the conjugate of its denominator. -/
theorem cross_volume (p q r x y z : ℝ) :
    let u := q*(r-p) + 2*y*(z-x)
    let v := q*(z-x) + y*(r-p)
    let w := r*(q-p) + 2*z*(y-x)
    let t := r*(y-x) + z*(q-p)
    v*w-u*t = -(p*(y*(r^2-2*z^2)-z*(q^2-2*y^2))
       -q*(x*(r^2-2*z^2)-z*(p^2-2*x^2))
       +r*(x*(q^2-2*y^2)-y*(p^2-2*x^2))) := by
  dsimp
  ring

/-- Four local Pell points give three integer-sized minors and a single
linear relation if their cross ratio is rational. -/
theorem local_pencil (A B : ℝ) (t c : Fin 3 → ℝ) :
    volume (fun i => B*t i) (fun i => A*t i+c i)
      (fun i => (A*t i+c i)^2 - 2*(B*t i)^2) =
    B*((A^2-2*B^2)*volume t c (fun i => (t i)^2)
      + 2*A*volume t c (fun i => t i*c i)
      + volume t c (fun i => (c i)^2)) := by
  simp only [volume]
  ring

theorem local_pencil_small_form {A B g u v w : ℝ}
    (hg : (A-g)^2=2*B^2) (h : (A^2-2*B^2)*u + 2*A*v + w=0) :
    2*A*(g*u+v) = g^2*u-w := by
  linear_combination h - u*hg

/-- If the third column lies on a genuine quadratic, multiplication by
the abscissa produces a nonzero Vandermonde determinant. -/
theorem quadratic_vandermonde (t : Fin 3 → ℝ) (b a : ℝ) :
    volume t (fun i => b*t i + a*(t i)^2) (fun i => t i*(b*t i + a*(t i)^2)) =
    a^2*t 0*t 1*t 2*(t 1-t 0)*(t 2-t 0)*(t 2-t 1) := by
  simp only [volume]
  ring

/-- The two vanishing minors force the four original points to be collinear,
provided their abscissas are distinct. Here the fourth point is the origin. -/
theorem affine_of_two_minors (t c : Fin 3 → ℝ)
    (z : ∀ i, t i ≠ 0) (inj : Function.Injective t)
    (u : volume t c (fun i => (t i)^2) = 0)
    (v : volume t c (fun i => t i*c i) = 0) :
    ∃ b : ℝ, ∀ i, c i = b*t i := by
  have d₁₀ : t 1 - t 0 ≠ 0 := sub_ne_zero.mpr (fun eq => by
    have h := inj eq
    exact (by decide : (1 : Fin 3) ≠ 0) h)
  have d₂₀ : t 2 - t 0 ≠ 0 := sub_ne_zero.mpr (fun eq => by
    have h := inj eq
    exact (by decide : (2 : Fin 3) ≠ 0) h)
  have d₂₁ : t 2 - t 1 ≠ 0 := sub_ne_zero.mpr (fun eq => by
    have h := inj eq
    exact (by decide : (2 : Fin 3) ≠ 1) h)
  let D := t 0*t 1*(t 1-t 0)
  let a := (c 1*t 0-c 0*t 1)/D
  let b := (c 0*(t 1)^2-c 1*(t 0)^2)/D
  have Dne : D ≠ 0 := mul_ne_zero (mul_ne_zero (z 0) (z 1)) d₁₀
  have interp : ∀ i, c i = b*t i+a*(t i)^2 := by
    intro i
    dsimp only [a,b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (eq_div_iff Dne).mpr
    dsimp only [D]
    simp only [volume] at u
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · ring
    · ring
    · linear_combination -u
  have poly := quadratic_vandermonde t b a
  rw [show c=(fun i => b*t i+a*(t i)^2) from funext interp] at v
  rw [v] at poly
  have ha : a=0 := by
    by_contra! h
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 h) (z 0)) (z 1)) (z 2)) d₁₀) d₂₀) d₂₁) poly.symm
  exact ⟨b, fun i => by simpa [ha] using interp i⟩

/-- At 3 a fully reduced four-cycle has two opposite vertex residues equal. -/
theorem opposite_mod_three : ∀ a b c d : ZMod 3,
    a ≠ c → a ≠ d → b ≠ c → b ≠ d → a=b ∨ c=d := by decide

/-- The two opposite differences are even, hence their product is zero mod 4. -/
theorem opposite_product_mod_four : ∀ a b c d : ZMod 4,
    IsUnit (c-a) → IsUnit (d-a) → IsUnit (c-b) → IsUnit (d-b) →
    (b-a)*(d-c)=0 := by decide

/-- A primitive cross ratio with nonzero quadratic coefficient a multiple
of the local modulus has large rational coefficient-denominator. -/
theorem conjugate_denominator {M v : ℤ} {w z z' : ℝ}
    (pos : 0 < M) (dvd : M ∣ v) (nonzero : v ≠ 0) (hw : 0 < w)
    (gap : (z-z')*w = 2*Real.sqrt 2*v) (upper : |z-z'| ≤ 101) :
    2*Real.sqrt 2*(M:ℝ) ≤ 101*w := by
  have le := Int.natAbs_le_of_dvd_ne_zero dvd nonzero
  have int_le : |M| ≤ |v| := by
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr le)
  rw [abs_of_pos pos] at int_le
  have real_le : (M:ℝ) ≤ |(v:ℝ)| := by exact_mod_cast int_le
  have e := congrArg abs gap
  rw [abs_mul, abs_of_pos hw, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt 2)] at e
  calc
    _ ≤ 2*Real.sqrt 2*|(v:ℝ)| := mul_le_mul_of_nonneg_left real_le (by positivity)
    _ = |z-z'| * w := e.symm
    _ ≤ 101*w := mul_le_mul_of_nonneg_right upper hw.le

end DecimalBlocks.LocalNormIsolated
