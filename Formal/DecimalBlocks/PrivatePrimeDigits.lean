import DecimalBlocks.LocalNormSeparation

namespace DecimalBlocks.PrivatePrimeDigits

open Filter
open scoped Topology

/-- Exact remainder when a candidate factor of a near-square Pell norm is
approximated by a rational times a base power. B is the shared power of ten,
U is the repunit, c is the signed cofactor, and V is the period denominator. -/
theorem cleared_remainder (s B U p V c l A Z : ℝ) (hs : s^2 = 2)
    (norm : p^2-2*(B*U)^2 = c*l) :
    (2*s*B)*(V*p*U-s*V*B*U^2)-c*A*Z =
      c*(V*l-A*Z)-V*(p-s*B*U)^2 := by
  linear_combination V*norm - V*(B*U)^2*hs

/-- The closed prefix interval includes constant strings of the largest digit,
whose infinite periodic continuation can be a base-expansion endpoint. -/
theorem prefix_interval {y t a w : ℝ}
    (hy : a ≤ y) (hy' : y ≤ a+w) (ht : a ≤ t) (ht' : t ≤ a+w) :
    |y-t| ≤ w := abs_le.mpr ⟨by linarith, by linarith⟩

/-- The cancellation uses the cofactor only once in the product estimate;
S is its part supported outside the chosen set of places. -/
theorem product_budget (V S A c B z gap l D : ℝ)
    (hV : 0 ≤ V) (hS : 0 ≤ S) (hA : 0 ≤ A) (hc : 1 ≤ c)
    (hB : 0 < B) (hg : 0 < gap) (ht : gap ≤ z)
    (hl : 0 ≤ l) (hD : c*l ≤ D) (height : A*z ≤ V*l) :
    V^4*S*A*(1+c*z/gap)/B ≤ 2*V^5*S*D/(B*gap) := by
  have hd : l ≤ D := (by nlinarith only [mul_nonneg (sub_nonneg.mpr hc) hl, hD])
  have t₁ : A*gap ≤ V*D := (mul_le_mul_of_nonneg_left ht hA).trans
    (height.trans (mul_le_mul_of_nonneg_left hd hV))
  have t₂ : A*c*z ≤ V*D := by
    nlinarith only [mul_le_mul_of_nonneg_left height (show 0≤c by linarith),
      mul_le_mul_of_nonneg_left hD hV]
  have sum : A*gap + A*c*z ≤ 2*V*D := by linarith
  have pos : 0 ≤ V^4*S := by positivity
  field_simp [hB.ne', hg.ne']
  rw [mul_comm gap B, div_le_div_iff_of_pos_right (mul_pos hB hg)]
  nlinarith only [mul_le_mul_of_nonneg_left sum pos]

/-- A block occupying a fixed fraction of the factor's digits puts a
right-interior isolated hit into the initial segment of the observation. -/
theorem periodic_factor_cutoff {ρ i d H k L s cofac f : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hH : 0 ≤ H) (hk : 0 ≤ k) (hLag : d ≤ H)
    (block : ρ*f ≤ L) (period : s ≤ ρ*f/20) (small : cofac ≤ ρ*f/4)
    (budget : L ≤ d+5*s+cofac+ρ*i/16) (dominant : i-k-1 < 2*f) :
    ρ*i < 16*(H+k+1) := by
  have h := mul_lt_mul_of_pos_left dominant hρ
  have hk' := mul_nonneg (sub_nonneg.mpr hρ') (show 0≤k+1 by linarith)
  nlinarith

/-- For a fixed rational hyperplane one clears the coefficients to integers.
X0/X1 tends to sqrt(2), X2/X1 = X3/X2 = r tends to zero,
and X4/X3 = g tends to zero without vanishing. -/
theorem no_fixed_hyperplane (a b c d f : ℤ) (x r g : ℕ → ℝ)
    (hx : Tendsto x atTop (𝓝 (Real.sqrt 2)))
    (hr : Tendsto r atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0))
    (ur : ∀ n, r n ≠ 0) (ug : ∀ n, g n ≠ 0)
    (eq : ∀ n, (a:ℝ)*x n+b + r n*((c:ℝ)+r n*((d:ℝ)+f*g n))=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f=0 := by
  have limd : Tendsto (fun n => (d:ℝ)+f*g n) atTop (𝓝 (d:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(d:ℝ))).add
      ((tendsto_const_nhds (x:=(f:ℝ))).mul hg)
  have limc : Tendsto (fun n => (c:ℝ)+r n*((d:ℝ)+f*g n)) atTop (𝓝 (c:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(c:ℝ))).add (hr.mul limd)
  have lima := (((tendsto_const_nhds (x:=(a:ℝ))).mul hx).add
    (tendsto_const_nhds (x:=(b:ℝ)))).add (hr.mul limc)
  have zero : (a:ℝ)*Real.sqrt 2+b=0 := by
    simpa using tendsto_nhds_unique lima (tendsto_const_nhds.congr fun n => (eq n).symm)
  have ha : a=0 := by
    by_contra bad
    apply (irrational_sqrt_two.intCast_mul bad).ne_int (-b)
    push_cast
    linarith
  subst a
  simp at zero
  subst b
  have zc (n : ℕ) : (c:ℝ)+r n*((d:ℝ)+f*g n)=0 := by
    have h := eq n
    simp only [Int.cast_zero, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (ur n)
  have hc : c=0 := by
    exact_mod_cast tendsto_nhds_unique limc (tendsto_const_nhds.congr fun n => (zc n).symm)
  subst c
  have zd (n : ℕ) : (d:ℝ)+f*g n=0 := by
    have h := zc n
    simp only [Int.cast_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (ur n)
  have hd : d=0 := by
    exact_mod_cast tendsto_nhds_unique limd (tendsto_const_nhds.congr fun n => (zd n).symm)
  subst d
  have h := zd 0
  simp only [Int.cast_zero, zero_add] at h
  have hf : f=0 := by exact_mod_cast (mul_eq_zero.mp h).resolve_right (ug 0)
  exact ⟨rfl,rfl,rfl,rfl,hf⟩

/-- Coordinates of the integral binary norm form for x=u/v in Q(sqrt(2)).
They retain the exact given rational numerator and denominator. -/
theorem norm_form (a b c d p Q : ℤ) :
    (c*p-a*Q)^2 - 2*(d*p-b*Q)^2 =
      (c^2-2*d^2)*p^2 + (-2*a*c+4*b*d)*p*Q + (a^2-2*b^2)*Q^2 := by ring

theorem norm_form_discriminant (a b c d : ℤ) :
    (-2*a*c+4*b*d)^2-4*(c^2-2*d^2)*(a^2-2*b^2) = 8*(a*d-b*c)^2 := by ring

/-- The kernel of one form contains a copy of the whole quadratic ring;
the other form takes all determinant multiples on this copy. -/
theorem pattern_kernel {R : Type*} [CommRing R] (p Q p' Q' t : R) :
    p*(Q'*t)-Q*(p'*t)=(p*Q'-Q*p')*t ∧
    p'*(Q'*t)-Q'*(p'*t)=0 := by constructor <;> ring

end DecimalBlocks.PrivatePrimeDigits
