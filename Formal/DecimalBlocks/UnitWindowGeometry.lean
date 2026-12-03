import DecimalBlocks.PrivatePrimeQuadratic

namespace DecimalBlocks.UnitWindowGeometry

open scoped BigOperators

/-- Slopes in a fixed block move the same normalized error by a rational
translate. Equality of the translates is precisely equality of the slopes. -/
theorem translate_error {B u v p r a : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (r-a*B*v)/v = (p-a*B*u)/u + (u*r-v*p)/(u*v) := by
  field_simp
  ring

/-- Exact common fractional-linear chart after stripping the unit difference. -/
theorem angular_chart {B T z u e l : ℝ} (hB : B ≠ 0) (hu : u ≠ 0)
    (hd : 2*l*B*u+e ≠ 0) :
    (T*z)*e/(2*l*B*u+e) =
    (T/B)*z*(e/u)/(2*l+(1/B)*(e/u)) := by
  have hden : 2*l+(1/B)*(e/u) ≠ 0 := by
    intro h
    apply hd
    field_simp [hB,hu] at h
    linear_combination h
  apply (div_eq_div_iff hd hden).2
  field_simp [hB,hu]
  ring_nf
  exact Or.inl True.intro

/-- First divided difference, in a form retaining the full denominators. -/
theorem mobius_difference {A B C x y : ℝ}
    (hx : A+B*x ≠ 0) (hy : A+B*y ≠ 0) :
    C*y/(A+B*y)-C*x/(A+B*x) = C*A*(y-x)/((A+B*x)*(A+B*y)) := by
  field_simp
  ring

/-- The recursive divided difference adds one reciprocal denominator and one
factor of the small block parameter. D is the product of shared denominators. -/
theorem divided_difference_step {A B D u v W : ℝ} (hD : D ≠ 0)
    (hu : A+B*u ≠ 0) (hv : A+B*v ≠ 0) (huv : v-u ≠ 0) :
    (W/(D*(A+B*v))-W/(D*(A+B*u)))/(v-u) =
    -B*W/(D*(A+B*u)*(A+B*v)) := by
  field_simp
  ring

/-- A diagonal in the reflected expansion contains at most one term for
each power of the unit parameter. -/
theorem weight_unique {b b' s t : ℤ} (w : b-2*s=t) (w' : b'-2*s=t) : b=b' := by omega

/-- Coefficient extraction in the reflected leading polynomial. After
replacing C⁻¹ by a formal variable, different terms on b-2s=t cannot
cancel, including for coefficients that depend on the observation. -/
theorem reflected_diagonal_nonzero {s : Finset (ℕ × ℕ)} (t : ℤ)
    (g : ℕ × ℕ → ℝ) (u : ℝ) (hu : u ≠ 0)
    (weight : ∀ j ∈ s, (j.2:ℤ)-2*j.1=t)
    {k : ℕ × ℕ} (hk : k ∈ s) (hg : g k ≠ 0) :
    (∑ j ∈ s, Polynomial.monomial j.1 (g j*u^j.2)) ≠ 0 := by
  intro eq
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff k.1) eq
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single_of_mem k hk] at hc
  · simp only [if_true] at hc
    exact (mul_ne_zero hg (pow_ne_zero _ hu)) hc
  · intro j hj hjk
    apply if_neg
    intro same
    apply hjk
    apply Prod.ext same
    have wj := weight j hj
    have wk := weight k hk
    rw [same] at wj
    omega

/-- Powers of the norm-one unit transform according to its inverse at the
second real place. This gives the reflected leading weight b-2s. -/
theorem reflected_monomial {B C e u a : ℝ} (hB : B ≠ 0) (hC : C ≠ 0)
    (b s : ℕ) :
    B^(2*s) * ((1/(B^2*C))^s * (a*B*u+e)^b) =
      B^b * (1/C)^s * (a*u+e/B)^b := by
  have cancel : B^(2*s) * (1/(B^2*C))^s = (1/C)^s := by
    rw [pow_mul, ← mul_pow]
    congr 1
    field_simp
  rw [show a*B*u+e = B*(a*u+e/B) by field_simp; ring, mul_pow]
  linear_combination B^b*(a*u+e/B)^b*cancel

/-- Distinct translates of a linear factor prevent a nontrivial
multiplicative relation: evaluation at a root annihilates exactly one
side of a disjoint positive/negative product. -/
theorem no_product_identity {ι : Type*} [DecidableEq ι] (left right : Finset ι)
    (c : ι → ℝ) (h : ι → ℕ) {j : ι} (hj : j ∈ left)
    (he : 0 < h j) (sep : ∀ t ∈ right, c t ≠ c j) {K : ℝ} (hK : K ≠ 0) :
    ¬(∀ x : ℝ, (∏ t ∈ left, (x+c t)^h t) = K*(∏ t ∈ right, (x+c t)^h t)) := by
  intro claim
  have hzero : ∏ t ∈ left, (-c j+c t)^h t = 0 :=
    Finset.prod_eq_zero hj (by simp [Nat.ne_of_gt he])
  have hn : ∏ t ∈ right, (-c j+c t)^h t ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t ht => pow_ne_zero _ (by
      intro eq
      exact sep t ht (by linarith))
  exact (mul_ne_zero hK hn) ((claim (-c j)).symm.trans hzero)

/-- At a zero of the numerator with nonzero denominator, a cleared
minimal polynomial with nonzero constant term cannot vanish. -/
theorem cleared_target_at_zero (d : ℕ) (coeff : ℕ → ℝ) {y : ℝ}
    (hc : coeff 0 ≠ 0) (hy : y ≠ 0) :
    (∑ j ∈ Finset.range (d+1), coeff j * (0:ℝ)^j * y^(d-j)) ≠ 0 := by
  rw [Finset.sum_range_succ']
  simpa using mul_ne_zero hc (pow_ne_zero d hy)

/-- Extraction of the first nonzero coefficient in the block parameter.
Each later coefficient is multiplied by at least one extra small factor. -/
theorem first_order_bounds {ι : Type*} (tail : Finset ι) (a : ι → ℝ)
    (n : ι → ℕ) {t L M : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hpos : ∀ j ∈ tail, 0 < n j) (hmag : ∀ j ∈ tail, |a j| ≤ M)
    (hsmall : tail.card*M*t ≤ |L|/2) :
    |L|/2 ≤ |L+∑ j ∈ tail, a j*t^(n j)| ∧
    |L+∑ j ∈ tail, a j*t^(n j)| ≤ 3*|L|/2 := by
  have each (j) (hj : j ∈ tail) : |a j*t^(n j)| ≤ M*t := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht _)]
    exact mul_le_mul (hmag j hj)
      (by simpa using pow_le_pow_of_le_one ht ht' (hpos j hj)) (pow_nonneg ht _) ((abs_nonneg _).trans (hmag j hj))
  have est := (Finset.abs_sum_le_sum_abs (fun j => a j*t^(n j)) tail).trans (Finset.sum_le_sum each)
  simp only [Finset.sum_const, nsmul_eq_mul] at est
  have est' : |∑ j ∈ tail, a j*t^(n j)| ≤ |L|/2 := by
    rw [mul_assoc] at hsmall
    exact est.trans hsmall
  constructor
  · have tt := abs_add_le (L+∑ j ∈ tail, a j*t^(n j)) (-(∑ j ∈ tail, a j*t^(n j)))
    simp only [add_neg_cancel_right, abs_neg] at tt
    linarith
  · have temp := abs_add_le L (∑ j ∈ tail, a j*t^(n j))
    linarith

/-- In an even cycle the matched templates, including arbitrary signed
real template factors, have identical products on the two sides. -/
theorem cycle_template {ι : Type*} [Fintype ι] (σ : ι ≃ ι) (a b : ι → ℝ) :
    (∏ i, a i*b i) = ∏ i, a i*b (σ i) := by
  simp only [Finset.prod_mul_distrib, Equiv.prod_comp]

/-- A uniform error estimate for a finite product of bounded signed entries. -/
theorem product_perturb {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x y : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i ∈ s, |x i| ≤ 2) (hy : ∀ i ∈ s, |y i| ≤ 2)
    (he : ∀ i ∈ s, |x i-y i| ≤ δ) :
    |(∏ i ∈ s, x i) - ∏ i ∈ s, y i| ≤ s.card * (2:ℝ)^s.card * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have mem (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hxs := ih (fun j hj => hx j (mem j hj))
      (fun j hj => hy j (mem j hj)) (fun j hj => he j (mem j hj))
    have bound : |∏ j ∈ s, y j| ≤ (2:ℝ)^s.card := by
      rw [Finset.abs_prod]
      calc _ ≤ ∏ j ∈ s, (2:ℝ) := Finset.prod_le_prod
             (fun _ _ => abs_nonneg _) (fun j hj => hy j (mem j hj))
           _ = _ := by simp
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_not_mem hi]
    let X := ∏ j ∈ s, x j
    let Y := ∏ j ∈ s, y j
    change |x i*X-y i*Y| ≤ ((_ + 1 : ℕ) : ℝ)*2^(s.card+1)*δ
    rw [show x i*X-y i*Y = x i*(X-Y)+(x i-y i)*Y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have h₁ := mul_le_mul (hx i (Finset.mem_insert_self ..)) hxs
      (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    have h₂ := mul_le_mul (he i (Finset.mem_insert_self ..)) bound
      (abs_nonneg _) hδ
    change |x i| * |X-Y| ≤ _ at h₁
    change |x i-y i| * |Y| ≤ _ at h₂
    nlinarith only [h₁,h₂,mul_nonneg (show 0 ≤ (2:ℝ)^s.card by positivity) hδ]

end DecimalBlocks.UnitWindowGeometry
