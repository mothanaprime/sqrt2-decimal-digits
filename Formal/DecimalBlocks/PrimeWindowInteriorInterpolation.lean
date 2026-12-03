import DecimalBlocks.PrimeWindowSourceInterpolation

namespace DecimalBlocks.PrimeWindowInteriorInterpolation

open Finset Polynomial DecimalBlocks.PrimeWindowPeeledInterpolation

/-- After the substitution X -> 10^a X, a normalized linear cardinal factor
takes value one at one. Clearing its constant term then clears both coefficients. -/
theorem rescaled_factor_integral {a b : ℕ} (hne : a ≠ b) :
    ∃ f : ℤ[X], f.map (Int.castRingHom ℝ) =
      C ((((10 : ℤ)^(gapSide a b).2-1 : ℤ) : ℝ)) *
       (Lagrange.basisDivisor ((10 : ℝ)^a) (10^b)).comp (C (10^a) * X) := by
  obtain ⟨z,hz⟩ := single_factor_integral hne
  let d : ℤ := 10^(gapSide a b).2-1
  let x : ℝ := 10^a
  let y : ℝ := 10^b
  have hxy : x-y ≠ 0 := sub_ne_zero.mpr (fun eq => hne
    ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 10)).injective eq))
  have hz' : (d : ℝ)*((x-y)⁻¹*(0-y))=z := by simpa [d,x,y,Lagrange.basisDivisor] using hz
  field_simp [hxy] at hz'
  refine ⟨C z + C (d-z)*X, ?_⟩
  apply Polynomial.funext
  intro v
  change _ = (C (d : ℝ) * (Lagrange.basisDivisor x y).comp (C x * X)).eval v
  simp [Lagrange.basisDivisor, eval_comp, Polynomial.eval₂_eq_eval_map]
  field_simp [hxy]
  linear_combination (v-1) * hz'

/-- A polynomial equality clears every interior coefficient simultaneously. -/
theorem rescaled_basis_integral (s : Finset ℕ) {a D : ℕ} (ha : a ∈ s)
    (hs : ∀ v ∈ s, v ≤ D) : ∃ f : ℤ[X], f.map (Int.castRingHom ℝ) =
      C (clearingProduct D : ℝ) *
        (Lagrange.basis s (fun v => (10 : ℝ)^v) a).comp (C (10^a) * X) := by
  classical
  let d (b : ℕ) : ℤ := 10^(gapSide a b).2-1
  let g (b : ℕ) := (Lagrange.basisDivisor ((10 : ℝ)^a) (10^b)).comp (C (10^a) * X)
  let f (b : ℕ) : ℤ[X] := if h : a ≠ b then (rescaled_factor_integral h).choose else 0
  obtain ⟨c,hc⟩ := gap_denominator_dvd s (hs a ha) hs
  refine ⟨C c * ∏ b ∈ s.erase a, f b, ?_⟩
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_prod,Lagrange.basis,Polynomial.prod_comp]
  have factors : ∀ b ∈ s.erase a, (f b).map (Int.castRingHom ℝ) = C (d b : ℝ) * g b := by
    intro b hb
    have h := (mem_erase.mp hb).1.symm
    simp only [f,dif_pos h]
    exact (rescaled_factor_integral h).choose_spec
  rw [Finset.prod_congr rfl factors, Finset.prod_mul_distrib, ← map_prod]
  rw [← mul_assoc, ← map_mul]
  congr 2
  change (c : ℝ)*(∏ b ∈ s.erase a, (d b : ℝ)) = clearingProduct D
  have hc' : c*(∏ b ∈ s.erase a, d b) = clearingProduct D := (mul_comm _ _).trans hc.symm
  exact_mod_cast hc'

/-- The same product that clears the constant weights clears the coefficient
weights for any intermediate physical grid point. -/
theorem interior_weight_integral (s : Finset ℕ) {a D : ℕ} (ha : a ∈ s)
    (hs : ∀ v ∈ s, v ≤ D) (m : ℕ) : ∃ z : ℤ,
    (clearingProduct D : ℝ) * (((10 : ℝ)^a)^m *
      (Lagrange.basis s (fun v => (10 : ℝ)^v) a).coeff m) = z := by
  obtain ⟨f,hf⟩ := rescaled_basis_integral s ha hs
  refine ⟨f.coeff m, ?_⟩
  have he := congrArg (fun p : ℝ[X] => p.coeff m) hf.symm
  simp only [coeff_C_mul, comp_C_mul_X_coeff, coeff_map, Int.coe_castRingHom] at he
  convert he using 1
  ring

theorem geometric_coefficient_interpolate (s : Finset ℕ) (p : ℝ[X])
    (hp : p.degree < s.card) (m : ℕ) :
    p.coeff m = ∑ a ∈ s, p.eval ((10 : ℝ)^a) *
      (Lagrange.basis s (fun b => (10 : ℝ)^b) a).coeff m := by
  have hinj : Set.InjOn (fun b : ℕ => (10 : ℝ)^b) (↑s : Set ℕ) :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 10)).injective.injOn
  have he := congrArg (fun p : ℝ[X] => p.coeff m) (Lagrange.eq_interpolate hinj hp)
  simpa [Lagrange.interpolate_apply, Polynomial.finset_sum_coeff, coeff_C_mul] using he

/-- Choose the actual intermediate physical node j=i+mq in one interpolant. -/
theorem intermediate_nodal_identity (s : Finset ℕ) (p : ℝ[X])
    (hp : p.degree < s.card) (m : ℕ) {T : ℝ} (hT : T ≠ 0)
    (coef : p.coeff m=T^m) :
    (∑ a ∈ s, (((10 : ℝ)^a)^m * (Lagrange.basis s (fun v => (10 : ℝ)^v) a).coeff m) *
        (p.eval ((10 : ℝ)^a)/(T*10^a)^m)) = 1 := by
  have he := geometric_coefficient_interpolate s p hp m
  calc
    _ = (∑ a ∈ s, p.eval ((10 : ℝ)^a) * (Lagrange.basis s (fun v => (10 : ℝ)^v) a).coeff m) / T^m := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_pow]
      field_simp
      ring
    _ = 1 := by rw [← he,coef,div_self (pow_ne_zero m hT)]

/-- Integral marked interpolation, including the complete error in terms of
the coefficient weights. -/
theorem intermediate_integer_return (s : Finset ℕ) {aD : ℕ} (hs : ∀ a ∈ s, a ≤ aD)
    (p : ℝ[X]) (hp : p.degree < s.card) (m : ℕ) {T : ℝ} (hT : T ≠ 0)
    (coef : p.coeff m=T^m) (A M : ℤ) (fit : A*clearingProduct aD ∣ M)
    (n : ℕ → ℤ) (x ε : ℝ)
    (near : ∀ a ∈ s, |((A : ℝ)*x)*(p.eval ((10 : ℝ)^a)/(T*10^a)^m)-n a| ≤ |(A : ℝ)| * ε) :
    ∃ z : ℤ, |(M : ℝ)*x-z| ≤ |(M : ℝ)| *
      (∑ a ∈ s, |((10 : ℝ)^a)^m * (Lagrange.basis s (fun v => (10 : ℝ)^v) a).coeff m|) * ε := by
  classical
  let w (a : ℕ) := ((10 : ℝ)^a)^m * (Lagrange.basis s (fun v => (10 : ℝ)^v) a).coeff m
  let v (a : ℕ) := p.eval ((10 : ℝ)^a)/(T*10^a)^m
  let d : ℤ := clearingProduct aD
  let w' (a : ℕ) : ℤ := if ha : a ∈ s then (interior_weight_integral s ha hs m).choose else 0
  have weights (a : ℕ) (ha : a ∈ s) : (w' a : ℝ) = d*w a := by
    simp only [w',dif_pos ha]
    exact (interior_weight_integral s ha hs m).choose_spec.symm
  have hsum : (d : ℝ) = ∑ a ∈ s, (w' a : ℝ)*v a := by
    have h1 : (∑ a ∈ s, w a*v a) = 1 := intermediate_nodal_identity s p hp m hT coef
    calc
      _ = (d : ℝ)*(∑ a ∈ s, w a*v a) := by rw [h1,mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro a ha
        rw [weights a ha]
        exact (mul_assoc _ _ _).symm
  obtain ⟨z,hz⟩ := weighted_integer_return s w' n v ((A : ℝ)*x) d (|(A : ℝ)| * ε) hsum near
  obtain ⟨c,hc⟩ := fit
  have hr : (M : ℝ) = (A : ℝ)*d*c := by exact_mod_cast hc
  refine ⟨c*z, ?_⟩
  have ident : (M : ℝ)*x-((c*z : ℤ) : ℝ) = (c : ℝ)*(((A : ℝ)*x)*d-z) := by
    rw [hr]; push_cast; ring
  rw [ident,abs_mul,hr,abs_mul,abs_mul]
  convert mul_le_mul_of_nonneg_left hz (abs_nonneg (c : ℝ)) using 1
  have absSum : (∑ a ∈ s, |(w' a : ℝ)|) = |(d : ℝ)| * ∑ a ∈ s, |w a| := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [weights a ha,abs_mul]
  rw [absSum]
  dsimp [w]
  ring

/-- Counting every mark m<t with weight 1/t costs the same as counting a
single chosen label at each t. -/
theorem sparse_marks_at_label (t : ℕ) (pos : 0 < t) (rows : ℕ → ℕ) :
    (∑ m ∈ range t, ((if rows m < t then rows m else 0 : ℕ) : ℝ)/t) ≤ t-1 := by
  have ht : (0 : ℝ) < t := by exact_mod_cast pos
  calc
    _ ≤ ∑ _m ∈ range t, ((t : ℝ)-1)/t := by
      apply sum_le_sum
      intro m _
      apply div_le_div_of_nonneg_right _ ht.le
      split_ifs with h
      · exact_mod_cast (show (rows m : ℤ) ≤ (t : ℤ)-1 by omega)
      · have : (1 : ℝ) ≤ t := by exact_mod_cast pos
        simp; linarith
    _ = _ := by simp; field_simp

noncomputable def geometricKernel (t : ℕ) (T : ℝ) : ℝ[X] :=
  ∑ a ∈ range t, monomial a (T^a)

theorem geometric_kernel_coeff (t m : ℕ) (T : ℝ) :
    (geometricKernel t T).coeff m = if m < t then T^m else 0 := by
  classical
  simp [geometricKernel, Polynomial.finset_sum_coeff, coeff_monomial, eq_comm]

theorem geometric_kernel_eval (t : ℕ) (T x : ℝ) :
    (geometricKernel t T).eval x = ∑ a ∈ range t, (T*x)^a := by
  simp [geometricKernel,eval_finset_sum,eval_monomial,mul_pow]

theorem geometric_kernel_degree (t : ℕ) (T : ℝ) :
    (geometricKernel t T).degree < t := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  rw [geometric_kernel_coeff,if_neg (by omega)]

/-- A row with K+1 accurate grid nodes yields one deeper return at the
original start. The nearest integer at every later node is exactly forced. -/
theorem consecutive_mark_return (q K : ℕ) (x ε : ℝ) (n : ℕ → ℤ)
    (overlap : ε+(10 : ℝ)^q*ε<1)
    (near : ∀ m ≤ K, |(10 : ℝ)^(m*q)*x-n m| ≤ ε) :
    |x-n 0| ≤ ε / (10 : ℝ)^(K*q) := by
  have step (m : ℕ) (hm : m < K) : n (m+1)=(10 : ℤ)^q*n m := by
    apply overlapping_return_integers q _ (near m hm.le) overlap
    have h := near (m+1) hm
    rw [Nat.add_mul,one_mul,pow_add] at h
    convert h using 2
    ring
  have all (m : ℕ) (hm : m ≤ K) : n m=(10 : ℤ)^(m*q)*n 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [step m (by omega),ih (by omega),Nat.succ_mul,pow_add]
      ring
  have last := near K le_rfl
  rw [all K le_rfl] at last
  push_cast at last
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0 : ℝ) ≤ 10^(K*q))] at last
  exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using last)

end DecimalBlocks.PrimeWindowInteriorInterpolation
