import DecimalBlocks.PrimeStrideNormOverlap

namespace DecimalBlocks.LocalNormDeterminants

/-- A unit square modulo a power of 5 has at most one small absolute
integer square root. The modulus may be even larger than just twice
either input: the assumption here is their actual sum of sizes. -/
theorem small_square_root {a b : ℤ} {n : ℕ}
    (unit : ¬ (5:ℤ) ∣ a) (size : |a|+|b| < (5:ℤ)^n)
    (same : (5:ℤ)^n ∣ a^2-b^2) : a=b ∨ a= -b := by
  have hp : Prime (5:ℤ) := by norm_num
  have fact : (5:ℤ)^n ∣ (a-b)*(a+b) := by
    convert same using 1
    ring
  have zero {v : ℤ} (dv : (5:ℤ)^n ∣ v) (hv : |v| < (5:ℤ)^n) : v=0 := by
    by_contra bad
    have le := Int.natAbs_le_of_dvd_ne_zero dv bad
    have hi : |(5:ℤ)^n| ≤ |v| := by
      simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr le)
    rw [abs_of_pos (by positivity : 0 < (5:ℤ)^n)] at hi
    omega
  by_cases h : (5:ℤ) ∣ a-b
  · have h' : ¬ (5:ℤ) ∣ a+b := by
      intro t
      obtain ⟨x,hx⟩ := h
      obtain ⟨y,hy⟩ := t
      omega
    have dv := hp.pow_dvd_of_dvd_mul_right n h' fact
    exact Or.inl (sub_eq_zero.mp (zero dv ((abs_sub a b).trans_lt size)))
  · have dv := hp.pow_dvd_of_dvd_mul_left n h fact
    exact Or.inr (by have := zero dv ((abs_add_le a b).trans_lt size); omega)

/-- The two small coordinates of a product of two Pell norms. -/
theorem composed_norm (p b u v : ℤ) :
    (p^2-2*b^2)*(u^2-2*v^2) =
      (p*u-2*b*v)^2 - 2*(p*v-u*b)^2 := by ring

/-- Two equal products of signed norms determine both absolute composed
coordinates, using the short representative of the 5-adic square root. -/
theorem recover_composition {c k c' k' : ℤ} {i : ℕ}
    (h : c^2-2*k^2=c'^2-2*k'^2)
    (div₁ : (5:ℤ)^i ∣ k) (div₂ : (5:ℤ)^i ∣ k')
    (unit : ¬ (5:ℤ) ∣ c) (small : |c|+|c'| < (5:ℤ)^(2*i)) :
    |c|=|c'| ∧ |k|=|k'| := by
  obtain ⟨d,hd⟩ := div₁
  obtain ⟨f,hf⟩ := div₂
  have hm : (5:ℤ)^(2*i) ∣ c^2-c'^2 := by
    refine ⟨2*(d^2-f^2),?_⟩
    rw [Nat.mul_comm 2 i, pow_mul]
    rw [hd,hf] at h
    linear_combination h
  have e := small_square_root unit small hm
  have ce : c^2=c'^2 := by
    rcases e with e|e
    · rw [e]
    · rw [e, neg_sq]
  have ke : k^2=k'^2 := by linarith
  exact ⟨(sq_eq_sq_iff_abs_eq_abs c c').mp ce, (sq_eq_sq_iff_abs_eq_abs k k').mp ke⟩

/-- The determinant of a pair with different starting times remembers
the earlier one through its exact 5-adic order. R and S represent the
terminal repunits, both units at 5. -/
theorem recover_earlier_layer {p p' R S A : ℤ} {i : ℕ}
    (u : ¬ (5:ℤ) ∣ p') (v : ¬ (5:ℤ) ∣ R) (gap : (5:ℤ) ∣ A) :
    (5:ℤ)^i ∣ 5^i*(A*S*p-R*p') ∧
    ¬ (5:ℤ)^(i+1) ∣ 5^i*(A*S*p-R*p') := by
  have hp : Prime (5:ℤ) := by norm_num
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [pow_succ, mul_dvd_mul_iff_left (by positivity : (5:ℤ)^i≠0)]
  intro bad
  have first : (5:ℤ) ∣ A*S*p := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left gap _) _
  have second : (5:ℤ) ∣ R*p' := by
    obtain ⟨x,hx⟩ := first
    obtain ⟨y,hy⟩ := bad
    exact ⟨x-y, by linear_combination hx-hy⟩
  exact (hp.dvd_or_dvd second).elim v u

/-- At a fixed endpoint the large conjugate is on a decimal scale.
Two equal real products with their other factor in the isolated error
annulus determine that endpoint to within one decimal position. -/
theorem adjacent_endpoint {n m : ℕ} {size : ℝ}
    (a : (10:ℝ)^n ≤ size) (b : size < 100*(10:ℝ)^n)
    (a' : (10:ℝ)^m ≤ size) (b' : size < 100*(10:ℝ)^m) :
    n ≤ m+1 ∧ m ≤ n+1 := by
  have dir {u v : ℕ} (lo : (10:ℝ)^u ≤ size) (up : size < 100*(10:ℝ)^v) : u ≤ v+1 := by
    by_contra! bad
    have grow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (show v+2≤u by omega)
    rw [pow_add] at grow
    norm_num at grow
    linarith
  exact ⟨dir a b',dir a' b⟩

/-- Equivalent norms at the same 5-adic precision single out the
numerator and denominator themselves, without a bound on the number
of prime factors of the norm. The formula is for signed norms. -/
theorem single_norm_recovery {p b p' b' : ℤ} {i : ℕ}
    (red : ¬ (5:ℤ) ∣ p) (h : p^2-2*b^2=p'^2-2*b'^2)
    (hp : 0<p) (hp' : 0<p') (hb : 0<b) (hb' : 0<b')
    (div₁ : (5:ℤ)^i ∣ b) (div₂ : (5:ℤ)^i ∣ b')
    (small : p+p' < (5:ℤ)^(2*i)) : p=p' ∧ b=b' := by
  have hs : |p|+|p'| < (5:ℤ)^(2*i) := by
    simpa [abs_of_pos hp, abs_of_pos hp'] using small
  obtain ⟨e,f⟩ := recover_composition h div₁ div₂ red hs
  simpa only [abs_of_pos hp,abs_of_pos hp',abs_of_pos hb,abs_of_pos hb'] using And.intro e f

/-- Equality of nonzero absolute determinants with exact 5-adic
layers implies that the two smaller time indices coincide. -/
theorem same_earlier_of_layer {z z' : ℤ} {u v : ℕ}
    (same : |z|=|z'|)
    (hu : (5:ℤ)^u ∣ z ∧ ¬(5:ℤ)^(u+1) ∣ z)
    (hv : (5:ℤ)^v ∣ z' ∧ ¬(5:ℤ)^(v+1) ∣ z') : u=v := by
  have eq : ∀ d : ℤ, (d ∣ z ↔ d ∣ z') := by
    intro d
    rcases abs_eq_abs.mp same with e|e
    · rw [e]
    · rw [e, dvd_neg]
  apply le_antisymm
  · by_contra! bad
    exact hv.2 ((eq _).mp ((pow_dvd_pow 5 (show v+1≤u by omega)).trans hu.1))
  · by_contra! bad
    exact hu.2 ((eq _).mpr ((pow_dvd_pow 5 (show u+1≤v by omega)).trans hv.1))

/-- Once the earlier endpoint has been paired to within one position,
its lag on a common stride of length at least three is unique. -/
theorem recover_stride_lag {q u v : ℤ} (hq : 3≤q) (adj : |q*u-q*v|≤1) : u=v := by
  have e : q*u-q*v=q*(u-v) := by ring
  rw [e,abs_mul,abs_of_pos (by omega : 0<q)] at adj
  by_contra ne
  have h : 1 ≤ |u-v| := by
    rcases lt_or_gt_of_ne ne with e|e
    · rw [abs_of_neg (by omega : u-v<0)]
      omega
    · rw [abs_of_pos (by omega : 0<u-v)]
      omega
  have mul := mul_le_mul_of_nonneg_left h (by omega : 0≤q)
  omega

/-- The two degree/codegree Cauchy bounds for a product table give
either the standard C4-free scale or a cubic bound depending on how
many partners an edge can have in a rectangle. -/
theorem rectangle_budget {m L V C J : ℝ} (hm : 0 ≤ m) (hL : 1 ≤ L)
    (hv : 0 ≤ V) (degree : m^2 ≤ L*(m+2*V))
    (codegree : 2*V^2 ≤ L^2*(V+2*C)) (rectangles : C ≤ m*J) :
    m^2 ≤ 4*L^3 ∨ m^3 ≤ 32*L^4*J := by
  have lp : 0 < L := by linarith
  by_cases small : m ≤ 2*L
  · left
    have e := mul_self_le_mul_self hm small
    have h := mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hL)
    nlinarith only [e,h]
  have half : m^2 ≤ 4*L*V := by
    have h := mul_nonneg (show 0≤m-2*L by linarith) hm
    nlinarith only [h,degree]
  by_cases few : V ≤ L^2
  · left
    have h := mul_nonneg lp.le (sub_nonneg.mpr few)
    nlinarith only [half,h]
  right
  have hbig := mul_nonneg (show 0≤V-L^2 by linarith) hv
  have vbound : V^2 ≤ 2*L^2*C := by nlinarith only [hbig,codegree]
  have vbound' := mul_le_mul_of_nonneg_left vbound (show 0 ≤ 16*L^2 by positivity)
  have sq := mul_self_le_mul_self (sq_nonneg m) half
  have c := mul_le_mul_of_nonneg_left rectangles (show 0≤32*L^4 by positivity)
  have mp : 0 < m := by linarith
  apply le_of_mul_le_mul_left _ mp
  nlinarith only [sq,vbound',c]

/-- For two denominators with exact and distinct decimal 5-adic layers,
the cross-determinant has the earlier layer. -/
theorem det_layer_of_den {p b u v : ℤ} {i j : ℕ} (early : i<j)
    (full : ¬(5:ℤ) ∣ u) (bLayer : (5:ℤ)^i ∣ b ∧ ¬(5:ℤ)^(i+1) ∣ b)
    (vLayer : (5:ℤ)^j ∣ v) :
    (5:ℤ)^i ∣ p*v-u*b ∧ ¬(5:ℤ)^(i+1) ∣ p*v-u*b := by
  have hp : Prime (5:ℤ) := by norm_num
  have high : (5:ℤ)^(i+1) ∣ p*v :=
    dvd_mul_of_dvd_right ((pow_dvd_pow 5 (show i+1≤j by omega)).trans vLayer) _
  refine ⟨dvd_sub ((pow_dvd_pow 5 (Nat.le_succ i)).trans high)
    (dvd_mul_of_dvd_right bLayer.1 _), ?_⟩
  intro bad
  have ub : (5:ℤ)^(i+1) ∣ u*b := by
    obtain ⟨x,hx⟩ := high
    obtain ⟨y,hy⟩ := bad
    exact ⟨x-y, by linear_combination hx-hy⟩
  exact bLayer.2 (hp.pow_dvd_of_dvd_mul_left _ full ub)

/-- On one lag the time index labels a unique row. Two increasing pairs
of rows with identical norm products have identical times. The hypotheses
are finite archimedean size bounds, exact five-adic denominator layers,
and injectivity of the single signed norm on the given time set. -/
theorem fixed_lag_sidon {T : Set ℕ} (p b : ℕ → ℤ) (I : ℕ) (posI : 1≤I)
    (late : ∀ n∈T, I≤n)
    (layer : ∀ n∈T, (5:ℤ)^n ∣ b n ∧ ¬(5:ℤ)^(n+1) ∣ b n)
    (unit : ∀ n∈T, ¬ (5:ℤ) ∣ p n)
    (small : ∀ n∈T, ∀ m∈T, 2*|p n*p m-2*b n*b m| < (5:ℤ)^(2*I))
    (normNe : ∀ n∈T, p n^2-2*b n^2 ≠ 0)
    (normInj : ∀ a∈T, ∀ z∈T, p a^2-2*b a^2=p z^2-2*b z^2 → a=z)
    {u v x y : ℕ} (hu : u∈T) (hv : v∈T) (hx : x∈T) (hy : y∈T)
    (huv : u<v) (hxy : x<y)
    (prod : (p u^2-2*b u^2)*(p v^2-2*b v^2) = (p x^2-2*b x^2)*(p y^2-2*b y^2)) :
    u=x ∧ v=y := by
  have ku := det_layer_of_den (p:=p u) huv (unit v hv) (layer u hu) (layer v hv).1
  have kx := det_layer_of_den (p:=p x) hxy (unit y hy) (layer x hx) (layer y hy).1
  have hp : Prime (5:ℤ) := by norm_num
  have bu : (5:ℤ) ∣ b u := by
    have one : 1≤u := (late u hu).trans' posI
    simpa using (pow_dvd_pow (5:ℤ) one).trans (layer u hu).1
  have uc : ¬ (5:ℤ) ∣ p u*p v-2*b u*b v := by
    intro bad
    have db : (5:ℤ) ∣ 2*b u*b v := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right bu _) _
    have both := dvd_add bad db
    rw [sub_add_cancel] at both
    exact (hp.dvd_or_dvd both).elim (unit u hu) (unit v hv)
  have size : |p u*p v-2*b u*b v| + |p x*p y-2*b x*b y| < (5:ℤ)^(2*I) := by
    linarith only [small u hu v hv,small x hx y hy]
  have hpairs := prod
  rw [composed_norm,composed_norm] at hpairs
  have eq := (recover_composition hpairs
    ((pow_dvd_pow 5 (late u hu)).trans ku.1) ((pow_dvd_pow 5 (late x hx)).trans kx.1)
    uc size).2
  have time := same_earlier_of_layer eq ku kx
  subst x
  exact ⟨rfl, normInj v hv y hy ((mul_right_inj' (normNe u hu)).mp prod)⟩

end DecimalBlocks.LocalNormDeterminants
