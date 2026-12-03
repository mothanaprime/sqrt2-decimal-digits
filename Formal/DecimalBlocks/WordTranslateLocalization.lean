import DecimalBlocks.WordTripleOrbit

namespace DecimalBlocks.WordTranslateLocalization

open WordTripleSharedNorm WordSumTriples WordLibrarySums

/-- Three occurrences of one actual difference translate eliminate the
arbitrarily large common starting time. The separation assumption concerns
only six short signed powers. -/
theorem translated_triple {x : ℝ} {n I a b i j k : ℕ}
    (ha : 0 < a) (hab : a < b) (hij : i ≠ j)
    (one : cell x n (I+a) + cell x n i ≡ cell x n I + cell x n j [ZMOD (10:ℤ)^n])
    (two : cell x n (I+b) + cell x n i ≡ cell x n I + cell x n k [ZMOD (10:ℤ)^n])
    (sep : shortFreq a b i j k ≠ 0 → ∀ z : ℤ,
      2*((((10:ℤ)^a-1:ℤ):ℝ)+(((10:ℤ)^b-1:ℤ):ℝ)) ≤
        |(10:ℝ)^n*((-(shortFreq a b i j k):ℝ)*x-z)|) :
    a+i=j ∧ b+i=k := by
  apply zero_shortFreq ha hab hij
  by_contra hn
  obtain ⟨u,hu⟩ := pair_return one
  obtain ⟨v,hv⟩ := pair_return two
  have hA : 0 ≤ (10:ℤ)^a-1 := by
    have := one_le_pow₀ (show (1:ℤ) ≤ 10 by norm_num) (n:=a)
    omega
  have hB : 0 < (10:ℤ)^b-1 := by
    have := one_lt_pow₀ (show (1:ℤ) < 10 by norm_num) (Nat.ne_of_gt (ha.trans hab))
    omega
  have h := combine_errors hA hB hu hv
  have cancel :
      ((10:ℤ)^b-1)*frequency (I+a) i I j -
      ((10:ℤ)^a-1)*frequency (I+b) i I k = -shortFreq a b i j k := by
    simp only [frequency,shortFreq,pow_add]
    ring
  rw [cancel, Int.cast_neg] at h
  exact (not_lt_of_ge (sep hn _)) h

/-- The quadratic norm of sqrt(2) supplies the separation outright at
the explicit threshold involving only the short indices. -/
theorem translated_triple_sqrt_two {n I a b i j k : ℕ}
    (ha : 0 < a) (hab : a < b) (hij : i ≠ j)
    (one : cell (Real.sqrt 2) n (I+a) + cell (Real.sqrt 2) n i ≡
      cell (Real.sqrt 2) n I + cell (Real.sqrt 2) n j [ZMOD (10:ℤ)^n])
    (two : cell (Real.sqrt 2) n (I+b) + cell (Real.sqrt 2) n i ≡
      cell (Real.sqrt 2) n I + cell (Real.sqrt 2) n k [ZMOD (10:ℤ)^n])
    (small : 8*|(shortFreq a b i j k:ℝ)| *
      ((((10:ℤ)^a-1:ℤ):ℝ)+(((10:ℤ)^b-1:ℤ):ℝ)) ≤ (10:ℝ)^n) :
    a+i=j ∧ b+i=k := by
  apply translated_triple ha hab hij one two
  intro hn z
  let t := shortFreq a b i j k
  let D := (10:ℝ)^n
  let B := ((((10:ℤ)^a-1:ℤ):ℝ)+(((10:ℤ)^b-1:ℤ):ℝ))
  have gap := PrimeStrideMoments.sqrt_two_gap z t hn
  have tp : 0 < |(t:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have dp : 0 < D := by dsimp [D]; positivity
  have eq : -(t:ℝ)*Real.sqrt 2-z = -((z:ℝ)+Real.sqrt 2*t) := by ring
  change 2*B ≤ |D*(-(t:ℝ)*Real.sqrt 2-z)|
  rw [eq,abs_mul,abs_neg,abs_of_pos dp]
  change 8*|(t:ℝ)| * B ≤ D at small
  by_contra! bad
  have strict := mul_lt_mul_of_pos_left bad (show 0 < 4*|(t:ℝ)| by positivity)
  have dg := mul_le_mul_of_nonneg_left gap dp.le
  nlinarith only [strict, dg, small]

/-- Exact normalization for one difference of decimal cells. -/
theorem shift_error {x : ℝ} {n I i : ℕ} {c : ℤ}
    (hit : cell x n I - cell x n i ≡ c [ZMOD (10:ℤ)^n]) :
    ∃ z : ℤ, |(10:ℝ)^n*((10^I-10^i)*x-z)-c| < 1 := by
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp hit.symm
  have norm (v : ℕ) : (cell x n v : ℝ) + tail x n v =
      (10:ℝ)^n*((10:ℝ)^v*x-⌊(10:ℝ)^v*x⌋) := by
    rw [cell_eq_block]
    simp only [radixBlock, tail, Int.fract, Int.cast_sub, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Nat.cast_ofNat, pow_add]
    ring
  have cells : (cell x n I:ℝ)-cell x n i-c=(10:ℝ)^n*q := by exact_mod_cast hq
  refine ⟨⌊(10:ℝ)^I*x⌋-⌊(10:ℝ)^i*x⌋+q,?_⟩
  have e : (10:ℝ)^n*((10^I-10^i)*x-
      ((⌊(10:ℝ)^I*x⌋-⌊(10:ℝ)^i*x⌋+q : ℤ):ℝ))-c = tail x n I-tail x n i := by
    push_cast
    linear_combination -norm I + norm i + cells
  rw [e, abs_lt]
  have lo (v : ℕ) : 0 ≤ tail x n v := Int.fract_nonneg _
  have hi (v : ℕ) : tail x n v < 1 := Int.fract_lt_one _
  constructor <;> linarith [lo i,lo I,hi i,hi I]

/-- A synchronous pair puts the same integer translate within 11/9 cells
of a point on the rational grid with denominator 10^d-1. -/
theorem synchronous_grid {x : ℝ} {n I i d : ℕ} {c : ℤ} (hd : 0 < d)
    (one : cell x n I-cell x n i ≡ c [ZMOD (10:ℤ)^n])
    (two : cell x n (I+d)-cell x n (i+d) ≡ c [ZMOD (10:ℤ)^n]) :
    ∃ z : ℤ, 9*|((10:ℝ)^d-1)*c-(10:ℝ)^n*z| < 11*((10:ℝ)^d-1) := by
  obtain ⟨u,hu⟩ := shift_error one
  obtain ⟨v,hv⟩ := shift_error two
  let X : ℝ := 10^d
  let D : ℝ := 10^n
  let e := D*((10^I-10^i)*x-u)-c
  let f := D*((10^(I+d)-10^(i+d))*x-v)-c
  change |e| < 1 at hu
  change |f| < 1 at hv
  have hX : 10 ≤ X := by
    simpa [X] using pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) hd
  refine ⟨v-(10:ℤ)^d*u,?_⟩
  have eq : (X-1)*c-D*((v-(10:ℤ)^d*u:ℤ):ℝ) = f-X*e := by
    dsimp [e,f,D,X]
    push_cast
    simp only [pow_add]
    ring
  change 9*|(X-1)*c-D*((v-(10:ℤ)^d*u:ℤ):ℝ)| < 11*(X-1)
  rw [eq]
  have bound := abs_sub f (X*e)
  rw [abs_mul,abs_of_pos (show 0<X by linarith)] at bound
  nlinarith [mul_lt_mul_of_pos_left hu (show 0<X by linarith)]

/-- Two rational centres that are closer than inverse denominator product
agree exactly, so every short rich window yields the same reduced fraction. -/
theorem one_centre {a b q r : ℤ} {γ E : ℝ}
    (hq : 0 < q) (hr : 0 < r)
    (one : |(a:ℝ)/q-γ| ≤ E) (two : |(b:ℝ)/r-γ| ≤ E)
    (small : 2*E*((q:ℝ)*r) < 1) : a*r=b*q := by
  by_contra hn
  have d : (1:ℝ) ≤ |((a*r-b*q:ℤ):ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
  have Q : 0 < (q:ℝ) := by exact_mod_cast hq
  have R : 0 < (r:ℝ) := by exact_mod_cast hr
  have det : ((a*r-b*q:ℤ):ℝ) = ((a:ℝ)/q-(b:ℝ)/r)*((q:ℝ)*r) := by
    push_cast
    field_simp
    ring
  have triangle := abs_sub ((a:ℝ)/q-γ) ((b:ℝ)/r-γ)
  rw [sub_sub_sub_cancel_right] at triangle
  rw [det,abs_mul,abs_of_pos (mul_pos Q R)] at d
  have diff : |(a:ℝ)/q-(b:ℝ)/r| ≤ 2*E := by linarith
  linarith [mul_le_mul_of_nonneg_right diff (mul_pos Q R).le]

end DecimalBlocks.WordTranslateLocalization
