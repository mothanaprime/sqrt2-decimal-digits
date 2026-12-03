import DecimalBlocks.PrimeWindowShortMantissas
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

namespace DecimalBlocks.PrimeWindowTwoPackets

/-- Lift the unsigned quartic to actual roots in the field of a common phase. -/
theorem roots_in_field {F : Type*} [Field F] [CharZero F] (T h A B : F)
    (ht : T ≠ 0) (hh : h ≠ 0)
    (quartic : (h^2-(T^2*A+B))^2 = 4*T^2*A*B) :
    ∃ x y : F, x^2=A ∧ y^2=B ∧ y-T*x=h := by
  let x := (B-T^2*A-h^2)/(2*T*h)
  have xsq : x^2 = A := by
    dsimp [x]; field_simp; linear_combination quartic
  have slope : 2*T*h*x = B-T^2*A-h^2 := by dsimp [x]; field_simp
  exact ⟨x,h+T*x,xsq,by linear_combination T^2*xsq+slope,by ring⟩

/-- Two independent lifts at a common time give a signed linear relation on
three lifted targets in the same number field. -/
theorem three_lifts {F : Type*} [Field F] [CharZero F] (T U h k A B C : F)
    (ht : T ≠ 0) (hu : U ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0)
    (first : (h^2-(T^2*A+B))^2 = 4*T^2*A*B)
    (second : (k^2-(U^2*B+C))^2 = 4*U^2*B*C) :
    ∃ s : F, (s=1 ∨ s= -1) ∧
      U*k*(B-T^2*A+h^2) = s*h*(C-U^2*B-k^2) := by
  obtain ⟨x,y,hx,hy,dh⟩ := roots_in_field T h A B ht hh first
  obtain ⟨z,w,hz,hw,dk⟩ := roots_in_field U k B C hu hk second
  have left : B-T^2*A+h^2 = 2*h*y := by rw [← hx,← hy,← dh]; ring
  have right : C-U^2*B-k^2 = 2*U*k*z := by rw [← hw,← hz,← dk]; ring
  have split : (y-z)*(y+z)=0 := by linear_combination hy-hz
  rcases mul_eq_zero.mp split with eq | eq
  · refine ⟨1,Or.inl rfl,?_⟩
    rw [left,right,sub_eq_zero.mp eq]; ring
  · refine ⟨-1,Or.inr rfl,?_⟩
    rw [left,right,eq_neg_of_add_eq_zero_left eq]; ring

/-- A nonconstant root in the span of 1 and z whose square is also in that
span forces a quadratic relation on z. -/
theorem two_term_square {K : Type*} [Field K] [Algebra ℚ K]
    (u v a b : ℚ) (z : K) (hv : v ≠ 0)
    (sq : (algebraMap ℚ K u+algebraMap ℚ K v*z)^2 = algebraMap ℚ K a+algebraMap ℚ K b*z) :
    ∃ c d : ℚ, z^2 = algebraMap ℚ K c + algebraMap ℚ K d * z := by
  let c := (a-u^2)/v^2
  let d := (b-2*u*v)/v^2
  have hc : v^2*c = a-u^2 := by dsimp [c]; field_simp
  have hd : v^2*d = b-2*u*v := by dsimp [d]; field_simp
  have hC := congrArg (algebraMap ℚ K) hc
  have hD := congrArg (algebraMap ℚ K) hd
  simp only [map_mul,map_sub,map_pow,map_ofNat] at hC hD
  have vn : algebraMap ℚ K v ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hv
  refine ⟨c,d,mul_left_cancel₀ (pow_ne_zero 2 vn) ?_⟩
  linear_combination sq - hC - z*hD

/-- Nonconstant basis coefficients in a three-term linear relation cannot
have an index which occurs in just one of the three targets. -/
theorem same_basis_index {ι : Type*} [DecidableEq ι] (i j k : ι) (a b c : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (relation : ∀ v, (if i=v then a else 0)+(if j=v then b else 0)+
      (if k=v then c else 0)=0) : i=j ∧ j=k := by
  by_cases ij : i=j
  · subst j
    refine ⟨rfl, ?_⟩
    by_contra ik
    simpa [ik, hc] using relation k
  · by_cases ik : i=k
    · subst k
      simpa [ij, hb] using relation j
    · simpa [Ne.symm ij, Ne.symm ik, ha] using relation i

/-- The earlier neighbour clears the denominator of the middle square root. -/
theorem integral_middle {K : Type*} [Field K] (x y : K) (A B h : ℤ)
    (square : IsIntegral ℤ (((A:K)*x)^2))
    (step : y = (h:K)+(B:K)*((A:K)*x)) : IsIntegral ℤ y := by
  have ha : IsIntegral ℤ ((A:K)*x) := IsIntegral.of_pow (by decide : 0<2) square
  rw [step]
  exact (isIntegral_algebraMap (R:=ℤ) (A:=K) (x:=h)).add
    ((isIntegral_algebraMap (R:=ℤ) (A:=K) (x:=B)).mul ha)

/-- Away from 2 and 5 a primitive pair of coordinates cannot have both
coordinates of its square divisible by the residue characteristic. -/
theorem primitive_square_coords {F : Type*} [Field F] (a b : F)
    (two : (2:F) ≠ 0) (ten : (10:F) ≠ 0)
    (constant : a^2+10*b^2=0) (linear : 2*a*b=0) : a=0 ∧ b=0 := by
  rcases mul_eq_zero.mp linear with h | h
  · have z := (mul_eq_zero.mp h).resolve_left two
    rw [z] at constant
    have bz : b^2 = 0 := (mul_eq_zero.mp (by simpa using constant : (10:F)*b^2=0)).resolve_left ten
    exact ⟨z,by simpa using bz⟩
  · rw [h] at constant
    exact ⟨by simpa using constant,h⟩

/-- A nonzero integral quadratic norm rules out a small middle point in both embeddings. -/
theorem middle_norm (a b : ℝ) (n : ℤ) (hn : n ≠ 0) (eq : (n:ℝ)=a*b)
    (ha : |a| < 1) (hb : |b| < 1) : False := by
  have nz : 1 ≤ |(n:ℝ)| := by
    have hi : (1:ℤ) ≤ |n| := by
      rcases lt_or_gt_of_ne hn with neg | pos
      · rw [abs_of_neg neg]; omega
      · rw [abs_of_pos pos]; omega
    exact_mod_cast hi
  rw [eq,abs_mul] at nz
  have lt := mul_lt_mul' (le_of_lt ha) hb (abs_nonneg _) (by norm_num : (0:ℝ)<1)
  linarith

end DecimalBlocks.PrimeWindowTwoPackets
