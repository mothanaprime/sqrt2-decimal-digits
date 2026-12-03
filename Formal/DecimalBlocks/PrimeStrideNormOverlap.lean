import DecimalBlocks.PrimeStrideOverlap

/-! Shared roots of the *reduced* Pell norms. The common modulus need not
be coprime to the original decimal denominators or their common factor. -/
namespace DecimalBlocks.PrimeStrideNormOverlap

/-- Every divisor of a reduced quadratic norm is coprime to the denominator. -/
theorem coprime_norm_denominator {a b c : ℤ} (red : IsCoprime a b)
    (norm : c ∣ a^2-2*b^2) : IsCoprime c b := by
  obtain ⟨u,v,e⟩ := red
  obtain ⟨z,hz⟩ := norm
  refine ⟨u^2*z, 2*u*v*a+(v^2+2*u^2)*b, ?_⟩
  linear_combination (u*a+v*b+1)*e - u^2*hz

/-- The projective residue of a reduced Pell point is a root of 2 modulo
each divisor of its norm, including divisors of the original denominator. -/
theorem norm_root_exists {a b c : ℤ} (red : IsCoprime a b)
    (norm : c ∣ a^2-2*b^2) : ∃ s : ℤ, c ∣ a-s*b ∧ c ∣ s^2-2 := by
  obtain ⟨u,v,e⟩ := coprime_norm_denominator red norm
  obtain ⟨z,hz⟩ := norm
  refine ⟨a*v,⟨a*u,?_⟩,⟨v^2*z - 2*u*(v*b+1),?_⟩⟩
  · linear_combination -a*e
  · linear_combination v^2*hz + 2*(v*b+1)*e

/-- Cancel all original denominator factors before testing congruence.
L is the earlier decimal power, T the intervening power, G the common
multiplier, and R,S are the residual multipliers at the two lags. -/
theorem shared_norm_root_dvd {c s p p' a b a' b' L T G R S : ℤ}
    (first : p*b=a*L*G*R) (next : p'*b'=a'*T*L*G*S)
    (red : IsCoprime a b) (red' : IsCoprime a' b')
    (norm : c ∣ a^2-2*b^2) (norm' : c ∣ a'^2-2*b'^2)
    (root : c ∣ a-s*b) (root' : c ∣ a'-s*b') :
    c ∣ R*p' - T*S*p := by
  have rel : (b*b')*(R*p'-T*S*p) = T*L*G*R*S*(b*a'-b'*a) := by
    linear_combination R*b*next - T*S*b'*first
  have det : c ∣ b*a'-b'*a := by
    obtain ⟨v,h⟩ := root
    obtain ⟨v',h'⟩ := root'
    exact ⟨b*v'-b'*v, by linear_combination b*h'-b'*h⟩
  have cleared : c ∣ (b*b')*(R*p'-T*S*p) := by
    rw [rel]
    exact dvd_mul_of_dvd_right det _
  exact ((coprime_norm_denominator red norm).mul_right
    (coprime_norm_denominator red' norm')).dvd_of_dvd_mul_left cleared

/-- Distinct canonical times produce a nonzero determinant even if the
earlier time is zero. The repunit quotient R is 1 modulo ten, while the
intervening positive power T is 0 modulo ten. -/
theorem cross_det_ne_later {p p' R S T : ℤ} (repunit : (10:ℤ) ∣ R-1)
    (later : (10:ℤ) ∣ T) (canonical : ¬(10:ℤ) ∣ p') :
    R*p'-T*S*p ≠ 0 := by
  intro zero
  obtain ⟨a,ha⟩ := repunit
  obtain ⟨b,hb⟩ := later
  apply canonical
  exact ⟨b*S*p-a*p', by linear_combination zero-p'*ha+S*p*hb⟩

/-- At one time, distinct primitive labels also give nonzero determinant. -/
theorem cross_det_ne_same {p p' G R S : ℤ} (labels : p*(G*S) ≠ p'*(G*R)) :
    R*p'-S*p ≠ 0 := by
  intro zero
  apply labels
  linear_combination -G*zero

/-- The size of the reduced cross-determinant uses the small errors at
the two actual decimal returns and omits the common multiplier. -/
theorem cross_det_size {u ρ : ℝ} {R S T : ℕ} {p p' : ℤ}
    (hr : 0<R) (hs : 0<S) (ht : 0<T)
    (first : |(R:ℝ)*u-p|<ρ) (next : |(T:ℝ)*S*u-p'|<ρ) :
    |(R:ℝ)*p'-T*S*p|<((R:ℝ)+T*S)*ρ := by
  have rpos : (0:ℝ)<R := by exact_mod_cast hr
  have spos : (0:ℝ)<(T:ℝ)*S := by positivity
  have e : (R:ℝ)*p'-T*S*p =
      (T:ℝ)*S*((R:ℝ)*u-p) - R*((T:ℝ)*S*u-p') := by ring
  rw [e]
  calc
    _ ≤ |(T:ℝ)*S*((R:ℝ)*u-p)| + |(R:ℝ)*((T:ℝ)*S*u-p')| := abs_sub _ _
    _ = (T:ℝ)*S*|(R:ℝ)*u-p| + R*|(T:ℝ)*S*u-p'| := by
      rw [abs_mul,abs_mul (R:ℝ),abs_of_pos rpos,abs_of_pos spos]
    _ < (T:ℝ)*S*ρ + R*ρ := add_lt_add (mul_lt_mul_of_pos_left first spos)
      (mul_lt_mul_of_pos_left next rpos)
    _ = _ := by ring

/-- A lower bound on the common lcm budget from many norm rows of similar
height. The diagonal is allowed to be larger than the off-diagonal overlap.
Mass and row size are expressed explicitly on finite weighted sets. -/
theorem norm_lcm_inverse {I A : Type*} [DecidableEq I] [DecidableEq A]
    (rows : Finset I) (atoms : Finset A) (layer : I → Finset A) (mass : A → ℝ)
    {K w B h : ℝ} (hw : 0≤w) (hh : 0≤h)
    (positive : ∀ a ∈ atoms, 0≤mass a) (budget : ∑ a ∈ atoms, mass a ≤ 2*K)
    (heavy : ∀ i ∈ rows, w ≤ ∑ a ∈ atoms, if a ∈ layer i then mass a else 0)
    (height : ∀ i ∈ rows, (∑ a ∈ atoms, if a ∈ layer i then mass a else 0) ≤ B)
    (overlap : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j →
      (∑ a ∈ atoms, if a ∈ layer i ∧ a ∈ layer j then mass a else 0) ≤ h) :
    ((rows.card:ℝ)*w)^2 ≤ 2*K*((rows.card:ℝ)*B+(rows.card:ℝ)^2*h) := by
  classical
  let f (i : I) (a : A) : ℝ := if a ∈ layer i then 1 else 0
  let wt (i : I) := ∑ a ∈ atoms, mass a * f i a
  let gram (i j : I) := ∑ a ∈ atoms, mass a * (f i a * f j a)
  let S := ∑ i ∈ rows, wt i
  let n (a : A) := ∑ i ∈ rows, f i a
  have wt_eq (i : I) : wt i = ∑ a ∈ atoms, if a ∈ layer i then mass a else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases e : a ∈ layer i <;> simp [f,e]
  have low : (rows.card:ℝ)*w ≤ S := by
    calc
      _ = ∑ i ∈ rows, w := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => (heavy i hi).trans_eq (wt_eq i).symm
  have upper (i : I) (hi : i ∈ rows) :
      (∑ j ∈ rows, gram i j) ≤ B+(rows.card:ℝ)*h := by
    calc
      _ ≤ ∑ j ∈ rows, ((if j=i then B else 0)+h) := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases e : j=i
        · subst j
          have eq : gram i i=wt i := by
            apply Finset.sum_congr rfl
            intro a _
            by_cases ha : a ∈ layer i <;> simp [f,ha]
          rw [eq,wt_eq]
          simpa using (height i hi).trans (le_add_of_nonneg_right hh)
        · have eq : gram i j =
              ∑ a ∈ atoms, if a ∈ layer i ∧ a ∈ layer j then mass a else 0 := by
            apply Finset.sum_congr rfl
            intro a _
            by_cases x : a ∈ layer i <;> by_cases y : a ∈ layer j <;> simp [f,x,y]
          simpa [e,eq] using overlap i hi j hj (Ne.symm e)
      _ = _ := by simp [Finset.sum_add_distrib,hi]
  have tot : (∑ i ∈ rows, ∑ j ∈ rows, gram i j) ≤ (rows.card:ℝ)*B+(rows.card:ℝ)^2*h := by
    calc
      _ ≤ ∑ _i ∈ rows, (B+(rows.card:ℝ)*h) := Finset.sum_le_sum upper
      _ = _ := by simp; ring
  have se : S = ∑ a ∈ atoms, mass a * n a := by
    dsimp [S,wt,n]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have ee : (∑ a ∈ atoms, mass a*(n a)^2) =
      ∑ i ∈ rows, ∑ j ∈ rows, gram i j := by
    dsimp [gram,n]
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  have energy_nonneg : 0 ≤ ∑ a ∈ atoms, mass a*(n a)^2 :=
    Finset.sum_nonneg fun a ha => mul_nonneg (positive a ha) (sq_nonneg _)
  have budget_nonneg := (Finset.sum_nonneg positive).trans budget
  calc
    _ ≤ S^2 := by simpa [sq] using mul_self_le_mul_self (show 0 ≤ rows.card*w by positivity) low
    _ = (∑ a ∈ atoms, mass a * n a)^2 := by rw [se]
    _ ≤ (∑ a ∈ atoms, mass a) * (∑ a ∈ atoms, mass a*(n a)^2) :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul atoms positive
        (fun a ha => mul_nonneg (positive a ha) (sq_nonneg _)) (fun a _ => by ring)
    _ ≤ 2*K * (∑ a ∈ atoms, mass a*(n a)^2) :=
      mul_le_mul_of_nonneg_right budget energy_nonneg
    _ ≤ _ := by rw [ee]; exact mul_le_mul_of_nonneg_left tot budget_nonneg

end DecimalBlocks.PrimeStrideNormOverlap
