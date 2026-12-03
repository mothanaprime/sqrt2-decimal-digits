import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowUnitDenominators

/-- Four small lifts of the values of a quadratic satisfy an exact integer recurrence. -/
theorem lift_four {q M a b c d k₀ k₁ k₂ k₃ : ℤ}
    (h₀ : q ∣ a-k₀) (h₁ : q ∣ b-k₁) (h₂ : q ∣ c-k₂) (h₃ : q ∣ d-k₃)
    (hk : k₃-3*k₂+3*k₁-k₀=0)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M)
    (hq : 8*M < q) : d-3*c+3*b-a=0 := by
  obtain ⟨u₀,h₀⟩ := h₀
  obtain ⟨u₁,h₁⟩ := h₁
  obtain ⟨u₂,h₂⟩ := h₂
  obtain ⟨u₃,h₃⟩ := h₃
  apply Int.eq_zero_of_abs_lt_dvd (m := q)
  · refine ⟨u₃-3*u₂+3*u₁-u₀, ?_⟩
    linear_combination h₃ - 3*h₂ + 3*h₁ - h₀ + hk
  · obtain ⟨_,_⟩ := abs_le.mp ha
    obtain ⟨_,_⟩ := abs_le.mp hb
    obtain ⟨_,_⟩ := abs_le.mp hc
    obtain ⟨_,_⟩ := abs_le.mp hd
    exact abs_lt.mpr ⟨by omega,by omega⟩

/-- Vandermonde minor of three index positions. -/
def minorThree (x y z : ℤ) : ℤ := (y-x)*(z-x)*(z-y)

/-- The four-point determinant vanishes on every rational quadratic, after
clearing its coefficients. No consecutiveness of the indices is needed. -/
theorem quadratic_four_points (x y z t a b c : ℤ) :
    -(a+b*x+c*x^2)*minorThree y z t
      +(a+b*y+c*y^2)*minorThree x z t
      -(a+b*z+c*z^2)*minorThree x y t
      +(a+b*t+c*t^2)*minorThree x y z = 0 := by
  unfold minorThree
  ring

/-- A small weighted determinant lifts exactly from the prime modulus. -/
theorem small_weighted_lift {q w₀ w₁ w₂ w₃ a b c d k₀ k₁ k₂ k₃ : ℤ}
    (h₀ : q ∣ a-k₀) (h₁ : q ∣ b-k₁) (h₂ : q ∣ c-k₂) (h₃ : q ∣ d-k₃)
    (hk : w₀*k₀+w₁*k₁+w₂*k₂+w₃*k₃=0)
    (hs : |w₀*a+w₁*b+w₂*c+w₃*d| < q) : w₀*a+w₁*b+w₂*c+w₃*d=0 := by
  obtain ⟨u₀,h₀⟩ := h₀
  obtain ⟨u₁,h₁⟩ := h₁
  obtain ⟨u₂,h₂⟩ := h₂
  obtain ⟨u₃,h₃⟩ := h₃
  apply Int.eq_zero_of_abs_lt_dvd (m := q) _ hs
  refine ⟨w₀*u₀+w₁*u₁+w₂*u₂+w₃*u₃,?_⟩
  linear_combination w₀*h₀ + w₁*h₁ + w₂*h₂ + w₃*h₃ + hk

/-- Twice the integer-valued quadratic interpolating the first three entries. -/
def twiceInterpolant (a b c j : ℤ) : ℤ :=
  2*a + 2*(b-a)*j + (c-2*b+a)*j*(j-1)

theorem twiceInterpolant_third (a b c j : ℤ) :
    twiceInterpolant a b c (j+3) - 3*twiceInterpolant a b c (j+2)
    + 3*twiceInterpolant a b c (j+1) - twiceInterpolant a b c j = 0 := by
  unfold twiceInterpolant
  ring

/-- Exact interpolation throughout the entire interval, including its two boundaries. -/
theorem interpolation_interval (A : ℕ → ℤ) (J : ℕ)
    (h : ∀ j, j+3 ≤ J → A (j+3)-3*A (j+2)+3*A (j+1)-A j=0) :
    ∀ n ≤ J, 2*A n = twiceInterpolant (A 0) (A 1) (A 2) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => simp [twiceInterpolant]
    | 1 => simp [twiceInterpolant]; ring
    | 2 => norm_num [twiceInterpolant]; ring
    | j+3 =>
      have h₀ := ih j (by omega) (by omega)
      have h₁ := ih (j+1) (by omega) (by omega)
      have h₂ := ih (j+2) (by omega) (by omega)
      have h₃ := h j hn
      have hI := twiceInterpolant_third (A 0) (A 1) (A 2) j
      push_cast at h₁ h₂ ⊢
      linear_combination 2*h₃ + 3*h₂ - 3*h₁ + h₀ - hI

/-- Pell norms on a lattice line, with discriminant determined by its oriented area. -/
theorem norm_discriminant (h₁ c₁ h₂ c₂ g : ℤ) :
    (2*h₁*h₂-4*g^2*c₁*c₂)^2
      -4*(h₁^2-2*g^2*c₁^2)*(h₂^2-2*g^2*c₂^2)
    = 8*g^2*(h₁*c₂-h₂*c₁)^2 := by ring

/-- An integer value dividing both polynomial evaluations divides any integral
Bézout constant, in particular the (nonzero) resultant in the coprime case. -/
theorem dvd_bezout_constant {A K P Q : Polynomial ℤ} {C j a : ℤ}
    (hB : P*A+Q*K=Polynomial.C C) (hA : a ∣ A.eval j) (hK : a ∣ K.eval j) :
    a ∣ C := by
  have he := congrArg (Polynomial.eval j) hB
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at he
  rw [←he]
  exact dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hK _)

/-- One norm model works simultaneously for all half-units having conductor
dividing g'.  The integer coordinates here are those of V*(2*x+g'*y*√2). -/
theorem shared_norm_coordinates (A C x y g g' : ℤ) (hc : g ∣ 2*C) (hg : g ∣ g') :
    g ∣ A*g'*y+2*C*x ∧
    (2*A*x+2*C*g'*y)^2-2*(A*g'*y+2*C*x)^2 =
    (A^2-2*C^2)*(4*x^2-2*(g')^2*y^2) := by
  refine ⟨?_, by ring⟩
  obtain ⟨u,hu⟩ := hc
  obtain ⟨w,hw⟩ := hg
  exact ⟨A*w*y+u*x, by rw [hu,hw]; ring⟩

/-- For a primitive pair, the shared half-unit model has no bad prime 3.
The hypothesis on the first two coordinates is precisely the part of
primitivity used in the proof. -/
theorem shared_norm_mod_three (g x y : ZMod 3) (hg : g ≠ 0)
    (hp : x ≠ 0 ∨ y ≠ 0) : 4*x^2-2*g^2*y^2 ≠ 0 := by
  revert hg hp
  revert g x y
  decide

/-- Transport the entire denominator lattice across half-units.  When
d=g/2, oddness of A and of C/d gives the displayed compatibility. -/
theorem conductor_lattice_iff (g d A C x y : ℤ) (hunit : IsCoprime A g)
    (hc : g ∣ C+A*d) : g ∣ C*x+A*y ↔ g ∣ y-d*x := by
  obtain ⟨r,hr⟩ := hc
  obtain ⟨u,v,hu⟩ := hunit
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨u*(k-r*x)+v*(y-d*x),?_⟩
    linear_combination u*hk - (u*x)*hr - (y-d*x)*hu
  · rintro ⟨k,hk⟩
    refine ⟨r*x+A*k,?_⟩
    linear_combination x*hr + A*hk

theorem half_conductor_compatibility (d a s : ℤ) :
    2*d ∣ d*(2*s+1)+(2*a+1)*d := by
  exact ⟨s+a+1,by ring⟩

/-- This applies simultaneously at z=10^t for every t. Avoiding q|p(p-1)
at the primes of a fixed norm excludes every geometric factor for the stride. -/
theorem geometric_bad_prime {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (z : ZMod p) (vanish : ∑ j ∈ Finset.range q, z^j = 0) :
    q = p ∨ q ∣ p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h : z = 1
  · have hz : (q : ZMod p) = 0 := by simpa [h] using vanish
    exact Or.inl ((hq.eq_one_or_self_of_dvd p
      ((ZMod.natCast_zmod_eq_zero_iff_dvd q p).mp hz)).resolve_left hp.ne_one).symm
  · have hpow : z^q=1 := by
      have H := geom_sum_mul z q
      rw [vanish, zero_mul] at H
      exact sub_eq_zero.mp H.symm
    have nz : z ≠ 0 := by
      rintro rfl
      simp [zero_pow hq.ne_zero] at hpow
    have ord := (hq.eq_one_or_self_of_dvd (orderOf z)
      (orderOf_dvd_of_pow_eq_one hpow)).resolve_left (fun h₁ => h (orderOf_eq_one_iff.mp h₁))
    exact Or.inr (ord ▸ ZMod.orderOf_dvd_card_sub_one nz)

/-- A prime obstruction at any label forces the stride to divide the same
integer, independent of the label length t. -/
theorem stride_dvd_obstruction (primes : Finset ℕ) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (mem : p ∈ primes) (z : ZMod p)
    (vanish : ∑ j ∈ Finset.range q, z^j=0) :
    q ∣ ∏ l ∈ primes, l*(l-1) := by
  have hd : q ∣ p*(p-1) := by
    rcases geometric_bad_prime hq hp z vanish with h | h
    · subst q
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right h _
  exact hd.trans (Finset.dvd_prod_of_mem (fun l : ℕ => l*(l-1)) mem)

/-- Count bad strides simultaneously over the (few) common conductor types.
Each type uses one nonzero obstruction; all candidates are prime and >= Y. -/
theorem common_exception_count {ι : Type*} (types : Finset ι) (Q : Finset ℕ)
    (obstruction : ι → ℕ) {Y C : ℕ} (hY : 0 < Y)
    (prime : ∀ q ∈ Q, q.Prime) (large : ∀ q ∈ Q, Y ≤ q)
    (positive : ∀ g ∈ types, 0 < obstruction g)
    (small : ∀ g ∈ types, obstruction g < Y^(C+1)) :
    (types.biUnion (fun g => Q.filter (fun q => q ∣ obstruction g))).card ≤
      types.card*C := by
  apply Finset.card_biUnion_le_card_mul
  intro g hg
  let bad := Q.filter (fun q => q ∣ obstruction g)
  change bad.card ≤ C
  have prod_dvd := Finset.prod_primes_dvd (s := bad) (obstruction g)
    (fun q hq => (prime q (Finset.mem_filter.mp hq).1).prime)
    (fun _ hq => (Finset.mem_filter.mp hq).2)
  have low := Finset.pow_card_le_prod bad (fun q => q) Y
    (fun q hq => large q (Finset.mem_filter.mp hq).1)
  by_contra! h
  have step := Nat.pow_le_pow_right hY (show C+1 ≤ bad.card by omega)
  exact (Nat.not_le_of_lt (small g hg))
    (step.trans (low.trans (Nat.le_of_dvd (positive g hg) prod_dvd)))

end DecimalBlocks.PrimeWindowUnitDenominators
