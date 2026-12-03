import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowCollinearDifferences

open Finset

/-- Two collinear parents have a difference of signed norms given by the
index difference and a linear function of the pair sum. -/
theorem norm_difference (p Q a b t u : ℤ) :
    ((p-a*t)^2-2*(Q-b*t)^2) - ((p-a*u)^2-2*(Q-b*u)^2)
      = (t-u)*(-2*(a*p-2*b*Q)+(a^2-2*b^2)*(t+u)) := by ring

/-- An odd common prime of the reduced quadratic and linear coefficients
has to divide the anchor norm if the direction is primitive. -/
theorem anchor_identity (p Q A B : ℤ) :
    (A*p-2*B*Q)*(A*p+2*B*Q) - p^2*(A^2-2*B^2) =
      2*B^2*(p^2-2*Q^2) := by ring

theorem common_prime_divides_anchor {p Q A B z : ℤ} (prime : Prime z)
    (odd : ¬ z ∣ 2) (unram : ¬ z ∣ B)
    (quad : z ∣ A^2-2*B^2) (lin : z ∣ A*p-2*B*Q) :
    z ∣ p^2-2*Q^2 := by
  have hd := dvd_sub (lin.mul_right (A*p+2*B*Q)) (quad.mul_left (p^2))
  rw [anchor_identity] at hd
  rcases prime.dvd_mul.mp hd with hb | hf
  · rcases prime.dvd_mul.mp hb with htwo | hsq
    · exact False.elim (odd htwo)
    · exact False.elim (unram (prime.dvd_of_dvd_pow hsq))
  · exact hf

/-- A common divisor of two values of a primitive affine form divides the
difference of their integer arguments. This works for composite divisors. -/
theorem common_value_divides_gap {L R x y d : ℤ}
    (cop : IsCoprime L R) (hx : d ∣ L+R*x) (hy : d ∣ L+R*y) :
    d ∣ x-y := by
  obtain ⟨a,b,bez⟩ := cop
  have eq : x-y = a*(x-y)*(L+R*x)+(b-a*x)*((L+R*x)-(L+R*y)) := by
    linear_combination -(x-y)*bez
  rw [eq]
  exact dvd_add (hx.mul_left _) ((dvd_sub hx hy).mul_left _)

/-- Giving each prime to an index where its exponent is largest bounds the
lost weight of every index by the sum of its pairwise overlaps. Weights may
already include the logarithm of the prime. -/
theorem assign_largest {ι κ : Type*} [DecidableEq ι]
    (I : Finset ι) (P : Finset κ) (w : ι → κ → ℝ) (owner : κ → ι)
    (hn : ∀ i p, 0 ≤ w i p) (ho : ∀ p ∈ P, owner p ∈ I)
    (hm : ∀ i ∈ I, ∀ p ∈ P, w i p ≤ w (owner p) p)
    {i : ι} (hi : i ∈ I) :
    ∑ p ∈ P, w i p ≤
      (∑ p ∈ P, if owner p = i then w i p else 0) +
      ∑ j ∈ I.erase i, ∑ p ∈ P, min (w i p) (w j p) := by
  rw [sum_comm (s := I.erase i) (t := P), ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have pos : ∀ j ∈ I.erase i, 0 ≤ min (w i p) (w j p) :=
    fun j _ => le_min (hn i p) (hn j p)
  by_cases eq : owner p = i
  · simp only [eq, if_true]
    exact le_add_of_nonneg_right (sum_nonneg pos)
  · simp only [eq, if_false, zero_add]
    have mem : owner p ∈ I.erase i := mem_erase.mpr ⟨eq, ho p hp⟩
    have term := single_le_sum pos mem
    simpa only [min_eq_left (hm i hi p hp)] using term

/-- The quadratic moment vector at each of three distinct rational
slopes can be isolated by the polynomial vanishing at the other two. -/
theorem isolate_three_moments {x₁ x₂ x₃ y₁ y₂ y₃ a b c : ℤ}
    (s₀ : a*x₁^2+b*x₂^2+c*x₃^2=0)
    (s₁ : a*x₁*y₁+b*x₂*y₂+c*x₃*y₃=0)
    (s₂ : a*y₁^2+b*y₂^2+c*y₃^2=0)
    (h₂ : y₂*x₁-x₂*y₁ ≠ 0) (h₃ : y₃*x₁-x₃*y₁ ≠ 0) : a=0 := by
  have h : a*((y₂*x₁-x₂*y₁)*(y₃*x₁-x₃*y₁))=0 := by
    linear_combination (y₂*y₃)*s₀-(x₂*y₃+y₂*x₃)*s₁+(x₂*x₃)*s₂
  exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero h₂ h₃)

/-- After removing the smaller power of two from a chord, the first
two relevant numerators have odd cofactors. -/
theorem odd_chord_parts {q t p : ℤ} (hq : Odd q) (ht : Even t) (hp : Odd p)
    (z : ℤ) : Odd (q^2-t^2) ∧ Odd (q*p-t*z) := by
  obtain ⟨a,ha⟩ := hq
  obtain ⟨b,hb⟩ := ht
  obtain ⟨c,hc⟩ := hp
  subst q; subst t; subst p
  constructor
  · exact ⟨2*a^2+2*a-2*b^2, by ring⟩
  · exact ⟨2*a*c+a+c-b*z, by ring⟩

theorem unequal_binary_depth {m n : ℕ} (ord : m < n) {a : ℤ} (odd : Odd a)
    (b : ℤ) : (2:ℤ)^m*a ≠ 2^n*b := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ord)
  intro eq
  have fact : (2:ℤ)^n*b = 2^m * (2*(2^k*b)) := by
    rw [hk, pow_add, pow_succ]
    ring
  have eq' := mul_left_cancel₀ (pow_ne_zero m (by norm_num : (2:ℤ)≠0)) (eq.trans fact)
  obtain ⟨j,hj⟩ := odd
  omega

/-- Different earliest source indices already distinguish the first
two coordinates of the moment differences projectively. -/
theorem first_two_not_proportional {i j : ℕ} (h : i < j)
    {a b c d : ℤ} (ha : Odd a) (hd : Odd d) :
    ((2:ℤ)^(2*i)*a)*(2^j*d) ≠ (2^(2*j)*c)*(2^i*b) := by
  have left : ((2:ℤ)^(2*i)*a)*(2^j*d) = 2^(2*i+j)*(a*d) := by rw [pow_add]; ring
  have right : ((2:ℤ)^(2*j)*c)*(2^i*b) = 2^(2*j+i)*(c*b) := by rw [pow_add]; ring
  rw [left, right]
  exact unequal_binary_depth (by omega) (ha.mul hd) (c*b)

/-- Eliminate the two common coordinates without dividing by the determinant
in the residue ring. The formulas hold for arbitrary composite moduli. -/
theorem two_certificates {R : Type*} [CommRing R] {a b c d x y u v : R}
    (hx : a*x+b*y=u) (hy : c*x+d*y=v) :
    (a*d-b*c)*x=d*u-b*v ∧ (a*d-b*c)*y=a*v-c*u := by
  constructor
  · linear_combination d*hx-b*hy
  · linear_combination a*hy-c*hx

theorem predict_all_rows {R : Type*} [CommRing R] {D F P U V : R}
    (hF : D*F=V) (hP : D*P=U) (x y : R) :
    D*(x^2*F+2*x*y*P+y^2)=x^2*V+2*x*y*U+D*y^2 := by
  linear_combination x^2*hF+(2*x*y)*hP

theorem resultant_for_all_rows {R : Type*} [CommRing R] {D B P U V : R}
    (hF : D*(P^2-2*B^2)=V) (hP : D*P=U) :
    2*D^2*B^2=U^2-D*V := by
  linear_combination (D*P+U)*hP-D*hF

/-- An arbitrary finite sum whose unique lowest binary digit has odd
coefficient remains odd after removing its common power of two. -/
theorem odd_pivot_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℤ)
    {i : ι} (hi : i ∈ S) (one : Odd (f i)) (rest : ∀ j ∈ S.erase i, Even (f j)) :
    Odd (∑ j ∈ S, f j) := by
  rw [← sum_erase_add _ _ hi]
  exact (even_sum f rest).add_odd one

/-- The pivot's own coefficient may carry some extra powers of two in both
moments. The ratio still recovers its physical index. -/
theorem different_binary_pivots {i j w v : ℕ} (h : i < j) {a b c d : ℤ}
    (ha : Odd a) (hd : Odd d) :
    ((2:ℤ)^(2*i+w)*a)*(2^(j+v)*d) ≠ (2^(2*j+v)*c)*(2^(i+w)*b) := by
  have left : ((2:ℤ)^(2*i+w)*a)*(2^(j+v)*d) =
      2^((2*i+w)+(j+v))*(a*d) := by rw [pow_add _ (2*i+w) (j+v)]; ring
  have right : ((2:ℤ)^(2*j+v)*c)*(2^(i+w)*b) =
      2^((2*j+v)+(i+w))*(c*b) := by rw [pow_add _ (2*j+v) (i+w)]; ring
  rw [left, right]
  exact unequal_binary_depth (by omega) (ha.mul hd) (c*b)

/-- Cancel the modulus in two approximate relations while retaining the
sizes of their actual quotient integers. -/
theorem cancel_near_congruences {x y n m M U : ℤ}
    (hx : |x-M*n| ≤ U) (hy : |y-M*m| ≤ U) :
    |m*x-n*y| ≤ (|m|+|n|)*U := by
  have eq : m*x-n*y=m*(x-M*n)-n*(y-M*m) := by ring
  rw [eq, add_mul]
  calc
    _ ≤ |m*(x-M*n)|+|n*(y-M*m)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

/-- A moment vector parallel to the private anchor gives the same integral
hyperbola label for the two rows, with either choice of norm signs. -/
theorem private_marker {q p x y z w a b : ℤ} (hq : q ≠ 0)
    (parallel : (a*x^2-b*z^2)*(q*p)=(a*x*y-b*z*w)*q^2) :
    a*x*(q*y-p*x)=b*z*(q*w-p*z) := by
  have hz : q*(a*x*(q*y-p*x)-b*z*(q*w-p*z))=0 := by
    linear_combination -parallel
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hq)

/-- Endpoints constrain both coefficients of a linear-plus-reciprocal
envelope, even if individual summands had opposite signs. -/
theorem envelope_endpoints {a b l u : ℝ} (hl : 0<l) (hu : l<u)
    (left : b ≤ l+a*l^2) (right : a*u^2 ≤ u+b) :
    a*(u-l) ≤ 1 ∧ b*(u-l) ≤ l*u := by
  have hsum : 0<u+l := by linarith
  have ha : a*(u-l)*(u+l) ≤ 1*(u+l) := by nlinarith
  have ha' := (mul_le_mul_iff_of_pos_right hsum).mp ha
  have hb := mul_le_mul_of_nonneg_right left (sub_nonneg.mpr hu.le)
  have hal := mul_le_mul_of_nonneg_right ha' (sq_nonneg l)
  constructor
  · exact ha'
  · nlinarith

/-- A point separated from both extrema by a factor of at least 81 cannot
meet the reciprocal error band. -/
theorem interior_below_band {a b l x u : ℝ}
    (hl : 0<l) (hx : 81*l ≤ x) (hu : 81*x ≤ u)
    (ha : a*(u-l) ≤ 1) (hb : b*(u-l) ≤ l*u) :
    a*x+b/x < 1/10 := by
  have xp : 0<x := by linarith
  have dx : 0<u-l := by linarith
  have ha' : a ≤ 1/(u-l) := (le_div_iff₀ dx).mpr ha
  have hb' : b ≤ l*u/(u-l) := (le_div_iff₀ dx).mpr hb
  have tl : l/x ≤ 1/81 := (div_le_iff₀ xp).mpr (by linarith)
  have tu : x/u ≤ 1/81 := (div_le_iff₀ (by linarith : 0<u)).mpr (by linarith)
  calc
    a*x+b/x ≤ 1/(u-l)*x+(l*u/(u-l))/x :=
      add_le_add (mul_le_mul_of_nonneg_right ha' xp.le) (div_le_div_of_nonneg_right hb' xp.le)
    _ = (x+(l/x)*u)/(u-l) := by field_simp; ring
    _ ≤ (x+(1/81)*u)/(u-l) := by
      exact div_le_div_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_right tl (by linarith)) x) dx.le
    _ < 1/10 := (div_lt_iff₀ dx).mpr (by linarith)

/-- The remaining sign switch of a four-cycle would put a ratio of decimal
powers strictly between 1 and 10. All inequalities are denominator-cleared. -/
theorem mixed_reciprocal_branches_incompatible {x s t a : ℝ}
    (hs : 0<s) (ht : 0<t)
    (alo : 9*x ≤ 10*a*s^2) (ahi : 81*a*s^2 ≤ 100*x)
    (blo : 2 ≤ a*t) (bhi : 9*a*t ≤ 20)
    (decimal_gap : x*t ≤ s^2 ∨ 10*s^2 ≤ x*t) : False := by
  have ha := mul_le_mul_of_nonneg_right alo ht.le
  have hb := mul_le_mul_of_nonneg_right ahi ht.le
  have hc := mul_le_mul_of_nonneg_right blo (sq_nonneg s)
  have hd := mul_le_mul_of_nonneg_right bhi (sq_nonneg s)
  have pos := sq_pos_of_pos hs
  rcases decimal_gap with low | high <;> nlinarith

/-- Two possible origins and four possible endpoints allow five edges once
a second common neighbor, and hence a four-cycle, is forbidden. -/
theorem two_origins_four_endpoints {ι : Type*} [DecidableEq ι]
    (S T : Finset ι) (ends : (S ∪ T).card ≤ 4) (no_square : (S ∩ T).card ≤ 1) :
    S.card + T.card ≤ 5 := by
  have := card_union_add_card_inter S T
  omega

end DecimalBlocks.PrimeWindowCollinearDifferences
