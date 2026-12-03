import DecimalBlocks.WordTripleFibres

namespace DecimalBlocks.SinglePellSpacing

open WordTripleFibres

/-- The four terms in the S-unit equation have no nonempty zero subsum.
The two coordinates here are the coefficients of 1 and sqrt(2) after
clearing the common denominator 2 sqrt(2). -/
theorem no_zero_subsum {u X Y a b c d : ℤ} (hu : u ≠ 0) (hx : 1 < X) (hy : 1 < Y)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (rat : -a*u+b*u = 0)
    (irr : -a*(X+Y-1)-b*(X+Y-1)+2*c*X+2*d*Y = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp_all <;> omega

/-- The two conjugate linear forms recover the entire quadratic norm. -/
theorem local_norm_product {K : Type*} [Field K] (u X Y r : K) (sq : r^2 = 2) :
    (u-r*(X+Y-1))*(u+r*(X+Y-1))*X*Y = (u^2-2*(X+Y-1)^2)*X*Y := by
  rw [← sq]; ring

/-- At every finite place the norm forms and two decimal coordinates are
independent; their common kernel consists of zero. -/
theorem local_forms_kernel {K : Type*} [Field K] [CharZero K]
    {u X Y w r : K} (hr : r ≠ 0) (h₁ : u-r*(X+Y-w)=0)
    (h₂ : u+r*(X+Y-w)=0) (h₃ : X=0) (h₄ : Y=0) : u=0 ∧ X=0 ∧ Y=0 ∧ w=0 := by
  subst X; subst Y
  simp only [zero_add, zero_sub, mul_neg, sub_neg_eq_add] at h₁ h₂
  have hu : u=0 := by linear_combination (h₁+h₂)/2
  have prod : r*w=0 := by simpa [hu] using h₁
  exact ⟨hu,rfl,rfl,(mul_eq_zero.mp prod).resolve_left hr⟩

/-- The nonzero linear-form input for the large-prime estimate, before
factoring the integer in the real quadratic field. -/
theorem dominant_power_ratio {u r X Y : ℝ} (hx : 0 < X) (hy : 2 ≤ Y) (hr : 1 ≤ r)
    (hit : |u-r*(X+Y-1)| ≤ 1) :
    0 < (u+r*(X+Y-1))/(2*r*X)-1 ∧ (u+r*(X+Y-1))/(2*r*X)-1 ≤ Y/X := by
  have den : 0 < 2*r*X := mul_pos (by linarith) hx
  rcases abs_le.mp hit with ⟨lo,hi⟩
  constructor
  · rw [sub_pos, lt_div_iff₀ den]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (by linarith : 0 ≤ r)]
  · rw [sub_le_iff_le_add, div_le_iff₀ den]
    have cancel : (Y/X+1)*(2*r*X) = (Y+X)*(2*r) := by
      field_simp [hx.ne']
      ring
    rw [cancel]
    nlinarith

def denominator (I d : ℕ) : ℤ := 10^I + 10^d - 1

def gap (s d e : ℕ) : ℤ := 10^s*(10^d-1)-(10^e-1)

/-- Multiplying one hit by 10^s and subtracting the other eliminates I. -/
theorem two_hit_elimination {x E F : ℝ} {I s d e : ℕ}
    (left : Near x (denominator I d) E) (right : Near x (denominator (I+s) e) F) :
    Near x (gap s d e) (10^s*E+F) := by
  obtain ⟨u,hu⟩ := left
  obtain ⟨v,hv⟩ := right
  refine ⟨10^s*u-v, ?_⟩
  have cancel : gap s d e = 10^s*(denominator I d)-denominator (I+s) e := by
    simp [gap,denominator,pow_add]; ring
  rw [cancel]
  push_cast
  rw [show ((10:ℝ)^s*(denominator I d:ℝ)-(denominator (I+s) e:ℝ))*x-(10^s*u-v)
      = 10^s*((denominator I d:ℝ)*x-u)-((denominator (I+s) e:ℝ)*x-v) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (10:ℝ)^s)]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) hv

/-- A positive separation of late times never gives the zero frequency. -/
theorem gap_ne_zero (s d e : ℕ) (hs : 0<s) (he : 0<e) : gap s d e ≠ 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have congr : gap (s+1) d (e+1) % 10 = 1 := by
    simp [gap, pow_succ, Int.sub_emod, Int.mul_emod]
  intro hz
  rw [hz] at congr
  norm_num at congr

/-- Effective spacing test from the nonzero Pell norm, valid at all late times. -/
theorem quadratic_spacing {I s d e : ℕ} {E F : ℝ} (hs : 0<s) (he : 0<e)
    (left : Near (Real.sqrt 2) (denominator I d) E)
    (right : Near (Real.sqrt 2) (denominator (I+s) e) F) :
    1 ≤ 4*|(gap s d e:ℝ)| *(10^s*E+F) := by
  obtain ⟨z,hz⟩ := two_hit_elimination left right
  have g := PrimeStrideMoments.sqrt_two_gap (-z) (gap s d e) (gap_ne_zero _ _ _ hs he)
  rw [Int.cast_neg, neg_add_eq_sub, mul_comm (Real.sqrt 2) _] at g
  exact g.trans (mul_le_mul_of_nonneg_left hz (by positivity))

end DecimalBlocks.SinglePellSpacing
