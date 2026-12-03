import DecimalBlocks.UnitWindowCommon
import Mathlib.Data.Nat.GCD.Basic

namespace DecimalBlocks.UnitWindowLattice

/-- After the basis change by the first norm-one unit, the coefficient of
the second constraint is the imaginary part of the relative unit. -/
theorem relative_row (a b c d x y : ℤ) (unit : a^2-2*b^2=1) :
    d*x+c*y = (a*d-b*c)*(a*x+2*b*y)+(a*c-2*b*d)*(b*x+a*y) := by
  linear_combination -(d*x+c*y)*unit

/-- The deepest p-primary row forces y to be zero at every lesser depth;
the remaining condition is a single divisibility constraint on x. -/
theorem subordinate_row (f F a b x y : ℤ) (level : f ∣ F) (base : F ∣ y) :
    f ∣ b*x+a*y ↔ f ∣ b*x := by
  have sub : f ∣ a*y := dvd_mul_of_dvd_right (level.trans base) a
  exact dvd_add_left sub

/-- Cancel the common part of the row coefficient and its conductor. -/
theorem residual_divisor (g l b x : ℤ) (hg : g ≠ 0) (cop : IsCoprime l b) :
    g*l ∣ (g*b)*x ↔ l ∣ x := by
  constructor
  · rintro ⟨a,ha⟩
    have e : (g*b)*x=g*(l*a) := by rw [ha]; ring
    rw [mul_assoc] at e
    exact cop.dvd_of_dvd_mul_left ⟨a,mul_left_cancel₀ hg e⟩
  · rintro ⟨a,rfl⟩
    exact ⟨b*a,by ring⟩

/-- A whole family of local conditions now reduces to the largest residual
prime power. It is achieved by one of the rows. -/
theorem dominating_local_row {ι : Type*} (i₀ : ι) (p : ℤ) (v : ι → ℕ)
    (dominates : ∀ i, v i ≤ v i₀) (x : ℤ) :
    (∀ i, p^(v i) ∣ x) ↔ p^(v i₀) ∣ x :=
  ⟨fun h => h i₀, fun h i => (pow_dvd_pow p (dominates i)).trans h⟩

/-- The true primitive row (p,t) in the ancestor coordinates has a
unimodular companion, with coefficient u representing p inverse modulo t. -/
theorem ancestor_basis (p t : ℤ) (cop : IsCoprime p t) :
    ∃ u v : ℤ, p*u-t*v=1 ∧ ∀ x y : ℤ,
      (u*x-v*y)*p+(p*y-t*x)*v=x ∧ (u*x-v*y)*t+(p*y-t*x)*u=y := by
  obtain ⟨u,w,hw⟩ := cop
  refine ⟨u,-w,by linear_combination hw,?_⟩
  intro x y
  constructor
  · linear_combination x*hw
  · linear_combination y*hw

/-- Squared area accounts for the lower bound for any independent second
vector in the two real embeddings. -/
theorem squared_area (x y u v : ℝ) :
    (x*v-y*u)^2 ≤ (x^2+y^2)*(u^2+v^2) := by
  nlinarith only [sq_nonneg (x*u+y*v)]

/-- The repunit part left after passing from lag d to the common gcd grows
at least as a base power. This uses the exact decimal denominator. -/
theorem repunit_gap (d g : ℕ) (hg : g ≤ d) :
    (10^g-1)*10^(d-g) ≤ 10^d-1 := by
  have pos : 0 < (10:ℕ)^(d-g) := by positivity
  have pos' : 0 < (10:ℕ)^g := by positivity
  have e : (10:ℕ)^g * 10^(d-g) = 10^d := by rw [←pow_add,Nat.add_sub_of_le hg]
  rw [Nat.sub_mul,one_mul,e]
  omega

/-- The gcd of two repunits of distinct positive lags removes at most half
the exponent of the larger one. -/
theorem different_lag_loss (d d' : ℕ) (positive : 0 < d') (diff : d' < d) :
    (Nat.gcd (10^d-1) (10^d'-1))*10^(d - Nat.gcd d d') ≤ 10^d-1 ∧
    2*Nat.gcd d d' ≤ d := by
  have h := Nat.gcd_dvd_left d d'
  have gpos : 0 < Nat.gcd d d' := Nat.gcd_pos_of_pos_right d positive
  have small : Nat.gcd d d' < d := (Nat.le_of_dvd positive (Nat.gcd_dvd_right d d')).trans_lt diff
  constructor
  · rw [Nat.pow_sub_one_gcd_pow_sub_one]
    exact repunit_gap _ _ small.le
  obtain ⟨a,ha⟩ := h
  have ha' : 2 ≤ a := by
    by_contra! bad
    have : a=0 ∨ a=1 := by omega
    rcases this with h0|h1
    · rw [h0,mul_zero] at ha; omega
    · rw [h1,mul_one] at ha; omega
  calc
    _ ≤ Nat.gcd d d' * a := by simpa only [Nat.mul_comm 2 _] using Nat.mul_le_mul_left (Nat.gcd d d') ha'
    _ = _ := ha.symm

/-- In the real basis consisting of the unit and the actual prime generator,
the ancestor is precisely the integer congruence lattice, rescaled by t. -/
theorem scaled_ancestor (t p a b : ℤ) :
    (∃ x y : ℤ, a=t*x-p*y ∧ b=y) ↔ t ∣ a+p*b := by
  constructor
  · rintro ⟨x,y,h,rfl⟩
    exact ⟨x,by linarith⟩
  · rintro ⟨x,h⟩
    exact ⟨x,b,by linarith,rfl⟩

/-- Two ancestors represented by the same numerator residue have a
determinant divisible by the ancestor index. -/
theorem numerator_congruence_det (t p a b c d : ℤ)
    (one : t ∣ a+p*b) (two : t ∣ c+p*d) : t ∣ a*d-b*c := by
  obtain ⟨x,h⟩ := one
  obtain ⟨y,j⟩ := two
  refine ⟨x*d-b*y, ?_⟩
  linear_combination d*h-b*j

/-- Inside the actual principal prime ideal, the conductor acts just on
the second coordinate of the multiplier. -/
theorem constrained_prime_ideal {f Q p : ℤ} (div : f ∣ Q) (cop : IsCoprime f p)
    (x y : ℤ) : f ∣ p*y+Q*x ↔ f ∣ y := by
  have dx : f ∣ Q*x := dvd_mul_of_dvd_left div x
  rw [dvd_add_left dx]
  exact ⟨cop.dvd_of_dvd_mul_left, fun hy => dvd_mul_of_dvd_right hy _⟩

end DecimalBlocks.UnitWindowLattice
