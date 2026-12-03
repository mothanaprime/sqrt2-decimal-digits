import Mathlib.Tactic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Associated

namespace DecimalBlocks.PrimeWindowEndpointHeight

/-- Coordinates of (a W+b) - U (c W+d) for W=P+S sqrt(2), U=u+v sqrt(2). -/
def realCoeff (a b c d P S u v : ℤ) : ℤ :=
  a*P+b-u*(c*P+d)-2*v*c*S

def rootCoeff (a c d P S u v : ℤ) : ℤ :=
  a*S-u*c*S-v*(c*P+d)

/-- The exact coefficient lattice, with any chosen Bezout identity for S/g,v/g. -/
theorem exact_lattice (a b c d P g s w u x y : ℤ) (hg : g ≠ 0) (hs : s ≠ 0)
    (bez : x*s+y*w=1) :
    realCoeff a b c d P (g*s) u (g*w)=0 ∧ rootCoeff a c d P (g*s) u (g*w)=0 ↔
    ∃ h : ℤ, d=h*s-c*P ∧ a=c*u+h*w ∧ b=h*(s*u-w*P)+c*(2*(g*s)*(g*w)-u*P) := by
  constructor
  · rintro ⟨hr,ht⟩
    unfold realCoeff at hr
    unfold rootCoeff at ht
    have hmul : g * (s*(a-c*u)-w*(c*P+d)) = 0 := by linear_combination ht
    have he := (mul_eq_zero.mp hmul).resolve_left hg
    let h := x*(c*P+d)+y*(a-c*u)
    have hd : h*s = c*P+d := by
      dsimp [h]
      linear_combination (c*P+d)*bez+y*he
    have ha : s*(a-c*u-h*w)=0 := by linear_combination he-w*hd
    have ha' := (mul_eq_zero.mp ha).resolve_left hs
    refine ⟨h, by linarith only [hd], by linarith only [ha'], ?_⟩
    linear_combination hr - u*hd - P*ha'
  · rintro ⟨h,rfl,rfl,rfl⟩
    constructor <;> simp only [realCoeff, rootCoeff] <;> ring

/-- Norm of the denominator throughout this lattice. -/
theorem denominator_norm (P c h g s : ℤ) :
    (c*P + (h*s-c*P))^2 - 2*(c*(g*s))^2 = s^2*(h^2-2*(g*c)^2) := by ring

/-- The two conjugate images being distinct certifies a nonconstant fractional map. -/
theorem determinant_ne_zero {K : Type*} [Field K] {a b c d W V U T : K}
    (one : a*W+b=U*(c*W+d)) (two : a*V+b=T*(c*V+d))
    (denW : c*W+d ≠ 0) (denV : c*V+d ≠ 0) (hne : U ≠ T) : a*d-b*c ≠ 0 := by
  intro h
  have hz : (U-T)*(c*W+d)*(c*V+d)=0 := by
    linear_combination (W-V)*h - (c*V+d)*one + (c*W+d)*two
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) denW) denV) hz

/-- In rank two, a full congruence modulo an ordinary integer contributes its square. -/
theorem public_norm_square (G x y : ℤ) (hx : G ∣ x) (hy : G ∣ y) :
    G^2 ∣ x^2-2*y^2 := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u^2-2*v^2,by ring⟩

/-- Vanishing at the specified private square root forces divisibility of
the integer norm. No division and no unspecified choice of a split root. -/
theorem private_root_norm (p : ℕ) (x y : ℤ) (r : ZMod p)
    (root : r^2=2) (fit : (x : ZMod p)+y*r=0) : (p : ℤ) ∣ x^2-2*y^2 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  linear_combination ((x : ZMod p)-y*r)*fit + (y : ZMod p)^2*root

/-- Across a set of distinct primes the private divisibilities multiply. -/
theorem distinct_private_norm_product (I : Finset ℕ) (x y : ℤ)
    (prime : ∀ p ∈ I, p.Prime) (rootFit : ∀ p ∈ I,
      ∃ r : ZMod p, r^2=2 ∧ (x : ZMod p)+y*r=0) :
    (∏ p ∈ I, p) ∣ (x^2-2*y^2).natAbs := by
  apply Finset.prod_primes_dvd _ (fun p hp => (prime p hp).prime)
  intro p hp
  obtain ⟨r,hr,h⟩ := rootFit p hp
  simpa using Int.natAbs_dvd_natAbs.mpr (private_root_norm p x y r hr h)

/-- The product of private prime norms can be combined with the public square;
the private product need only be coprime to the common modulus. -/
theorem public_private_divisor (G L x y : ℤ) (cop : IsCoprime G L)
    (hx : G ∣ x) (hy : G ∣ y) (priv : L ∣ x^2-2*y^2) :
    G^2*L ∣ x^2-2*y^2 :=
  (show IsCoprime (G^2) L from cop.pow_left).mul_dvd (public_norm_square G x y hx hy) priv

/-- Strict norm separation forces the norm itself to vanish. -/
theorem public_private_zero (G L x y : ℤ) (cop : IsCoprime G L)
    (hx : G ∣ x) (hy : G ∣ y) (priv : L ∣ x^2-2*y^2)
    (small : (x^2-2*y^2).natAbs < (G^2*L).natAbs) : x^2-2*y^2=0 := by
  have hd := Int.natAbs_dvd_natAbs.mpr (public_private_divisor G L x y cop hx hy priv)
  by_contra h
  exact (Nat.not_le_of_lt small) (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hd)

/-- Coordinates after clearing the denominator of a rational root, for the two rows
of a matrix. The two factors are integral by primitivity of the input fraction. -/
theorem common_rational_root (a b c d n t X Y : ℤ) (bez : X*t+Y*n=1)
    (num : a*n+b*t=0) (den : c*n+d*t=0) :
    ∃ A C : ℤ, a=A*t ∧ b= -A*n ∧ c=C*t ∧ d= -C*n := by
  have factor (j l : ℤ) (h : j*n+l*t=0) : ∃ J : ℤ, j=J*t ∧ l= -J*n := by
    refine ⟨X*j-Y*l, ?_, ?_⟩
    · linear_combination -j*bez+Y*h
    · linear_combination -l*bez+X*h
  obtain ⟨A,ha,hb⟩ := factor a b num
  obtain ⟨C,hc,hd⟩ := factor c d den
  exact ⟨A,C,ha,hb,hc,hd⟩

/-- Evaluating after lifting a coincident numerator/denominator zero leaves
a single private scalar condition on each of the other rows. -/
theorem other_private_scalar {K : Type*} [Field K] (A C n t W U : K)
    (distinct : t*W-n ≠ 0)
    (fit : (A*t)*W-A*n=U*((C*t)*W-C*n)) : A=U*C := by
  have h : (A-U*C)*(t*W-n)=0 := by linear_combination fit
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right distinct)

/-- Simultaneous interpolation by four integer coefficients, before ruling out
vanishing denominators. The output is two different coefficient vectors with
identical residues in every listed field. -/
theorem private_box_collision {B : ℕ} {F : Type*} [Fintype F]
    (f : (Fin 4 → Fin (B+1)) → F) (capacity : Fintype.card F < (B+1)^4) :
    ∃ x y, x ≠ y ∧ f x = f y := by
  apply Fintype.exists_ne_map_eq_of_card_lt f
  simpa using capacity

/-- Interpolation with constant denominator at two private primes and a full
public quadratic ring uses just three integer coefficients. -/
theorem affine_box_collision {B : ℕ} {F : Type*} [Fintype F]
    (f : (Fin 3 → Fin (B+1)) → F) (capacity : Fintype.card F < (B+1)^3) :
    ∃ x y, x ≠ y ∧ f x = f y := by
  apply Fintype.exists_ne_map_eq_of_card_lt f
  simpa using capacity

/-- A nonzero affine numerator cannot vanish at two different reduced points
after clearing each private denominator. -/
theorem two_roots_force_zero (a b n t u v : ℤ) (ht : t ≠ 0)
    (diff : n*v-u*t ≠ 0) (left : a*n+b*t=0) (right : a*u+b*v=0) : a=0 ∧ b=0 := by
  have h : a*(n*v-u*t)=0 := by linear_combination v*left-t*right
  have ha := (mul_eq_zero.mp h).resolve_right diff
  exact ⟨ha,(mul_eq_zero.mp (by simpa [ha] using left : b*t=0)).resolve_right ht⟩

/-- Every scalar multiple of an integral quadratic unit is affine in the
endpoint W. Using successive powers gives simultaneous numerator and
denominator units in every quotient where the scalar S is a unit. -/
theorem affine_unit_transport {R : Type*} [CommRing R]
    (P S root η A C A' C' : R) (n m : ℕ)
    (base : A + C*root = η^n) (shift : A' + C'*root = η^(n+m))
    (hS : IsUnit S) (hη : IsUnit η) :
    let W := P+S*root
    let den := C*W+(S*A-C*P)
    let num := C'*W+(S*A'-C'*P)
    num=η^m*den ∧ IsUnit den ∧ IsUnit num := by
  dsimp only
  have d : C*(P+S*root)+(S*A-C*P)=S*η^n := by linear_combination S*base
  have a : C'*(P+S*root)+(S*A'-C'*P)=S*η^(n+m) := by linear_combination S*shift
  rw [d,a]
  exact ⟨by rw [pow_add]; ring, hS.mul (hη.pow n), hS.mul (hη.pow (n+m))⟩

end DecimalBlocks.PrimeWindowEndpointHeight
