import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace DecimalBlocks.PrimeStrideArithmetic

/-- The integer coordinates of a quotient of two equal-norm points with the
same projective root modulo the norm. -/
theorem unit_of_common_root {a b c d h s : ℤ} (nh : h ≠ 0)
    (na : a^2 - 2*b^2 = h) (nc : c^2 - 2*d^2 = h)
    (ha : h ∣ a-s*b) (hc : h ∣ c-s*d) (hs : h ∣ s^2-2) :
    ∃ u v : ℤ, u^2-2*v^2=1 ∧ c=u*a+2*v*b ∧ d=v*a+u*b := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hc
  obtain ⟨w,hw⟩ := hs
  have hx' : a = s*b+h*x := by linarith
  have hy' : c = s*d+h*y := by linarith
  let u := w*b*d+s*b*y+s*d*x+h*x*y
  let v := x*d-y*b
  have hu : h*u=a*c-2*b*d := by
    dsimp [u]
    rw [hx',hy']
    linear_combination -b*d*hw
  have hv : h*v=a*d-b*c := by
    dsimp [v]
    rw [hx',hy']
    ring
  have eq₁ : h*(u*a+2*v*b) = h*c := by linear_combination a*hu+2*b*hv+c*na
  have eq₂ : h*(v*a+u*b) = h*d := by linear_combination a*hv+b*hu+d*na
  have nrm : (h*u)^2-2*(h*v)^2=h^2 := by
    rw [hu,hv]
    linear_combination (c^2-2*d^2)*na+h*nc
  refine ⟨u,v,?_, (mul_left_cancel₀ nh eq₁).symm, (mul_left_cancel₀ nh eq₂).symm⟩
  apply mul_left_cancel₀ (show h^2 ≠ 0 by positivity)
  linear_combination nrm

/-- The determinant of two points on a Pell-unit orbit is their fixed
signed norm times the imaginary coordinate of the intervening unit. -/
theorem orbit_det (a b u v : ℤ) :
    a*(v*a+u*b)-b*(u*a+2*v*b) = (a^2-2*b^2)*v := by ring

/-- Projecting powers of a scalar modulo p also computes the first-order
coefficient transverse to the scalars. -/
theorem power_re_mod {p : ℕ} (z : ℤ√2) (hz : (z.im : ZMod p)=0) (n : ℕ) :
    ((z^n).re : ZMod p) = (z.re : ZMod p)^n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,Zsqrtd.mul_re,hz,ih]

theorem power_im_mod {p : ℕ} (z : ℤ√2) (hz : (z.im : ZMod p)=0) (n : ℕ) :
    ∃ c : ℤ, (z^(n+1)).im=z.im*c ∧
      (c : ZMod p) = (n+1 : ZMod p)*(z.re : ZMod p)^n := by
  induction n with
  | zero => exact ⟨1,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc,hcm⟩ := ih
    refine ⟨(z^(n+1)).re+c*z.re,?_,?_⟩
    · rw [pow_succ _ (n+1), Zsqrtd.mul_im, hc]
      ring
    · push_cast
      rw [power_re_mod z hz, hcm, pow_succ]
      ring

/-- Exact p-adic order of the imaginary coordinate, with integral witnesses.
The index is one less than the order, so that the coordinate vanishes mod p. -/
def Layer (p : ℕ) (s : ℕ) (z : ℤ√2) : Prop :=
  (z.re : ZMod p) ≠ 0 ∧ ∃ u : ℤ, z.im=(p:ℤ)^(s+1)*u ∧ (u : ZMod p) ≠ 0

private theorem layer_zero {p s : ℕ} {z : ℤ√2} (h : Layer p s z) :
    (z.im : ZMod p)=0 := by
  obtain ⟨_,u,hu,_⟩ := h
  simp [hu]

/-- An exponent prime to p preserves the layer. -/
theorem layer_coprime_pow {p s n : ℕ} [Fact p.Prime] {z : ℤ√2} (hz : Layer p s z)
    (hn : (n+1 : ZMod p) ≠ 0) : Layer p s (z^(n+1)) := by
  have z0 := layer_zero hz
  obtain ⟨ar,u,hu,un⟩ := hz
  obtain ⟨c,hc,cm⟩ := power_im_mod z z0 n
  refine ⟨?_,u*c,?_,?_⟩
  · rw [power_re_mod z z0]
    exact pow_ne_zero _ ar
  · rw [hc,hu,mul_assoc]
  · push_cast
    rw [cm]
    exact mul_ne_zero un (mul_ne_zero hn (pow_ne_zero _ ar))

/-- The two residue characteristics used by decimal canonical starts. -/
theorem layer_prime_step {p s : ℕ} {z : ℤ√2} (hp : p=2 ∨ p=5)
    (hz : Layer p s z) : Layer p (s+1) (z^p) := by
  have z0 := layer_zero hz
  obtain ⟨ar,u,hu,un⟩ := hz
  rcases hp with rfl|rfl
  · refine ⟨?_,z.re*u,?_,?_⟩
    · rw [power_re_mod z z0]
      exact pow_ne_zero _ ar
    · rw [pow_two,Zsqrtd.mul_im,hu,pow_succ _ (s+1)]
      ring
    · push_cast
      exact mul_ne_zero ar un
  · letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    refine ⟨?_,u*(z.re^4+4*z.re^2*z.im^2+4*((5:ℤ)^s*u)*z.im^3),?_,?_⟩
    · rw [power_re_mod z z0]
      exact pow_ne_zero _ ar
    · have im : (z^5).im=5*z.re^4*z.im+20*z.re^2*z.im^3+4*z.im^5 := by
        simp only [pow_succ,Zsqrtd.mul_im,Zsqrtd.mul_re,pow_zero,Zsqrtd.one_re,Zsqrtd.one_im]
        ring
      rw [im,hu]
      push_cast
      simp only [pow_succ]
      ring
    · push_cast
      simpa [z0] using (mul_ne_zero un (pow_ne_zero 4 ar))

/-- Full valuation along n=p^s*m, p ∤ m, for a seed with one
factor p in the square-root coordinate. -/
theorem layer_at_index {p m : ℕ} [Fact p.Prime] {z : ℤ√2}
    (hp : p=2 ∨ p=5) (hz : Layer p 0 z) (hm : (m+1 : ZMod p) ≠ 0) (s : ℕ) :
    Layer p s (z^(p^s*(m+1))) := by
  have steps (j : ℕ) : Layer p j (z^(p^j)) := by
    induction j with
    | zero => simpa using hz
    | succ j ih =>
      rw [pow_succ,pow_mul]
      exact layer_prime_step hp ih
  rw [pow_mul]
  exact layer_coprime_pow (steps s) hm

def pellUnit : ℤ√2 := ⟨3,2⟩

theorem two_seed : Layer 2 0 pellUnit := by
  refine ⟨by decide,1,by decide,by decide⟩

theorem five_seed : Layer 5 0 (pellUnit^3) := by
  refine ⟨by decide,14,by decide,by decide⟩

/-- Away from the multiples of three the imaginary coefficient of the
Pell unit does not vanish mod five. -/
theorem five_off_three (n : ℕ) (s : ℕ) (hs : s=1 ∨ s=2) :
    ((pellUnit^(3*n+s)).im : ZMod 5) ≠ 0 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have zr : ((pellUnit^3).re : ZMod 5) ≠ 0 := by decide
  have zi : ((pellUnit^3).im : ZMod 5) = 0 := by decide
  have zero (j : ℕ) : (((pellUnit^3)^j).im : ZMod 5) = 0 := by
    induction j with
    | zero => simp
    | succ n ih =>
      rw [pow_succ _ n,Zsqrtd.mul_im]
      push_cast
      rw [zi,ih]
      ring
  rw [pow_add,pow_mul,Zsqrtd.mul_im]
  push_cast
  rw [zero,power_re_mod _ zi]
  simp only [zero_mul,add_zero]
  apply mul_ne_zero (pow_ne_zero n zr)
  rcases hs with rfl|rfl <;> decide

/-- Two equal projective residue colors at nearby canonical starts are
incompatible. The integer modulus may be any common divisor used for the
color, and the radius condition records the full applicable range. -/
theorem distinct_canonical_colors {p p' G : ℤ} {u r : ℝ} {h : ℕ}
    (hg : 0<G) (hh : 0<h) (canonical : ¬(10:ℤ) ∣ p')
    (hit : |u-p|<r) (hit' : |(10:ℝ)^h*u-p'|<r)
    (width : ((10:ℝ)^h+1)*r ≤ G) : ¬G ∣ p'-(10:ℤ)^h*p := by
  rintro ⟨m,hm⟩
  have pos : 0<(10:ℝ)^h := by positivity
  have bound : |(p':ℝ)-(10:ℝ)^h*p|<(G:ℝ) := by
    rw [abs_lt] at hit hit' ⊢
    constructor
    · nlinarith only [mul_lt_mul_of_pos_left hit.1 pos,hit'.2,width]
    · nlinarith only [mul_lt_mul_of_pos_left hit.2 pos,hit'.1,width]
  have ibound : |p'-(10:ℤ)^h*p|<G := by exact_mod_cast bound
  rw [hm,abs_mul,abs_of_pos hg] at ibound
  have sm : |m|<1 := by
    apply lt_of_not_ge
    intro bad
    have := mul_le_mul_of_nonneg_left bad hg.le
    linarith
  have eqm : m=0 := by rw [abs_lt] at sm; omega
  rw [eqm,mul_zero,sub_eq_zero] at hm
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  exact canonical ⟨(10:ℤ)^l*p,by rw [hm,pow_succ]; ring⟩

/-- Absorb the index inside the logarithm after applying the refined
two-logarithm inequality. Here y=i/L and z=d/L. -/
theorem log_index_absorption {y z C : ℝ} (hy : 0≤y) (hz : 0≤z) (hc : 1≤C)
    (input : y≤C*Real.log (2+y+z)) :
    y ≤ 2*C*Real.log (2+z)+2*C*Real.log (2*C)+1 := by
  have cpos : 0<C := by linarith
  have two : 0<2*C := by positivity
  have one : 0<1+y := by linarith
  have top : 0<2+z := by linarith
  have split : Real.log (2+y+z) ≤ Real.log (2+z)+Real.log (1+y) := by
    rw [←Real.log_mul top.ne' one.ne']
    apply Real.log_le_log (by linarith)
    nlinarith [mul_nonneg hz hy]
  have small := Real.log_le_sub_one_of_pos (div_pos one two)
  rw [Real.log_div one.ne' two.ne'] at small
  have scaled := mul_le_mul_of_nonneg_left small two.le
  have cancel : 2*C*((1+y)/(2*C))=1+y := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left split cpos.le]

end DecimalBlocks.PrimeStrideArithmetic
