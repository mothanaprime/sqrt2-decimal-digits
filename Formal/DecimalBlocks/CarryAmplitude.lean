import Mathlib

namespace DecimalBlocks.CarryAmplitude

/-- Central second difference after subtracting the common affine term. -/
theorem expand {R : Type*} [CommRing R] (D P J g u v : R) :
    (D*v+J)*(2*g+P*(D*v+J)) - (D*u+J)*(2*g-P*(D*u+J))
      - 2*P*J^2 =
    D*(2*(v-u)*g + P*(D*(u^2+v^2)+2*J*(u+v))) := by ring

/-- Locally the first summand contributes -48(v-u), the other -8(u+v). -/
theorem residue (u v k : ℤ) :
    -48*(v-u)-8*(u+v)+99*k = 40*u-56*v+99*k := by ring

theorem decode (u v a b k l : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h' : a+b ≤ 1)
    (eq : (40*u-56*v+99*k)%99 = (40*a-56*b+99*l)%99) :
    u = a ∧ v = b := by
  have f : (u=0 ∧ v=0) ∨ (u=1 ∧ v=0) ∨ (u=0 ∧ v=1) := by omega
  have g : (a=0 ∧ b=0) ∨ (a=1 ∧ b=0) ∨ (a=0 ∧ b=1) := by omega
  rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

/-- A coefficient below the threshold must vanish. -/
theorem small (u v k : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 1)
    (a : |99*(40*u-56*v+99*k)| < 3960) :
    u = 0 ∧ v = 0 ∧ k = 0 := by
  rw [abs_lt] at a
  have f : (u=0 ∧ v=0) ∨ (u=1 ∧ v=0) ∨ (u=0 ∧ v=1) := by omega
  rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem below_4257 (u v k : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 1)
    (a : |99*(40*u-56*v+99*k)| < 4257) : v=0 ∧ k=0 := by
  rw [abs_lt] at a
  have f : (u=0 ∧ v=0) ∨ (u=1 ∧ v=0) ∨ (u=0 ∧ v=1) := by omega
  rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

/-- The coefficient of the next unknown digit is the first signed crossing. -/
theorem recover (w known a b : ℤ) (hw : w ≠ 0)
    (he : known + 2*w*a = known + 2*w*b) : a = b := by
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hw) (add_left_cancel he)

/-- Quadratic norm cost for a pair of integer periodic approximants.
The nonzero integer norm supplies the premise on the product. -/
theorem norm_cost (p q x h err : ℝ) (hx : x^2=2)
    (hn : 1 ≤ |p^2-2*q^2|) (hp : |p+x*q| ≤ h) (he : |p-x*q| ≤ err) :
    1 ≤ h*err := by
  have eq : p^2-2*q^2 = (p+x*q)*(p-x*q) := by
    linear_combination q^2*hx
  rw [eq, abs_mul] at hn
  exact hn.trans (mul_le_mul hp he (abs_nonneg _) ((abs_nonneg _).trans hp))

open Polynomial in
theorem double_index (u v : Polynomial (ZMod 2)) (i : ℕ) :
    (u^2+v^2).coeff (2*i) = u.coeff i + v.coeff i := by
  have one (f : Polynomial (ZMod 2)) :
      (f^2).coeff (2*i) = f.coeff i := by
    rw [← Polynomial.expand_char (p := 2) f, Polynomial.coeff_map,
        Polynomial.coeff_expand_mul' (by decide : 0 < 2)]
    generalize f.coeff i = a
    revert a
    decide
  rw [Polynomial.coeff_add, one, one]

end DecimalBlocks.CarryAmplitude
