import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowPrimeResidues

open Matrix Polynomial
open scoped Matrix

/-- Coefficient recovery works even when a minor is a zero divisor modulo D. -/
theorem recover_coefficient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (v : Fin n → ℤ) (D : ℤ) (h : ∀ i, D ∣ (A *ᵥ v) i) (j : Fin n) :
    D ∣ A.det * v j := by
  have ident : A.adjugate *ᵥ (A *ᵥ v) = A.det • v := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec_assoc, one_mulVec]
  change D ∣ (A.det • v) j
  rw [← ident]
  change D ∣ ∑ k, A.adjugate j k * (A *ᵥ v) k
  apply Finset.dvd_sum
  intro k _
  exact dvd_mul_of_dvd_right (h k) _

theorem monic_coordinate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (v : Fin n → ℤ) (D : ℤ) (h : ∀ i, D ∣ (A *ᵥ v) i)
    (j : Fin n) (hj : v j = 1) : D ∣ A.det := by
  simpa [hj] using recover_coefficient A v D h j

/-- Successive monic polynomial columns supply independent powers of D. -/
theorem monic_root_product {m n : ℕ} (D : ℤ) (f : ℤ[X])
    (hf : f.Monic) (deg : f.natDegree = m) (v : Fin n → ℤ)
    (roots : ∀ i, D ∣ f.eval (v i)) :
    D ^ (∑ j : Fin n, j.val / m) ∣
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  classical
  let polys : Fin n → ℤ[X] := fun j => X ^ (j.val % m) * f ^ (j.val / m)
  have hd (j : Fin n) : (polys j).natDegree = j.val := by
    simp only [polys, natDegree_X_pow_mul _ (pow_ne_zero _ hf.ne_zero),
      natDegree_pow, deg]
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div j.val m
  have hmon (j : Fin n) : (polys j).Monic :=
    (monic_X_pow _).mul (hf.pow _)
  choose a ha using roots
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    (v i) ^ (j.val % m) * (a i) ^ (j.val / m)
  have he : (Matrix.of fun i j => (polys j).eval (v i)) =
      (Matrix.of fun i j => D ^ (j.val / m) * B i j) := by
    ext i j
    simp [polys, B, ha, mul_pow]
    ring
  rw [← det_vandermonde, det_eval_matrixOfPolynomials_eq_det_vandermonde v polys hd hmon,
    he, det_mul_row, Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

theorem normalized_norm (n M h y : ℤ) :
    (n*h+y)^2-2*(M*h)^2 = (n^2-2*M^2)*h^2+2*n*h*y+y^2 := by ring

theorem norm_on_line (p b M h v t : ℤ) :
    (p+b*t)^2-2*(M*(h+v*t))^2 =
    p^2-2*(M*h)^2+2*(p*b-2*M^2*h*v)*t+(b^2-2*M^2*v^2)*t^2 := by ring

theorem line_differences (D L R s t : ℤ)
    (hs : D ∣ L*s+R*s^2) (ht : D ∣ L*t+R*t^2) :
    D ∣ s*t*(t-s)*L ∧ D ∣ s*t*(t-s)*R := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  constructor
  · exact ⟨t^2*a-s^2*b, by linear_combination t^2*ha-s^2*hb⟩
  · exact ⟨s*b-t*a, by linear_combination s*hb-t*ha⟩

theorem line_intercept_divisor (D S p b M h v : ℤ) (hc : IsCoprime D (2*M))
    (hL : D ∣ S*(2*(p*b-2*M^2*h*v)))
    (hR : D ∣ S*(b^2-2*M^2*v^2)) :
    D ∣ S*v^2*(v*p-h*b) := by
  obtain ⟨l, hl⟩ := hL
  obtain ⟨r, hr⟩ := hR
  apply (hc.pow_right (n := 2)).dvd_of_dvd_mul_left
  exact ⟨b*v*l-2*v*p*r, by linear_combination b*v*hl-2*v*p*hr⟩

/-- A third power of the native repunit survives the square in the norm:
only the short lag label remains after two cancellations. -/
theorem public_cube (G R t U : ℤ) (hn : G ≠ 0)
    (h : G^3 ∣ (G*R)^2*U) (hr : G ∣ R-t) : G ∣ t^2*U := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := hr
  have raw : G^2*(R^2*U) = G^2*(G*u) := by linear_combination hu
  have cancel := mul_left_cancel₀ (pow_ne_zero 2 hn) raw
  exact ⟨u-v*(R+t)*U, by linear_combination cancel-(R+t)*U*hv⟩

theorem reverse_rotation (D u v A B K : ℤ)
    (hbase : D ∣ u*v-1) (h : D ∣ K*(A-u*B)) :
    D ∣ K*(v*A-B) := by
  obtain ⟨a, ha⟩ := hbase
  obtain ⟨b, hb⟩ := h
  exact ⟨v*b+K*B*a, by linear_combination v*hb+K*B*ha⟩

/-- Squaring is surjective on the odd-order group of decimal powers.
A return of the norm therefore lifts to an element of norm one after
division by a decimal power, without fixing the private unit representative. -/
theorem lift_norm_return {A B : Type*} [CommGroup A] [CommGroup B]
    (norm : A →* B) (digit z : A) (g : B) (h a b : ℕ)
    (square : norm digit = g^2) (period : g^(2*h+1) = 1)
    (hit : (norm z)^b = g^a) :
    norm (z^b / digit^((h+1)*a)) = 1 := by
  have half : g^(2*(h+1)) = g := by
    rw [show 2*(h+1) = (2*h+1)+1 by omega, pow_succ, period, one_mul]
  rw [_root_.map_div, _root_.map_pow, _root_.map_pow, square, hit, pow_mul, ← pow_mul g 2, half]
  simp

end DecimalBlocks.PrimeWindowPrimeResidues
