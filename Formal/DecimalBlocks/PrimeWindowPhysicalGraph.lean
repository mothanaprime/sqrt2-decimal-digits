import DecimalBlocks.PrimeWindowPrivateUnitOrder
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowPhysicalGraph

/-- A cut leaving a gap of length `d` turns every short circular displacement
into the difference of the same two integer potentials. -/
theorem cut_lift (x y u v d : ℝ) (i j p : ℤ)
    (hx : x=i+u) (hy : y=j+v) (hu : 0≤u) (hv : 0≤v)
    (hu' : u≤1-d) (hv' : v≤1-d) (close : |y-x-p|<d) : p=j-i := by
  rcases abs_lt.mp close with ⟨lo,hi⟩
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · have H : (p:ℝ)+1≤(j:ℝ)-(i:ℝ) := by exact_mod_cast (show p+1≤j-i by omega)
    linarith
  · have H : (j:ℝ)-(i:ℝ)+1≤(p:ℝ) := by exact_mod_cast (show j-i+1≤p by omega)
    linarith

/-- Fixing three distinct vertices, the physical cross ratio distinguishes all
remaining vertices whenever it is defined. The identity uses no division. -/
theorem cross_ratio_injective {F : Type*} [Field F] {a b c x y : F}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (eq : ((c-a)*(x-b))*((c-b)*(y-a)) = ((c-a)*(y-b))*((c-b)*(x-a))) : x=y := by
  have hz : (c-a)*(c-b)*(b-a)*(x-y)=0 := by linear_combination eq
  rcases mul_eq_zero.mp hz with h | h
  · exact False.elim ((mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ac.symm)
      (sub_ne_zero.mpr bc.symm)) (sub_ne_zero.mpr ab.symm)) h)
  · exact sub_eq_zero.mp h

/-- Both signed norms and the two mixed conjugate terms are kept separately in
order to avoid squaring the height of a unit to a large power. -/
theorem difference_norm {F : Type*} [CommRing F] {u v : F} (unit : u*v=1)
    (x x' y y' : F) : (x-u*y)*(x'-v*y')=x*x'+y*y'-u*y*x'-v*y'*x := by
  linear_combination y*y'*unit

/-- The balanced absolute norm identifies the coset over the number field. -/
theorem distinct_norms_no_unit {F : Type*} [CommRing F] {u v x x' y y' : F}
    (hu : u*v=1) (hn : x*x'≠y*y') : x≠u*y ∨ x'≠v*y' := by
  by_contra! h
  apply hn
  rw [h.1,h.2]
  linear_combination y*y'*hu

/-- Transfer to the real budget for a single exponent or exponent vector. -/
theorem single_relation_cost (D : ℕ) (hD : D≠0) (pivots : Finset ℕ) (h B : ℝ)
    (hh : 0<h) (sub : pivots⊆D.primeFactors)
    (large : ∀ p∈pivots, h≤Real.log p) (height : Real.log D≤B*h) :
    (pivots.card:ℝ)≤B := by
  exact (le_of_mul_le_mul_right
    ((PrimeWindowPrivateUnitOrder.private_prime_budget D hD pivots h sub large).trans height) hh)

/-- The actual six generators at a shared target have at most a two-unit
alternating correction on a rectangle, from the two one-step corrections. -/
theorem rectangle_exponents (m₁ m₂ m₃ m₄ : ℤ)
    (h : |m₁-m₂|≤1) (h' : |m₃-m₄|≤1) : |(m₁-m₂)-(m₃-m₄)|≤2 := by
  exact (abs_sub _ _).trans (by linarith)

end DecimalBlocks.PrimeWindowPhysicalGraph
