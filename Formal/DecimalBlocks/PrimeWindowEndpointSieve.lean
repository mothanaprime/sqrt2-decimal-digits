import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic

/-! A fixed right endpoint has one element whose images at all private ideals
are rationals with the full repunit-minus-one denominators `10^d - 1`. -/

namespace DecimalBlocks.PrimeWindowEndpointSieve

open Polynomial
open scoped BigOperators

/-- `P` and `A` are the right and left truncated prefixes; `x = 10^d`. -/
theorem endpoint_identity {R : Type*} [CommRing R] (x P A w T ξ : R) :
    x * (P - A + w + (x-1)*T*ξ) =
      (x-1)*(P + x*T*ξ) + (P - x*A + x*w) := by ring

/-- This form computes the original norm from the common endpoint and signed suffix. -/
theorem cleared_endpoint_norm {R : Type*} [CommRing R] (x P A w T : R) :
    (x-1)^2*(P^2-2*(x*T)^2) + 2*P*(x-1)*(P-x*A+x*w) + (P-x*A+x*w)^2 =
      x^2*((P-A+w)^2-2*((x-1)*T)^2) := by ring

/-- The signed suffix and the row numerator differ by a multiple of `x - 1`. -/
theorem suffix_sub_numerator {R : Type*} [CommRing R] (x P A w : R) :
    (P - x*A + x*w) - (P - A + w) = (x-1)*(w-A) := by ring

/-- Clearing the denominator of a modular root gives a root of the scaled polynomial. -/
theorem private_root_clears {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (F : ℤ[X]) (b u : ℤ) (z : R) (hu : φ u = φ b * z) (hz : F.eval₂ φ z = 0) :
    (F.scaleRoots b).eval₂ φ (φ u) = 0 := by
  rw [hu, scaleRoots_eval₂_mul, hz, mul_zero]

/-- When the cleared value is smaller than the private prime, it vanishes in `ℚ`. -/
theorem private_root_lifts (F : ℤ[X]) {b u l : ℤ} (hb : b ≠ 0)
    (hd : l ∣ (F.scaleRoots b).eval u)
    (hs : ((F.scaleRoots b).eval u).natAbs < l.natAbs) :
    F.eval₂ (Int.castRingHom ℚ) ((u : ℚ) / b) = 0 := by
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hs
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have he : (F.scaleRoots b).eval₂ (Int.castRingHom ℚ) ((Int.castRingHom ℚ) u) = 0 := by
    rw [eval₂_at_apply, hz, map_zero]
  have hu : (Int.castRingHom ℚ) u = (Int.castRingHom ℚ) b * ((u : ℚ) / b) := by
    change (u : ℚ) = b * ((u : ℚ) / b)
    field_simp
  rw [hu, scaleRoots_eval₂_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hbq)

/-- Directly pass from an actual modular evaluation to its lifted rational root. -/
theorem private_root_to_rat (F : ℤ[X]) (l : ℕ) {b u : ℤ} (z : ZMod l) (hb : b ≠ 0)
    (hu : (u : ZMod l) = (b : ZMod l) * z) (hz : F.eval₂ (Int.castRingHom (ZMod l)) z = 0)
    (hs : ((F.scaleRoots b).eval u).natAbs < l) :
    F.eval₂ (Int.castRingHom ℚ) ((u : ℚ) / b) = 0 := by
  have h := private_root_clears (Int.castRingHom (ZMod l)) F b u z hu hz
  rw [eval₂_at_apply] at h
  exact private_root_lifts F hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp h) (by simpa)

/-- Distinct lifted labels may be counted as distinct rational roots. -/
theorem root_capacity (F : ℚ[X]) (hF : F ≠ 0) (s : Finset ℚ)
    (hr : ∀ z ∈ s, F.eval z = 0) : s.card ≤ F.natDegree := by
  apply card_le_degree_of_subset_roots
  intro z hz
  exact (mem_roots hF).2 (hr z hz)

/-- Gauss descent gives divisibility of the *product* of leading coefficients,
without any pairwise-coprimality hypothesis on those coefficients. Here `P`
is the primitive part of the test polynomial. -/
theorem product_leadingCoeff_dvd {ι : Type*} (s : Finset ι) (factor : ι → ℤ[X])
    (P : ℤ[X]) (hp : P.IsPrimitive) (hf : (∏ i ∈ s, factor i).IsPrimitive)
    (hd : (∏ i ∈ s, factor i).map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ)) :
    (∏ i ∈ s, (factor i).leadingCoeff) ∣ P.leadingCoeff := by
  obtain ⟨Q, hQ⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hf hp).2 hd
  exact ⟨Q.leadingCoeff, by rw [hQ, leadingCoeff_mul, leadingCoeff_prod]⟩

/-- The common endpoint already has a monic quadratic annihilator. -/
theorem common_quadratic {R : Type*} [CommRing R] (P T ξ : R) (hξ : ξ^2 = 2) :
    (P+T*ξ)^2 - 2*P*(P+T*ξ) + (P^2-2*T^2) = 0 := by
  linear_combination T^2 * hξ

end DecimalBlocks.PrimeWindowEndpointSieve
