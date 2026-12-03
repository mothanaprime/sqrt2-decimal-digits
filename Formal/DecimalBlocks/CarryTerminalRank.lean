import Mathlib

namespace DecimalBlocks.CarryTerminalRank

/-- A common root would produce an algebraic integer equal to 1/99 or 4/99. -/
theorem no_common_value (a : ℂ) (ha : IsIntegral ℤ a) (d : ℤ)
    (hd : d = 1 ∨ d = 4) (h : 99 * a = (d : ℂ)) : False := by
  have eq : algebraMap ℚ ℂ ((d : ℚ) / 99) = a := by
    simp only [map_div₀, map_ofNat, map_intCast]
    rw [div_eq_iff (by norm_num : (99 : ℂ) ≠ 0)]
    linear_combination -h
  rw [← eq] at ha
  have t : IsIntegral ℤ ((d : ℚ) / 99) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)
      (algebraMap ℚ ℂ).injective).mp ha
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral t
  rw [eq_div_iff (by norm_num : (99 : ℚ) ≠ 0)] at hb
  change (b : ℚ) * 99 = (d : ℚ) at hb
  have : b * 99 = d := by exact_mod_cast hb
  omega

/-- After multiplication by (1-z)^2, eliminate the common digit series. -/
theorem eliminate {R : Type*} [CommRing R] (f q p g : R) :
    q * (-f*(2*g+p*f)) - f * (-q*(2*g-p*q)) = -p*f*q*(f+q) := by ring

/-- All dependencies of the two shifted factors are polynomial multiples. -/
theorem kernel_pair {R : Type*} [CommRing R]
    (f q a b : R) (h : IsCoprime f q)
    (e : a*f + b*q = 0) : ∃ t, a=q*t ∧ b= -f*t := by
  obtain ⟨u,v,hu⟩ := h
  refine ⟨v*a-u*b, ?_, ?_⟩
  · linear_combination u*e - a*hu
  · linear_combination v*e - b*hu

end DecimalBlocks.CarryTerminalRank
