import Mathlib.Tactic

namespace DecimalBlocks.InteriorCarryPhases

/-- The denominator-162 signed square tail stays in class 8 modulo 9. -/
theorem numerator_transition (x z : ℤ) (h : x % 9 = 8) :
    (10 * x - 9 * z) % 9 = 8 := by omega

theorem halved_residue (x n : ℤ) (h : x % 9 = 8) (he : x = 2*n) :
    n % 9 = 4 := by omega

/-- A signed tail in the specified coset has to pay through one side. -/
theorem signed_charge (p q r c : ℝ) (j : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : 0 ≤ c) (he : p - q = (j : ℝ) + r) :
    min r (c * (1 - r)) ≤ p + c * q := by
  rcases le_or_gt 0 j with hj | hj
  · apply (min_le_left _ _).trans
    have hj' : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith [mul_nonneg hc hq]
  · apply (min_le_right _ _).trans
    have hj' : (j : ℝ) ≤ -1 := by
      exact_mod_cast (show j ≤ -1 by omega)
    have hq' : 1 - r ≤ q := by linarith
    linarith [mul_le_mul_of_nonneg_left hq' hc]

def ninthOrbit (base start numerator denominator : ℕ) : ℕ :=
  (Finset.range 9).sum fun i =>
    let residue := start * base ^ i % 81
    min (denominator * residue) (numerator * (81 - residue))

/-- The nine residues in both the decimal and hundred-adic sampling order,
at weights 8 and 76/5. -/
theorem complete_orbits : ∀ start : Fin 81, start.val % 9 = 4 →
    ninthOrbit 10 start.val 8 1 = 324 ∧ ninthOrbit 10 start.val 76 5 = 1800 ∧
    ninthOrbit 100 start.val 8 1 = 324 ∧ ninthOrbit 100 start.val 76 5 = 1800 := by
  native_decide

end DecimalBlocks.InteriorCarryPhases
