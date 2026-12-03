import Mathlib.Tactic

namespace DecimalBlocks.TypicalPrefixOrder

/-- The two quarter targets cover every residue. The returned shift is
given before reduction, with the optional extra full turn explicit. -/
theorem quarters (n r : ℤ) (hn : 20 ≤ n) (hr : 0 ≤ r) (hl : r < n) :
    ∃ e s : ℤ, (e = n / 4 ∨ e = 3*n / 4) ∧
      n ≤ 5*s ∧ 5*s ≤ 4*n ∧ (r+s=e ∨ r+s=e+n) := by
  by_cases h : n ≤ 5*(n/4-r) ∧ 5*(n/4-r) ≤ 4*n
  · exact ⟨n/4,n/4-r,by omega⟩
  by_cases h' : n ≤ 5*(n/4-r+n) ∧ 5*(n/4-r+n) ≤ 4*n
  · exact ⟨n/4,n/4-r+n,by omega⟩
  by_cases h'' : n ≤ 5*(3*n/4-r) ∧ 5*(3*n/4-r) ≤ 4*n
  · exact ⟨3*n/4,3*n/4-r,by omega⟩
  exact ⟨3*n/4,3*n/4-r+n,by omega⟩

/-- The smooth part is absorbed by the shift, even for a signed binomial. -/
theorem clear (s q v a b H U : ℤ) (hu : s ∣ U)
    (hv : q ∣ v*(a*H-b)) : s*q ∣ v*U*(a*H-b) := by
  rw [show v*U*(a*H-b) = U*(v*(a*H-b)) by ring]
  exact mul_dvd_mul hu hv

/-- The multiplicity saving is enough even with variable mesh size.
The coefficients are scaled by 40J to avoid rounding. -/
theorem margin (d r J : ℕ) (hj : 1 ≤ J) (hr : r ≤ d)
    (hm : 2*r ≤ d+1) :
    (40*J+5)*r+40 ≤ 40*J*d+72 := by
  have h : d-r ≤ J*(d-r) := by simpa using Nat.mul_le_mul_right (d-r) hj
  have eq : J*(d-r)+J*r = J*d := by rw [← mul_add, Nat.sub_add_cancel hr]
  rw [add_mul, mul_assoc, mul_assoc 40 J d]
  omega

end DecimalBlocks.TypicalPrefixOrder
