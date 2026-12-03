import Mathlib.Tactic

namespace DecimalBlocks.FirstSevenSuffix

/-- A factor from the Pell norm makes the normalized difference a unit
multiple of the normalized increment at 2 and 5. -/
theorem pell_difference (x y u v H : ℤ)
    (hhalf : 2*H = u+1) (hnorm : u^2-2*v^2=1) :
    H*(x*v+y*u-y) = v*(x*H+y*v) := by
  have aux : H*(u-1)=v^2 := by
    nlinarith [congrArg (fun z : ℤ => z*(u-1)) hhalf]
  linear_combination y*aux

/-- Cancelling the two units gives equality of all divisibility tests. -/
theorem preserve_divisibility {M H A B S : ℤ}
    (hH : IsCoprime M H) (hS : IsCoprime M S) (he : H*A=S*B) :
    M ∣ A ↔ M ∣ B := by
  constructor
  · intro h
    apply hS.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_of_dvd_right h _
  · intro h
    apply hH.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_of_dvd_right h _

/-- On the branch, the error in normalized size is exactly order T⁻². -/
theorem normalized_size (T y c : ℝ) (hT : 0 < T) (hy : 0 < y) :
    c*((T*y)-(T*y)⁻¹)/T = c*(y-y⁻¹/T^2) := by
  field_simp
  ring

end DecimalBlocks.FirstSevenSuffix
