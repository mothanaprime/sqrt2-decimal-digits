import Mathlib.Tactic

namespace DecimalBlocks.QuadraticPositionMasks

def value (a c d t : ℤ) : ℤ := a * t^2 + c * t + d
def discr (a c d : ℤ) : ℤ := c^2 - 4 * a * d

theorem pair_identity (a c d t a' c' d' t' : ℤ) :
    4*a*a'*(value a c d t + value a' c' d' t') + a' * discr a c d
      + a * discr a' c' d' = a' * (2*a*t+c)^2 + a*(2*a'*t'+c')^2 := by
  unfold value discr
  ring

theorem split_product (a b e u v : ℤ) (he : e^2 = -a*b) :
    b*(b*u^2 + a*v^2) = (b*u-e*v)*(b*u+e*v) := by
  linear_combination (v^2) * he

/-- Over a residue field, a nonsquare discriminant excludes a nonzero
isotropic vector. Applied mod p this supplies the premise used below. -/
theorem nonsquare_zero {F : Type*} [Field F] (a b u v : F) (hb : b ≠ 0)
    (hn : ∀ w : F, w ^ 2 ≠ -a*b) (hz : b*u^2 + a*v^2 = 0) :
    u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · rw [hv] at hz
    have hu : b*u^2 = 0 := by simpa using hz
    exact ⟨pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ((mul_eq_zero.mp hu).resolve_left hb), hv⟩
  · exfalso
    apply hn (b*u/v)
    field_simp [hv]
    linear_combination b * hz

/-- This does not assume positivity of either coefficient. -/
theorem inert_square_divisibility (p a b u v : ℤ)
    (anisotropic : p ∣ b*u^2+a*v^2 → p ∣ u ∧ p ∣ v)
    (h : p ∣ b*u^2+a*v^2) : p^2 ∣ b*u^2+a*v^2 := by
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := anisotropic h
  exact ⟨b*r^2+a*s^2, by rw [hr, hs]; ring⟩

/-- The digit theorem supplies the mass; the two quadratic images supply
the internal estimate. Here x is the square root of the prefix length. -/
theorem outside_count {x c K e inside : ℝ}
    (hx : 0 < x) (hK : 0 ≤ K) (he : 0 ≤ e)
    (hm : c*x^2 ≤ inside + 2*K*x*e + e^2)
    (hi : inside ≤ c*x^2/2) :
    min 1 (c/(2*(2*K+1))) * x ≤ e := by
  by_cases h : x ≤ e
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le).trans
      (by simpa using h : (1:ℝ)*x ≤ e)
  · have hel : e ≤ x := (lt_of_not_ge h).le
    have hb : c*x^2 ≤ 2*(2*K+1)*x*e := by
      nlinarith [mul_nonneg he (sub_nonneg.mpr hel)]
    have hv : c*x ≤ 2*(2*K+1)*e := by
      apply (mul_le_mul_right hx).mp
      nlinarith
    have hp : 0 < 2*(2*K+1) := by linarith
    calc
      min 1 (c/(2*(2*K+1))) * x ≤ c/(2*(2*K+1))*x :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le
      _ = (c*x)/(2*(2*K+1)) := by ring
      _ ≤ e := (div_le_iff₀ hp).mpr (by linarith)

end DecimalBlocks.QuadraticPositionMasks
