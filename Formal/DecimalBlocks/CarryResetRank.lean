import Mathlib

namespace DecimalBlocks.CarryResetRank

/-- Lift a filter identity modulo a prime to any of its powers. -/
theorem lift_filter {R : Type*} [CommRing R] (H J p A V : R) (h : ℕ)
    (eq : V = H*J + p*A) :
    ∃ B : R, V^h = H*B + p^h*A^h := by
  induction h with
  | zero => exact ⟨0, by simp⟩
  | succ h ih =>
    obtain ⟨B,hB⟩ := ih
    exact ⟨B*V + p^h*A^h*J, by rw [pow_succ, hB, eq, pow_succ, pow_succ]; ring⟩

/-- The Vandermonde lower and upper bounds separate a non-unit root. -/
theorem separation (p d : ℕ) (R : ℝ) (hd : 0 < d) (hp : 4*d^2 ≤ p)
    (hR : 0 ≤ R)
    (bound : (p:ℝ)^d ≤ (2*(d:ℝ))^d * R^(p*d*(2*d-1))) :
    2*(d:ℝ) ≤ R^(p*(2*d-1)) := by
  have hp' : (2*(d:ℝ))^2 ≤ p := by
    rw [mul_pow]
    exact_mod_cast hp
  have he : p*d*(2*d-1) = p*(2*d-1)*d := by ring
  rw [he, pow_mul R, ← mul_pow] at bound
  have h := le_trans (pow_le_pow_left₀ (by positivity) hp' d) bound
  have h' : (2*(d:ℝ))^2 ≤ 2*(d:ℝ)*R^(p*(2*d-1)) :=
    le_of_pow_le_pow_left₀ hd.ne' (by positivity) h
  rw [sq] at h'
  exact le_of_mul_le_mul_left h' (by positivity)

/-- The two finite moduli can use a common even period. -/
theorem crt_period (a b : ℤ) (h : 32 ∣ a-b) (h' : 25 ∣ a-b) :
    800 ∣ a-b := by omega

end DecimalBlocks.CarryResetRank
