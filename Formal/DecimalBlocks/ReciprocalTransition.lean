import Mathlib.Tactic

namespace DecimalBlocks.ReciprocalTransition

/-- Taylor polynomial written recursively so the last index is the degree. -/
noncomputable def approxInv (a x : ℝ) : ℕ → ℝ
  | 0 => 1/a
  | d+1 => 1/a + (a-x)/a * approxInv a x d

theorem exact_remainder (a x : ℝ) (ha : a ≠ 0) (hx : x ≠ 0) (d : ℕ) :
    1/x - approxInv a x d = ((a-x)/a)^(d+1)/x := by
  induction d with
  | zero =>
    simp only [approxInv, pow_one]
    field_simp
    ring_nf
    simp
  | succ d ih =>
    rw [approxInv, pow_succ _ (d+1)]
    calc
      _ = (a-x)/a * (1/x - approxInv a x d) := by field_simp; ring
      _ = _ := by rw [ih]; ring

/-- Exact residual at a translated denominator, before taking fractional parts. -/
theorem shadow (a t D z : ℝ) (ha : a^2 = 2) (ht : t ≠ 0) (hd : D ≠ 0) :
    z/D = z*a/t - z*D/(2*t^2) + z*(t*a-D)^2/(2*t^2*D) := by
  field_simp
  ring_nf
  rw [ha]
  ring

/-- One-bit probes use the same identity, with z = t^3/10. -/
theorem probe (a t D : ℝ) (ha : a^2 = 2) (hd : D ≠ 0) :
    t^3/(10*D) = t^2*a/10 - t*D/20 + t*(t*a-D)^2/(20*D) := by
  field_simp
  ring_nf
  rw [ha]
  ring

end DecimalBlocks.ReciprocalTransition
