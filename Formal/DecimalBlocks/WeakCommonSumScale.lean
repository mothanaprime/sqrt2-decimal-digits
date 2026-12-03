import Mathlib.Tactic

namespace DecimalBlocks.WeakCommonSumScale

/-- Periodic stretches with successive right endpoints `f` obey the
quadratic approximation recurrence. This bounds the prefix length after
only `r` stretches, without any uniformity assumption on the stretch lengths. -/
theorem periodic_stretch_bound (f : ℕ → ℕ) (b r : ℕ) (start : f 0 = 0)
    (step : ∀ i < r, f (i+1) ≤ 2*f i + b) : f r + b ≤ 2^r*b := by
  have claim (i : ℕ) (hi : i ≤ r) : f i + b ≤ 2^i*b := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have hs := step i (by omega)
      have hp := ih (by omega)
      calc
        f (i+1) + b ≤ 2 * (f i + b) := by omega
        _ ≤ 2 * (2^i * b) := Nat.mul_le_mul_left _ hp
        _ = 2^(i+1) * b := by rw [pow_succ]; ring
  exact claim r le_rfl

/-- For sums before a cutoff `L` we keep the full trivial quadratic
pair budget. Later, the `e` common centres are the only high fibres. -/
theorem trimmed_envelope {a e L v : ℝ} (he : 0 ≤ e) (hL : 0 ≤ L) (hv : 0 ≤ v)
    (budget : a * (a-1) ≤ 2 * L^2 + 4*v + e*a) :
    a ≤ e + 1 + 2*L + 2*Real.sqrt v := by
  by_contra! hn
  have ht := Real.sqrt_nonneg v
  have hs := Real.sq_sqrt hv
  have h₁ : 0 < a - (e+1) - 2*L - 2*Real.sqrt v := by linarith
  have h₂ : 0 < a := by linarith
  have h₃ := mul_pos h₁ h₂
  have h₄ := mul_nonneg (show 0 ≤ a - 2*L by linarith) hL
  have h₅ := mul_nonneg (show 0 ≤ a - 2*Real.sqrt v by linarith) ht
  nlinarith [sq_nonneg L]

end DecimalBlocks.WeakCommonSumScale
