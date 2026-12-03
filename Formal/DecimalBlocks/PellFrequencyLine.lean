import DecimalBlocks.SpecificSquareTargets
import Mathlib.Tactic

namespace DecimalBlocks.PellFrequencyLine

/-- Eliminating a numerator uses only integer determinants and polarizations. -/
theorem eliminate (P Q p q : ℤ) :
    (P*q-p*Q)*P = (P^2-2*Q^2)*q-(P*p-2*Q*q)*Q := by ring

/-- Both embeddings of the same sparse combination recover the two conjugate errors. -/
theorem eliminate_pair (P Q p q d r : ℝ) :
    ((P^2-2*Q^2)*(d*q) - ((P*p-2*Q*q)+(P*q-p*Q)*r)*(d*Q))
      = d*(P*q-p*Q)*(P-Q*r) := by ring

/-- A nonzero prefix at exponent e has a norm multiple of B^(2e). -/
theorem prefix_product (B e : ℕ) (a b : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) :
    (B : ℝ)^(2*e) ≤
      |(B : ℝ)^e*((a : ℝ)+(b : ℝ)*√2)| * |(B : ℝ)^e*((a : ℝ)-(b : ℝ)*√2)| := by
  have hnorm := DecimalBlocks.SpecificSquareTargets.norm_at_least_one a b hn
  have hreal : (1 : ℝ) ≤ |(a : ℝ)^2-2*(b : ℝ)^2| := by exact_mod_cast hnorm
  have hs : √(2:ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  rw [← abs_mul, show ((B:ℝ)^e*((a:ℝ)+(b:ℝ)*√2))*((B:ℝ)^e*((a:ℝ)-(b:ℝ)*√2))
        = (B:ℝ)^(2*e)*((a:ℝ)^2-2*(b:ℝ)^2) by
          rw [two_mul, pow_add]
          linear_combination -((B:ℝ)^e)^2*(b:ℝ)^2*hs]
  rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (B:ℝ)^(2*e) by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hreal (show (0:ℝ) ≤ (B:ℝ)^(2*e) by positivity)]

/-- Starting after the last vanishing prefix leaves the total and all later partial sums unchanged. -/
theorem drop_zero_prefix {z : ℕ → ℝ} {j s : ℕ} (hj : j ≤ s)
    (hz : ∑ i ∈ Finset.range j, z i = 0) :
    ∑ i ∈ Finset.range (s-j), z (j+i) = ∑ i ∈ Finset.range s, z i := by
  have h := Finset.sum_range_add z j (s-j)
  rw [Nat.add_sub_of_le hj, hz, zero_add] at h
  exact h.symm

/-- Doubling the covered exponent span at each nonzero prefix. -/
theorem doubled_span (span : ℕ → ℝ) (H : ℝ) (s : ℕ)
    (hzero : span 0 = 0) (hstep : ∀ i < s, span (i+1) ≤ 2 * span i + H) :
    span s ≤ (2^s-1)*H := by
  induction s with
  | zero => simp [hzero]
  | succ n ih =>
    have h₁ := ih (fun i hi => hstep i (by omega))
    have h₂ := hstep n (by omega)
    rw [pow_succ]
    linarith

end DecimalBlocks.PellFrequencyLine
