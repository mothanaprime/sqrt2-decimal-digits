import Mathlib.Tactic

namespace DecimalBlocks.WeakTenfoldSpread

open Finset

/-- The high fibres of sums at most `2m` contain at most `a/2` disjoint
pairs each. This solves the resulting quadratic inequality for `a`. -/
theorem fibre_envelope {a e m : ℝ} (he : 0 ≤ e) (hm : 0 ≤ m)
    (h : a * (a - 1) ≤ 36 * m + e * a) : a ≤ e + 1 + 6 * Real.sqrt m := by
  by_contra! hn
  have ht := Real.sqrt_nonneg m
  have hs := Real.sq_sqrt hm
  have h₁ : 0 < a - (e + 1) - 6 * Real.sqrt m := by linarith
  have h₂ : 0 < a := by linarith
  have h₃ := mul_pos h₁ h₂
  have h₄ := mul_nonneg (show 0 ≤ a - 6 * Real.sqrt m by linarith) ht
  nlinarith

private theorem geometric_sum (n : ℕ) :
    ∑ i ∈ range n, (3/4 : ℝ)^i = 4 * (1 - (3/4 : ℝ)^n) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

/-- A dyadic energy budget can cover scale `k` only if a previous shell
has sufficiently many centres, depending exponentially on its distance. -/
theorem geometric_capture (e : ℕ → ℝ) {k : ℕ} {c : ℝ} (hc : 0 < c)
    (h : c ≤ ∑ i ∈ range (k+1), (1/2 : ℝ)^i * e (k-i)) :
    ∃ i < k+1, c/8 ≤ (2/3 : ℝ)^i * e (k-i) := by
  by_contra! hsmall
  have hsum : (∑ i ∈ range (k+1), (1/2 : ℝ)^i * e (k-i)) ≤
      ∑ i ∈ range (k+1), (3/4 : ℝ)^i * (c/8) := by
    apply sum_le_sum
    intro i hi
    have hsplit : (1/2 : ℝ)^i = (3/4 : ℝ)^i * (2/3 : ℝ)^i := by
      rw [← mul_pow]; norm_num
    rw [hsplit, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsmall i (mem_range.mp hi)).le (by positivity)
  rw [← sum_mul, geometric_sum] at hsum
  have hnonneg : 0 ≤ (3/4 : ℝ)^(k+1) * c := by positivity
  nlinarith

/-- Each high sum contributes only bounded normalized energy after the
low scales are combined. -/
theorem normalized_energy {α : Type*} (H : Finset α) (u v : α → ℝ) (C : ℝ)
    (hv : ∀ m ∈ H, 0 < v m) (hu : ∀ m ∈ H, (u m)^2 ≤ C * v m) :
    ∑ m ∈ H, (u m)^2 / v m ≤ H.card * C := by
  calc
    _ ≤ ∑ _m ∈ H, C := sum_le_sum fun m hm =>
      (div_le_iff₀ (hv m hm)).2 (hu m hm)
    _ = _ := by simp

end DecimalBlocks.WeakTenfoldSpread
