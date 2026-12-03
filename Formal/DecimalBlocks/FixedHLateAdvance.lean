import Mathlib

namespace DecimalBlocks.FixedHLateAdvance

open scoped BigOperators

noncomputable def mean₃ (e : Fin 3 → ℝ) : ℝ := (e 0 + e 1 + e 2) / 3

noncomputable def centered (e : Fin 3 → ℝ) (i : Fin 3) : ℝ := (e i - mean₃ e) / 2

def peak₃ (e : Fin 3 → ℝ) : ℝ := max (e 0) (max (e 1) (e 2))

theorem center_zero (e : Fin 3 → ℝ) :
    centered e 0 + centered e 1 + centered e 2 = 0 := by
  unfold centered mean₃
  ring

/-- The archimedean row and the columns at the factors of the base
leave a net gain of κ times the lower endpoint of the ratio bin. -/
theorem exponent_budget (κ r p q : ℝ) (hs : p+q=1) :
    (-(1+2*κ)*r + 1 + (1+κ)*r) + (-p) + (-q) = -κ*r := by
  linear_combination -hs

theorem peak_centered (e : Fin 3 → ℝ) :
    peak₃ (centered e) = (peak₃ e - mean₃ e) / 2 := by
  unfold peak₃ centered
  rcases le_total (e 1) (e 2) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith : (e 1 - mean₃ e)/2 ≤ (e 2 - mean₃ e)/2)]
    rcases le_total (e 0) (e 2) with g | g
    · rw [max_eq_right g, max_eq_right (by linarith : (e 0 - mean₃ e)/2 ≤ (e 2 - mean₃ e)/2)]
    · rw [max_eq_left g, max_eq_left (by linarith : (e 2 - mean₃ e)/2 ≤ (e 0 - mean₃ e)/2)]
  · rw [max_eq_left h, max_eq_left (by linarith : (e 2 - mean₃ e)/2 ≤ (e 1 - mean₃ e)/2)]
    rcases le_total (e 0) (e 1) with g | g
    · rw [max_eq_right g, max_eq_right (by linarith : (e 0 - mean₃ e)/2 ≤ (e 1 - mean₃ e)/2)]
    · rw [max_eq_left g, max_eq_left (by linarith : (e 1 - mean₃ e)/2 ≤ (e 0 - mean₃ e)/2)]

/-- Finite-place accounting for log twisted height. Here t is log X,
so the height parameter has logarithm 2*t. Raw exponents already include
the normalized local degree. -/
theorem twisted_log_bound {V : Type*} [Fintype V] (e a : V → Fin 3 → ℝ)
    (t gain : ℝ) (localBound : ∀ v i, a v i ≤ t * e v i)
    (budget : ∑ v, mean₃ (e v) = -gain/3) :
    (∑ v, peak₃ (fun i ↦ a v i - (2*t)*centered (e v) i)) ≤ -(2*t)*(gain/6) := by
  calc
    _ ≤ ∑ v, t*mean₃ (e v) := by
      apply Finset.sum_le_sum
      intro v _
      have each (i : Fin 3) : a v i - (2*t)*centered (e v) i ≤ t*mean₃ (e v) := by
        unfold centered
        linarith only [localBound v i]
      exact max_le (each 0) (max_le (each 1) (each 2))
    _ = _ := by rw [← Finset.mul_sum, budget]; ring

/-- One interval of multiplicative width at most 2^w meets at most w+1
half-open dyadic shells, including boundary cases. -/
theorem interval_shell_count (S : Finset ℕ) (w : ℕ) (a b : ℝ)
    (ratio : b ≤ (2:ℝ)^w*a)
    (meets : ∀ i ∈ S, (2:ℝ)^i ≤ b ∧ a < (2:ℝ)^(i+1)) :
    S.card ≤ w+1 := by
  by_cases ne : S.Nonempty
  · let k := S.min' ne
    have hk : k ∈ S := Finset.min'_mem S ne
    have bound : S ⊆ Finset.Ico k (w + (k+1)) := by
      intro i hi
      refine Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hi, ?_⟩
      have hpow : (2:ℝ)^i < (2:ℝ)^(w+(k+1)) := by
        rw [pow_add]
        exact lt_of_le_of_lt ((meets i hi).1.trans ratio)
          (mul_lt_mul_of_pos_left (meets k hk).2 (by positivity))
      by_contra! bad
      exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) bad)) hpow
    have := Finset.card_le_card bound
    rw [Nat.card_Ico] at this
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/-- Finite form of the counting step after the quantitative subspace
theorem supplies its height intervals. -/
theorem interval_cover_count (S : Finset ℕ) (k w : ℕ) (a b : Fin k → ℝ)
    (width : ∀ j, b j ≤ (2:ℝ)^w*a j)
    (cover : ∀ i ∈ S, ∃ j, (2:ℝ)^i ≤ b j ∧ a j < (2:ℝ)^(i+1)) :
    S.card ≤ k*(w+1) := by
  classical
  let part := fun j : Fin k ↦ S.filter (fun i ↦ (2:ℝ)^i ≤ b j ∧ a j < (2:ℝ)^(i+1))
  have contained : S ⊆ Finset.univ.biUnion part := by
    intro i hi
    obtain ⟨j, h⟩ := cover i hi
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hi,h⟩⟩
  have count (j : Fin k) : (part j).card ≤ w+1 := by
    apply interval_shell_count _ w (a j) (b j) (width j)
    exact fun _ hi ↦ (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card contained).trans (by
    simpa using Finset.card_biUnion_le_card_mul Finset.univ part (w+1) (fun j _ ↦ count j))

/-- Summing the square of the inverse bin endpoints only costs one
additional factor of G when the bin ratio is 1+1/(4G). -/
theorem geometric_bin_cost (G ρ : ℝ) (n : ℕ) (hG : 0 < G)
    (hρ : 1 ≤ ρ) (ratio : 4*G*(ρ-1)=1) :
    (∑ i ∈ Finset.range n, (ρ^2)^i) ≤ (2*G)*(ρ^2)^n := by
  let total := ∑ i ∈ Finset.range n, (ρ^2)^i
  have total0 : 0 ≤ total := by dsimp [total]; positivity
  have step : (2*G)*(ρ^2-1) = (ρ+1)/2 := by
    linear_combination ((ρ+1)/2)*ratio
  have gap : 0 ≤ (2*G)*(ρ^2-1)-1 := by linarith
  have eq : total*(ρ^2-1)=(ρ^2)^n-1 := geom_sum_mul (ρ^2) n
  change total ≤ _
  nlinarith only [mul_nonneg total0 gap, congrArg (fun x : ℝ ↦ (2*G)*x) eq, hG.le]

/-- A common archimedean cap for the full family of ratios r=h/I.
The finite-place caps are t_p/6, whose sum is 1/6. -/
theorem common_arch_cap (r g : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1/2) :
    let e : Fin 3 → ℝ := ![-(1+g)*r, 1, r]
    peak₃ (centered e) ≤ 5/12 := by
  dsimp only
  rw [peak_centered]
  unfold peak₃ mean₃
  change (max (-(1+g)*r) (max 1 r) - (-(1+g)*r+1+r)/3)/2 ≤ 5/12
  rw [max_eq_left hr', max_eq_right (by nlinarith [mul_nonneg hg hr] : -(1+g)*r ≤ 1)]
  nlinarith [mul_le_mul_of_nonneg_right hg' hr]

theorem common_finite_cap (t : ℝ) (ht : 0 ≤ t) :
    let e : Fin 3 → ℝ := ![0, -t, 0]
    peak₃ (centered e) = t/6 := by
  dsimp only
  rw [peak_centered]
  unfold peak₃ mean₃
  change (max 0 (max (-t) 0) - (0+(-t)+0)/3)/2 = t/6
  rw [max_eq_right (neg_nonpos.mpr ht), max_self]
  ring

end DecimalBlocks.FixedHLateAdvance
