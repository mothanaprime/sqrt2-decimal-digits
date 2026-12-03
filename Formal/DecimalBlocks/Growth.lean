import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace DecimalBlocks

open Filter
open scoped Topology

/-- A constant times b^k above and a strict, naturally divided b^k/(A k)
below determine the logarithmic growth rate. All bounds are only eventual. -/
theorem log_growth_of_nat_bounds (H : ℕ → ℕ) {b A C : ℕ}
    (hb : 0 < b) (hA : 0 < A) (hC : 0 < C)
    (lower : ∀ᶠ k in atTop, b^k/(A*k) < H k)
    (upper : ∀ᶠ k in atTop, H k ≤ C*b^k) :
    Tendsto (fun k : ℕ => Real.log (H k) / (k : ℝ)) atTop (𝓝 (Real.log b)) := by
  have natTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logk : Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp natTop
  have constk (r : ℝ) : Tendsto (fun k : ℕ => r/(k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop natTop
  have left : Tendsto (fun k : ℕ => Real.log b - Real.log A/(k : ℝ) -
      Real.log (k : ℝ)/(k : ℝ)) atTop (𝓝 (Real.log b)) := by
    simpa using (tendsto_const_nhds.sub (constk (Real.log A))).sub logk
  have right : Tendsto (fun k : ℕ => Real.log b + Real.log C/(k : ℝ)) atTop
      (𝓝 (Real.log b)) := by
    simpa using tendsto_const_nhds.add (constk (Real.log C))
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' left right
  · filter_upwards [lower, eventually_gt_atTop (0 : ℕ)] with k h hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hp : 0 < H k := (Nat.zero_le _).trans_lt h
    have hp' : (0 : ℝ) < H k := by exact_mod_cast hp
    have hh : (b : ℝ)^k ≤ (H k : ℝ) * (A * (k : ℝ)) := by
      exact_mod_cast ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hA hk)).mp h).le
    have hh' := Real.log_le_log (pow_pos hb' k) hh
    rw [Real.log_pow, Real.log_mul hp'.ne' (mul_pos hA' hk').ne',
      Real.log_mul hA'.ne' hk'.ne'] at hh'
    field_simp [hk'.ne']
    apply div_le_div_of_nonneg_right _ hk'.le
    linarith only [hh']
  · filter_upwards [lower, upper, eventually_gt_atTop (0 : ℕ)] with k hlo hhi hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hp : 0 < H k := (Nat.zero_le _).trans_lt hlo
    have hp' : (0 : ℝ) < H k := by exact_mod_cast hp
    have hh : (H k : ℝ) ≤ (C : ℝ)*(b : ℝ)^k := by exact_mod_cast hhi
    have hh' := Real.log_le_log hp' hh
    rw [Real.log_mul hC'.ne' (pow_pos hb' k).ne', Real.log_pow] at hh'
    field_simp [hk'.ne']
    apply div_le_div_of_nonneg_right _ hk'.le
    linarith only [hh']

/-- The corresponding kth-root limit follows by continuity of exp. -/
theorem root_growth_of_nat_bounds (H : ℕ → ℕ) {b A C : ℕ}
    (hb : 0 < b) (hA : 0 < A) (hC : 0 < C)
    (lower : ∀ᶠ k in atTop, b^k/(A*k) < H k)
    (upper : ∀ᶠ k in atTop, H k ≤ C*b^k) :
    Tendsto (fun k : ℕ => (H k : ℝ)^(1/(k : ℝ))) atTop (𝓝 (b : ℝ)) := by
  have h := (Real.continuous_exp.tendsto (Real.log b)).comp
    (log_growth_of_nat_bounds H hb hA hC lower upper)
  rw [Real.exp_log (by exact_mod_cast hb)] at h
  apply h.congr'
  filter_upwards [lower] with k hk
  have hp : 0 < H k := (Nat.zero_le _).trans_lt hk
  have hp' : (0 : ℝ) < H k := by exact_mod_cast hp
  simp [Function.comp_def, Real.rpow_def_of_pos hp',div_eq_mul_inv]

end DecimalBlocks
