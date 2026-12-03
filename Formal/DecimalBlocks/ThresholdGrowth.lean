import DecimalBlocks.UniformLower
import DecimalBlocks.SharpUpper
import DecimalBlocks.Growth

namespace DecimalBlocks

open Filter
open scoped Topology

/-- The smallest uniform multiplier bound for a decimal word of fixed length. -/
noncomputable def wordThreshold {k : ℕ} (w : Fin (10^k)) : ℕ := by
  classical
  exact Nat.find (UniformExistence.exists_uniform_bound k w.val w.isLt)

theorem wordThreshold_isLeast {k : ℕ} (w : Fin (10^k)) :
    IsLeast {M : ℕ | UniformBlockBound 10 k (w.val : ℤ) M} (wordThreshold w) := by
  classical
  exact ⟨Nat.find_spec (UniformExistence.exists_uniform_bound k w.val w.isLt),
    fun _ h => Nat.find_min' _ h⟩

theorem threshold_bounds {k : ℕ} (hk : 0<k) (w : Fin (10^k)) :
    10^k/(6*k) < wordThreshold w ∧ wordThreshold w ≤ 11*10^k-1 := by
  refine ⟨uniform_word_lower k w.val _ hk (wordThreshold_isLeast w).1,?_⟩
  exact (wordThreshold_isLeast w).2 (uniformBlockBound_eleven k w.val w.isLt)

/-- The word can change arbitrarily with its length, including leading zeros. -/
theorem wordThreshold_root_limit (w : (k : ℕ) → Fin (10^k)) :
    Tendsto (fun k : ℕ => (wordThreshold (w k) : ℝ)^(1/(k : ℝ))) atTop (𝓝 10) := by
  apply root_growth_of_nat_bounds (fun k => wordThreshold (w k)) (b:=10) (A:=6) (C:=11)
    (by decide) (by decide) (by decide)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact (threshold_bounds hk (w k)).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact (threshold_bounds hk (w k)).2.trans (Nat.sub_le _ _)

end DecimalBlocks
