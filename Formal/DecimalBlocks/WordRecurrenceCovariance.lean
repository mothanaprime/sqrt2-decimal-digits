import Mathlib.Tactic

namespace DecimalBlocks.WordRecurrenceCovariance

open Filter Finset
open scoped Topology

/-- Normalized length of the intersection of [0,e] with [a+e-z,b-z]. -/
noncomputable def kernel (a b e z : ℝ) : ℝ :=
  max 0 (min e (b-z) - max 0 (a+e-z)) / e

theorem kernel_nonneg {a b e z : ℝ} (he : 0 < e) : 0 ≤ kernel a b e z :=
  div_nonneg (le_max_left ..) he.le

theorem kernel_le_one {a b e z : ℝ} (he : 0 < e) : kernel a b e z ≤ 1 := by
  unfold kernel
  apply (div_le_iff₀ he).2
  rw [one_mul, max_le_iff]
  exact ⟨he.le, by linarith [min_le_left e (b-z), le_max_left 0 (a+e-z)]⟩

theorem kernel_pos_iff {a b e z : ℝ} (he : 0 < e) (width : a+e < b) :
    0 < kernel a b e z ↔ a < z ∧ z < b := by
  simp only [kernel, div_pos_iff_of_pos_right he, lt_max_iff, lt_self_iff_false,
    false_or, sub_pos, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨_, h₁⟩, h₂, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨he, by linarith⟩, by linarith, by linarith⟩

theorem kernel_plateau {a b e z : ℝ} (he : 0 < e) (left : a+e ≤ z)
    (right : z ≤ b-e) : kernel a b e z = 1 := by
  unfold kernel
  rw [min_eq_left (by linarith), max_eq_left (by linarith : a+e-z ≤ 0),
    sub_zero, max_eq_right he.le, div_self he.ne']

/-- Any finite family of true visits eventually contributes full mass. -/
theorem finite_visits_eventually_counted (a b : ℝ) (z e : ℕ → ℝ)
    (he : ∀ n, 0 < e n) (lim : Tendsto e atTop (𝓝 0))
    (S : Finset ℕ) (visits : ∀ i ∈ S, a < z i ∧ z i < b) :
    ∀ᶠ N in atTop, (S.card : ℝ) ≤ ∑ i ∈ range N, kernel a b (e N) (z i) := by
  classical
  have all : ∀ᶠ N in atTop, ∀ i ∈ S, i < N ∧ kernel a b (e N) (z i) = 1 := by
    apply (S.eventually_all).2
    intro i hi
    obtain ⟨hl, hr⟩ := visits i hi
    filter_upwards [eventually_gt_atTop i, lim.eventually_lt_const (sub_pos.mpr hl),
      lim.eventually_lt_const (sub_pos.mpr hr)] with N hn h₁ h₂
    exact ⟨hn, kernel_plateau (he N) (by linarith) (by linarith)⟩
  filter_upwards [all] with N hN
  have sub : S ⊆ range N := fun i hi => mem_range.mpr (hN i hi).1
  calc
    (S.card : ℝ) = ∑ _i ∈ S, (1:ℝ) := by simp
    _ = ∑ i ∈ S, kernel a b (e N) (z i) :=
      sum_congr rfl (fun i hi => (hN i hi).2.symm)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => kernel_nonneg (he N))

end DecimalBlocks.WordRecurrenceCovariance
