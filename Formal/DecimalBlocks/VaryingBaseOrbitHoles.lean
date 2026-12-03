import Mathlib

namespace VaryingBaseOrbitHoles

/-- The one-step estimate for retracing the Weyl differences. -/
theorem backward_step {u v e t : ℝ} (ht : 0 ≤ t) (he : e ≤ t ^ 2)
    (hu : u ^ 2 ≤ 3 * e + 2 * v) (hv : v ≤ 4 * t ^ 2) : u ≤ 4 * t := by
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0 < u + 4 * t by linarith)
  nlinarith [sq_nonneg t]

/-- From the final linear sum back through an arbitrary finite number of differences. -/
theorem iterate_backward (n : ℕ) (u r : ℕ → ℝ) (e : ℝ)
    (hstart : u 0 ≤ 4 * r 0) (hpos : ∀ i ≤ n, 0 ≤ r i)
    (hsquare : ∀ i < n, r i = (r (i + 1)) ^ 2)
    (herror : ∀ i < n, e ≤ r i)
    (hstep : ∀ i < n, (u (i + 1)) ^ 2 ≤ 3 * e + 2 * u i) : u n ≤ 4 * r n := by
  have bound : ∀ i ≤ n, u i ≤ 4 * r i := by
    intro i
    induction i with
    | zero => exact fun _ => hstart
    | succ i ih =>
      intro h
      have hi : i < n := by omega
      have hsmall : e ≤ (r (i + 1)) ^ 2 := (herror i hi).trans_eq (hsquare i hi)
      have hprev : u i ≤ 4 * (r (i + 1)) ^ 2 := by
        simpa only [← hsquare i hi] using ih (by omega)
      exact backward_step (hpos _ h) hsmall (hstep _ hi) hprev
  exact bound n le_rfl

/-- Entrywise label error gives total variation error for the complete grid. -/
theorem label_total_variation (k m : ℕ) (p q : (Fin k → Fin m) → ℝ) (e : ℝ)
    (herr : ∀ a, |p a - q a| ≤ e) :
    (∑ a, |p a - q a|) / 2 ≤ (m : ℝ) ^ k * e / 2 := by
  calc
    (∑ a, |p a - q a|) / 2 ≤ (∑ _a : Fin k → Fin m, e) / 2 := by
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => herr a) (by norm_num)
    _ = (m : ℝ) ^ k * e / 2 := by simp

/-- Moving points in a metric space by at most δ increases a covering radius by at most δ. -/
theorem move_cover {X ι : Type*} [PseudoMetricSpace X] {a b : ι → X} {r δ : ℝ}
    (hmove : ∀ i, dist (a i) (b i) ≤ δ) (hcover : ∀ x : X, ∃ i, dist x (a i) ≤ r) :
    ∀ x : X, ∃ i, dist x (b i) ≤ r + δ := by
  intro x
  obtain ⟨i, hi⟩ := hcover x
  exact ⟨i, (dist_triangle _ (a i) _).trans (add_le_add hi (hmove i))⟩

end VaryingBaseOrbitHoles
