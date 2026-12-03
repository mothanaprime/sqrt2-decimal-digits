import Mathlib.Tactic

namespace DecimalBlocks.RestartConflict

/-- At distance one or two, the integral wrap count is forced to vanish. -/
theorem nowrap (u v : ℝ) (k : ℤ) (b : ℝ) (hb : |b| ≤ 100)
    (hu : |u| < 1/101) (hv : |v| < 1/101)
    (h : b*u-v = (k : ℝ)) : k = 0 := by
  have hm := mul_le_mul hb hu.le (abs_nonneg u) (by norm_num : (0:ℝ) ≤ 100)
  rw [← abs_mul] at hm
  have hk : |(k : ℝ)| < 1 := by
    rw [← h]
    linarith [abs_sub (b*u) v]
  have h' : |k| < 1 := by exact_mod_cast hk
  rw [abs_lt] at h'
  omega

/-- A chain with no two consecutive misses transports the initial error. -/
theorem propagate (u : ℕ → ℝ) (hit : ℕ → Prop)
    (first : hit 0)
    (N : ℕ) (gap : ∀ i < N, hit i ∨ hit (i+1))
    (small : ∀ i, hit i → |u i| < 1/101)
    (wrap : ∀ i d, d = 1 ∨ d = 2 → ∃ k : ℤ, (10:ℝ)^d*u i-u (i+d) = k)
    (n : ℕ) (bound : n ≤ N) (last : hit n) : u n = 10^n*u 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨i,d,hd,hi,he⟩ : ∃ i d : ℕ, (d=1 ∨ d=2) ∧ hit i ∧ i+d=n := by
      by_cases one : n = 1
      · exact ⟨0,1,Or.inl rfl,first,by omega⟩
      rcases gap (n-2) (by omega) with a|a
      · exact ⟨n-2,2,Or.inr rfl,a,by omega⟩
      · exact ⟨n-2+1,1,Or.inl rfl,a,by omega⟩
    obtain ⟨k,hk⟩ := wrap i d hd
    rw [he] at hk
    have hb : |(10:ℝ)^d| ≤ 100 := by rcases hd with h|h <;> norm_num [h]
    have hz := nowrap _ _ _ _ hb (small i hi) (small n last) hk
    rw [hz, Int.cast_zero, ih i (by omega) (by omega) hi] at hk
    have hp : (10:ℝ)^n = 10^i * 10^d := by rw [← he, pow_add]
    rw [hp]
    linarith

/-- A match at or after the last repeated endpoint digit contradicts
the minimum distance needed to change the initial 7. -/
theorem exit_impossible (u : ℕ → ℝ) (hit : ℕ → Prop)
    (first : hit 0) (N : ℕ) (gap : ∀ i < N, hit i ∨ hit (i+1))
    (small : ∀ i, hit i → |u i| < 1/101)
    (wrap : ∀ i d, d = 1 ∨ d = 2 → ∃ k : ℤ, (10:ℝ)^d*u i-u (i+d) = k)
    (r : ℕ) (room : r < N) (far : 1/100 ≤ 10^r * |u 0|) : False := by
  have aux : ∀ n ≥ r, n ≤ N → hit n → False := by
    intro n hn hnN h
    have a := small n h
    rw [propagate u hit first N gap small wrap n hnN h, abs_mul,
        abs_of_pos (by positivity : (0:ℝ) < 10^n)] at a
    have b : (10:ℝ)^r ≤ 10^n := pow_le_pow_right₀ (by norm_num) hn
    linarith [mul_le_mul_of_nonneg_right b (abs_nonneg (u 0))]
  rcases gap r room with h|h
  · exact aux r le_rfl (by omega) h
  · exact aux (r+1) (by omega) (by omega) h

end DecimalBlocks.RestartConflict
