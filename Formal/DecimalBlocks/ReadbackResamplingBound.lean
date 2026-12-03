import Mathlib.Tactic

/-! The triangular reward on the signed representatives of the circle of
length 20. Its support is [w-2,w]. The bound is charged between visits
to this interval, and the orbit of -80/99 attains it. -/

namespace DecimalBlocks.ReadbackResamplingBound

def tent (w s : ℝ) : ℝ := max 0 (1 - |s + (1 - w)|)

noncomputable def potential (s : ℝ) : ℝ := s / 99 + max 0 (-s - 13/10) / 8

noncomputable def mean (w : ℝ) : ℝ := 59/99 - w/2

theorem sqrt_two_parameter :
    (2828/10000 : ℝ) ≤ Real.sqrt 2 / 5 ∧ Real.sqrt 2 / 5 ≤ 2829/10000 := by
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2:ℝ)
  constructor <;> nlinarith

private theorem support_value {s w : ℝ} (hs : s ∈ Set.Icc (w-2) w) :
    tent w s = 1 - |s + (1-w)| := by
  have ha : |s + (1-w)| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact max_eq_right (by linarith)

private theorem potential_bounds {s w : ℝ}
    (hwlo : 2828/10000 ≤ w) (hwhi : w ≤ 2829/10000)
    (hs : s ∈ Set.Icc (w-2) w) :
    -(1/25 : ℝ) ≤ potential s ∧ potential s ≤ 1/20 := by
  unfold potential
  rcases le_total (0:ℝ) (-s-13/10) with h | h
  · rw [max_eq_right h]
    constructor <;> linarith [hs.1, hs.2]
  · rw [max_eq_left h]
    constructor <;> linarith [hs.1, hs.2]

private theorem one_step {s t w : ℝ} (j : ℤ)
    (hwlo : 2828/10000 ≤ w) (hwhi : w ≤ 2829/10000)
    (hs : s ∈ Set.Icc (w-2) w) (ht : t ∈ Set.Icc (w-2) w)
    (hmap : 10*s = 20*(j:ℝ)+t) :
    tent w s ≤ mean w + potential t - potential s := by
  have hjlo : (-1:ℝ) < (j:ℝ) := by linarith [hs.1, ht.2]
  have hjhi : (j:ℝ) < 1 := by linarith [hs.2, ht.1]
  have lo : (-1:ℤ) < j := by exact_mod_cast hjlo
  have hi : j < 1 := by exact_mod_cast hjhi
  have hj : j = 0 := by omega
  rw [hj] at hmap
  push_cast at hmap
  rw [support_value hs, abs_of_nonneg (by linarith [ht.1] : 0 ≤ s+(1-w))]
  unfold mean potential
  rw [max_eq_left (by linarith [ht.1] : -s-13/10 ≤ 0)]
  linarith [le_max_left (0:ℝ) (-t-13/10), le_max_right (0:ℝ) (-t-13/10)]

private theorem two_steps {s t w : ℝ} (j : ℤ)
    (hwlo : 2828/10000 ≤ w) (hwhi : w ≤ 2829/10000)
    (hs : s ∈ Set.Icc (w-2) w) (ht : t ∈ Set.Icc (w-2) w)
    (hmap : 100*s = 20*(j:ℝ)+t) :
    tent w s ≤ 2*mean w + potential t - potential s := by
  rw [support_value hs]
  by_cases hlow : s < -13/10
  · rw [abs_of_nonpos (by linarith : s+(1-w) ≤ 0)]
    unfold mean
    linarith [(potential_bounds hwlo hwhi hs).2, (potential_bounds hwlo hwhi ht).1]
  · unfold mean potential
    rw [max_eq_left (by linarith : -s-13/10 ≤ 0)]
    by_cases hj : j ≤ -4
    · have hj' : (j:ℝ) ≤ -4 := by exact_mod_cast hj
      rw [abs_of_nonpos (by linarith [ht.2] : s+(1-w) ≤ 0)]
      linarith [le_max_left (0:ℝ) (-t-13/10)]
    · have hj' : (-3:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show -3 ≤ j by omega)
      rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ s+(1-w))]
      linarith [le_max_left (0:ℝ) (-t-13/10), le_max_right (0:ℝ) (-t-13/10)]

/-- Consecutive visits separated by any positive number of steps. The estimate
also holds for nonconsecutive visits, since only the initial reward is charged. -/
theorem return_bound {s t w : ℝ} {l : ℕ} (j : ℤ)
    (hwlo : 2828/10000 ≤ w) (hwhi : w ≤ 2829/10000)
    (hs : s ∈ Set.Icc (w-2) w) (ht : t ∈ Set.Icc (w-2) w)
    (hl : 0 < l) (hmap : (10:ℝ)^l*s = 20*(j:ℝ)+t) :
    tent w s ≤ (l:ℝ)*mean w + potential t - potential s := by
  by_cases h1 : l = 1
  · subst l
    simpa using one_step j hwlo hwhi hs ht (by simpa using hmap)
  by_cases h2 : l = 2
  · subst l
    norm_num at hmap ⊢
    exact two_steps j hwlo hwhi hs ht hmap
  have h3 : (3:ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l by omega)
  have hc : 0 ≤ mean w := by unfold mean; linarith
  have hr : tent w s ≤ 1 := by
    rw [support_value hs]
    linarith [abs_nonneg (s+(1-w))]
  have hmul := mul_le_mul_of_nonneg_right h3 hc
  unfold mean at hmul ⊢
  linarith [(potential_bounds hwlo hwhi hs).2, (potential_bounds hwlo hwhi ht).1]

/-- Summing a sequence of charged returns leaves only its endpoint potentials. -/
theorem sum_returns (s : ℕ → ℝ) (l : ℕ → ℕ) (w : ℝ) (n : ℕ)
    (hstep : ∀ i < n, tent w (s i) ≤ (l i:ℝ)*mean w + potential (s (i+1)) - potential (s i)) :
    ∑ i ∈ Finset.range n, tent w (s i) ≤
      (∑ i ∈ Finset.range n, (l i:ℝ))*mean w + potential (s n) - potential (s 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun i hi => hstep i (by omega))
    have hlast := hstep n (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul]
    linarith

theorem extremal_cycle {w : ℝ}
    (hwlo : 2828/10000 ≤ w) (hwhi : w ≤ 2829/10000) :
    10*(-80/99:ℝ) = -800/99 ∧
    10*(-800/99:ℝ) = -80 + (-80/99) ∧
    tent w (-80/99) + tent w (-800/99) = 2*mean w := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  unfold tent mean
  rw [abs_of_nonpos (by linarith : (-80/99:ℝ)+(1-w) ≤ 0),
      abs_of_nonpos (by linarith : (-800/99:ℝ)+(1-w) ≤ 0)]
  rw [max_eq_right (by linarith : 0 ≤ 1- -((-80/99:ℝ)+(1-w))),
      max_eq_left (by linarith : 1- -((-800/99:ℝ)+(1-w)) ≤ 0)]
  ring

end DecimalBlocks.ReadbackResamplingBound
