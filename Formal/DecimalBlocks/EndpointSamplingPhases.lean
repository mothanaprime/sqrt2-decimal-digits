import Mathlib

namespace DecimalBlocks.EndpointSamplingPhases

open scoped BigOperators

/-- The mass of each of the four ordered binary pairs from the two means
and their correlation, on a finite weighted probability space. -/
theorem sign_pair_mass {ι : Type*} [Fintype ι] (w s t : ι → ℝ)
    (hw : ∑ i, w i = 1)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (ht : ∀ i, t i = 1 ∨ t i = -1)
    {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    4 * (∑ i, if s i = a ∧ t i = b then w i else 0) =
      1 + a * (∑ i, w i * s i) + b * (∑ i, w i * t i) +
        a*b * (∑ i, w i * s i * t i) := by
  calc
    _ = ∑ i, (w i + a*(w i*s i) + b*(w i*t i) + a*b*(w i*s i*t i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        rcases hs i with h | h <;> rcases ht i with k | k <;> norm_num [h, k] <;> ring
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw]

/-- A measure-preserving sign reversal balances the two endpoint symbols. -/
theorem balanced_mean {ι : Type*} [Fintype ι] (w s : ι → ℝ) (rev : Equiv.Perm ι)
    (hw : ∀ i, w (rev i) = w i) (hs : ∀ i, s (rev i) = -s i) :
    ∑ i, w i*s i = 0 := by
  have h := Equiv.sum_comp rev (fun i => w i*s i)
  simp only [hw, hs, mul_neg, Finset.sum_neg_distrib] at h
  linarith only [h]

/-- Finite cyclic sampling is recovered by taking the permutations to be shifts.
Every ordered pair mass then equals (1 + ab H)/4. -/
theorem balanced_shift_pair_mass {ι : Type*} [Fintype ι] (w s : ι → ℝ)
    (rev shift : Equiv.Perm ι) (hw : ∑ i, w i = 1)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hwrev : ∀ i, w (rev i) = w i) (hrev : ∀ i, s (rev i) = -s i)
    (hwshift : ∀ i, w (shift i) = w i)
    {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    4 * (∑ i, if s i = a ∧ s (shift i) = b then w i else 0) =
      1 + a*b * (∑ i, w i*s i*s (shift i)) := by
  have hzero := balanced_mean w s rev hwrev hrev
  have hshift := Equiv.sum_comp shift (fun i => w i*s i)
  simp only [hwshift, hzero] at hshift
  simpa only [hzero, hshift, mul_zero, add_zero] using
    sign_pair_mass w s (fun i => s (shift i)) hw hs (fun i => hs (shift i)) ha hb

/-- The two extreme correlations for the identity and a half-period reversal. -/
theorem extreme_correlations {ι : Type*} [Fintype ι] (w s : ι → ℝ)
    (half : ι → ι) (hw : ∑ i, w i = 1)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hhalf : ∀ i, s (half i) = -s i) :
    (∑ i, w i*s i*s i) = 1 ∧ (∑ i, w i*s i*s (half i)) = -1 := by
  have he (i : ι) : w i*s i*s i = w i := by rcases hs i with h | h <;> simp [h]
  constructor
  · simpa only [he] using hw
  · simp only [hhalf, mul_neg, he, Finset.sum_neg_distrib, hw]

open MeasureTheory

/-- Exponential smoothing started at any value a at time zero. -/
noncomputable def smooth (β a : ℝ) (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-s/β) * (a + (∫ t in (0:ℝ)..s, Real.exp (t/β)*q t)/β)

theorem smooth_hasDerivAt {β : ℝ} (_hβ : β ≠ 0) (a : ℝ) {q : ℝ → ℝ}
    (hq : Continuous q) (s : ℝ) :
    HasDerivAt (smooth β a q) ((q s - smooth β a q s)/β) s := by
  have hc : Continuous (fun t : ℝ => Real.exp (t/β)*q t) := by fun_prop
  have hI := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 s) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hE := (((hasDerivAt_id s).neg.div_const β).exp)
  have h := hE.mul ((hI.div_const β).const_add a)
  convert h using 1
  dsimp [smooth]
  have hcancel : Real.exp (-s/β) * Real.exp (s/β) = 1 := by
      rw [← Real.exp_add, show -s/β+s/β = 0 by ring, Real.exp_zero]
  linear_combination -(q s / β) * hcancel

/-- A constant smoothed signal can arise only from that same constant input. -/
theorem smooth_constant_input {β a c : ℝ} (hβ : β ≠ 0) {q : ℝ → ℝ} (hq : Continuous q)
    (h : smooth β a q = fun _ => c) : q = fun _ => c := by
  funext s
  have hd := smooth_hasDerivAt hβ a hq s
  rw [h] at hd
  have hv := hd.unique (hasDerivAt_const s c)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hv).resolve_right hβ)

/-- Crossing time for the forward and backward exponential bounds on one run. -/
noncomputable def switchTime (b l : ℝ) : ℝ := b * Real.log ((1 + Real.exp (l/b))/2)

private theorem exp_switch {b : ℝ} (hb : 0 < b) (l : ℝ) :
    Real.exp (switchTime b l / b) = (1 + Real.exp (l/b))/2 := by
  rw [switchTime, mul_div_cancel_left₀ _ hb.ne', Real.exp_log (by positivity)]

theorem switchTime_mem {b l : ℝ} (hb : 0 < b) (hl : 0 ≤ l) :
    0 ≤ switchTime b l ∧ switchTime b l ≤ l := by
  have he := Real.one_le_exp (div_nonneg hl hb.le)
  have hlow : 1 ≤ Real.exp (switchTime b l / b) := by rw [exp_switch hb]; linarith
  have hhigh : Real.exp (switchTime b l / b) ≤ Real.exp (l/b) := by
    rw [exp_switch hb]; linarith
  exact ⟨by simpa using (le_div_iff₀ hb).mp (Real.one_le_exp_iff.mp hlow),
    (div_le_div_iff_of_pos_right hb).mp (Real.exp_le_exp.mp hhigh)⟩

theorem switchTime_crossing {b : ℝ} (hb : 0 < b) (l : ℝ) :
    1 - Real.exp (-switchTime b l/b) = Real.exp ((l-switchTime b l)/b) - 1 := by
  rw [neg_div, Real.exp_neg, sub_div, Real.exp_sub, exp_switch hb]
  have hpos := Real.exp_pos (l/b)
  field_simp
  ring

theorem switchTime_cosh {b : ℝ} (hb : 0 < b) (l : ℝ) :
    2*switchTime b l-l = 2*b*Real.log (Real.cosh (l/(2*b))) := by
  let u := l/(2*b)
  have hu : l/b = u+u := by dsimp [u]; ring
  have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hh : (1+Real.exp (l/b))/2 = Real.exp u * Real.cosh u := by
    rw [hu, Real.exp_add, Real.cosh_eq]
    linear_combination -he / 2
  rw [switchTime, hh, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]
  dsimp [u]
  field_simp
  ring

/-- Integral of the pointwise sharper of the two exponential bounds. -/
theorem one_run_area {b l : ℝ} (hb : 0 < b) (hl : 0 ≤ l) :
    (∫ t in (0:ℝ)..l, min (1-Real.exp (-t/b)) (Real.exp ((l-t)/b)-1)) =
      2*b*Real.log (Real.cosh (l/(2*b))) := by
  let T := switchTime b l
  let f := fun t : ℝ => 1-Real.exp (-t/b)
  let g := fun t : ℝ => Real.exp ((l-t)/b)-1
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hfg := hf.min hg
  have hT : 0 ≤ T ∧ T ≤ l := switchTime_mem hb hl
  have heq : f T = g T := switchTime_crossing hb l
  have hmono : Monotone f := by
    intro s t hst
    exact sub_le_sub_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hst) hb.le)) 1
  have hanti : Antitone g := by
    intro s t hst
    exact sub_le_sub_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub_left hst l) hb.le)) 1
  have hleft : (∫ t in (0:ℝ)..T, min (f t) (g t)) = ∫ t in (0:ℝ)..T, f t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hT.1]
    intro t ht
    exact min_eq_left ((hmono ht.2).trans (heq ▸ hanti ht.2))
  have hright : (∫ t in T..l, min (f t) (g t)) = ∫ t in T..l, g t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hT.2]
    intro t ht
    exact min_eq_right ((hanti ht.1).trans (heq ▸ hmono ht.1))
  have hd1 (t : ℝ) : HasDerivAt (fun x : ℝ => x+b*Real.exp (-x/b)) (f t) t := by
    convert (hasDerivAt_id t).add ((((hasDerivAt_id t).neg.div_const b).exp).const_mul b) using 1
    dsimp [f]
    field_simp
    ring
  have hd2 (t : ℝ) : HasDerivAt (fun x : ℝ => -b*Real.exp ((l-x)/b)-x) (g t) t := by
    convert (((((hasDerivAt_id t).const_sub l).div_const b).exp).const_mul (-b)).sub (hasDerivAt_id t) using 1
    dsimp [g]
    field_simp
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd1 t) (hf.intervalIntegrable 0 T)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd2 t) (hg.intervalIntegrable T l)
  change (∫ t in (0:ℝ)..l, min (f t) (g t)) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hfg.intervalIntegrable 0 T) (hfg.intervalIntegrable T l), hleft, hright, h1, h2, ← switchTime_cosh hb l]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one, zero_add, sub_self]
  change _ = 2*T-l
  dsimp [f, g] at heq
  linear_combination -b*heq

end DecimalBlocks.EndpointSamplingPhases
