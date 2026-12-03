import Mathlib.Tactic

namespace DecimalBlocks.PrimeProbeOverlap

/-- After lifting two short circle arcs, their intersection has this length. -/
theorem intersection_length (a s : ℝ) :
    max 0 (min a (a-s) - max (-a) (-a-s)) = max 0 (2*a-|s|) := by
  congr 1
  by_cases h : 0 ≤ s
  · rw [abs_of_nonneg h,min_eq_right (by linarith),max_eq_left (by linarith)]
    ring
  · rw [abs_of_neg (lt_of_not_ge h),min_eq_left (by linarith),max_eq_right (by linarith)]
    ring

/-- Raw short-arc hits contribute at least a full radius each to the tent sum. -/
theorem hard_count {ι : Type*} (rows : Finset ι) (dist : ι → ℝ) (a : ℝ) :
    a*((rows.filter (fun i => dist i < a)).card : ℝ) ≤ ∑ i ∈ rows, max 0 (2*a-dist i) := by
  classical
  calc
    a*((rows.filter (fun i => dist i < a)).card : ℝ) =
        ∑ i ∈ rows, (if dist i < a then a else 0) := by
      rw [←Finset.sum_filter]; simp [mul_comm]
    _ ≤ ∑ i ∈ rows, max 0 (2*a-dist i) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · exact (by linarith : a ≤ 2*a-dist i).trans (le_max_right _ _)
      · exact le_max_left _ _

/-- Summable covariance kernels give a variance bound linear in the sum
of the potentially different single-row event probabilities. -/
theorem weighted_kernel_sum {ι : Type*} (rows : Finset ι) (weight : ι → ℝ)
    (kernel : ι → ι → ℝ) (C : ℝ) (hw : ∀ i ∈ rows, 0 ≤ weight i)
    (row : ∀ i ∈ rows, ∑ j ∈ rows, kernel i j ≤ C)
    (col : ∀ j ∈ rows, ∑ i ∈ rows, kernel i j ≤ C) :
    ∑ i ∈ rows, ∑ j ∈ rows, kernel i j * (weight i+weight j) ≤
      2*C*(∑ i ∈ rows, weight i) := by
  have part (K : ι → ι → ℝ) (hK : ∀ i ∈ rows, ∑ j ∈ rows, K i j ≤ C) :
      (∑ i ∈ rows, ∑ j ∈ rows, K i j*weight i) ≤ C * (∑ i ∈ rows,weight i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hK i hi) (hw i hi)
  simp_rw [mul_add, Finset.sum_add_distrib]
  conv_lhs => rhs; rw [Finset.sum_comm]
  linarith only [part kernel row,part (fun i j => kernel j i) col]

/-- A lower tail of mass θ forces a bound on the mean from a variance
of order µ+1. This is the exceptional-set, one-sided implication. -/
theorem invert_small_tail (μ B θ C : ℝ) (hB : 0≤B) (hθ : 0<θ) (hC : 0≤C)
    (bound : B≤μ → θ*(μ-B)^2 ≤ C*(μ+1)) : μ ≤ 1+2*B+8*C/θ := by
  have pos : 0 ≤ 8*C/θ := by positivity
  by_cases small : μ ≤ 1
  · linarith
  by_cases close : μ ≤ 2*B
  · linarith
  have hμ : 0 < μ := by linarith
  have sq : (μ/2)^2 ≤ (μ-B)^2 := by
    apply sq_le_sq' <;> linarith
  have hs := mul_le_mul_of_nonneg_left sq hθ.le
  have grow := bound (by linarith)
  have upper : θ*μ^2 ≤ 8*C*μ := by
    nlinarith only [hs,grow,mul_nonneg hC (show 0 ≤ μ-1 by linarith)]
  have div : θ*μ ≤ 8*C := by
    apply (le_of_mul_le_mul_right _ hμ)
    nlinarith only [upper]
  have last : μ ≤ 8*C/θ := (le_div_iff₀ hθ).mpr (by rwa [mul_comm μ θ])
  linarith only [last,hB]

/-- A one-sided mass estimate from an arbitrary fixed absolute moment. -/
theorem moment_tail {ι : Type*} (space bad : Finset ι) (sub : bad ⊆ space)
    (weight X : ι → ℝ) (hw : ∀ i ∈ space, 0 ≤ weight i) (μ : ℝ) (pos : 0≤μ)
    (h : ℕ) (small : ∀ i ∈ bad, X i ≤ μ/2) :
    (∑ i ∈ bad,weight i) * (μ/2)^h ≤ ∑ i ∈ space,weight i * |X i-μ|^h := by
  rw [Finset.sum_mul]
  calc
    (∑ i ∈ bad,weight i * (μ/2)^h) ≤ ∑ i ∈ bad,weight i * |X i-μ|^h := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i (sub hi))
      apply pow_le_pow_left₀ (by linarith) _ h
      linarith only [small i hi,neg_le_abs (X i-μ)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun i hi _ => mul_nonneg (hw i hi) (pow_nonneg (abs_nonneg _) _))

/-- A probe may select its own step. If the union of successful probes is
large, at least one fixed step has a large successful set. -/
theorem fixed_step {ι κ : Type*} [DecidableEq κ] (steps : Finset ι)
    (successful : ι → Finset κ) (bound : ℕ)
    (large : steps.card * bound < (steps.biUnion successful).card) :
    ∃ q ∈ steps, bound < (successful q).card := by
  by_contra! small
  exact (not_le_of_gt large) (Finset.card_biUnion_le_card_mul steps successful bound small)

/-- A uniform square-root error at every candidate gives a lower bound
even when the probe itself selects the minimizing candidate. -/
theorem adaptive_min_lower (m s D : ℝ) (hm : 0 ≤ m) (hs : m ≤ s) (hD : 0 ≤ D) :
    m - D * Real.sqrt (1+m) - D^2/4 ≤ s - D * Real.sqrt (1+s) := by
  have split : Real.sqrt (1+s) ≤ Real.sqrt (1+m) + Real.sqrt (s-m) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1+s by linarith),
      Real.sq_sqrt (show 0 ≤ 1+m by linarith), Real.sq_sqrt (sub_nonneg.mpr hs),
      mul_nonneg (Real.sqrt_nonneg (1+m)) (Real.sqrt_nonneg (s-m))]
  have sq := Real.sq_sqrt (sub_nonneg.mpr hs)
  have prod := mul_le_mul_of_nonneg_left split hD
  nlinarith only [sq,prod,sq_nonneg (2*Real.sqrt (s-m)-D)]

/-- Congruent short lifts at adjacent decimal powers cannot wrap. -/
theorem decimal_lift_step (a v w : ℝ) (z : ℤ) (ha : 22*a ≤ 1)
    (hv : |v| < 2*a) (hw : |w| < 2*a) (link : 10*v-w = z) : w = 10*v := by
  rcases abs_lt.mp hv with ⟨hv₁,hv₂⟩
  rcases abs_lt.mp hw with ⟨hw₁,hw₂⟩
  have lo : (-1 : ℝ) < (z : ℝ) := by linarith
  have hi : (z : ℝ) < 1 := by linarith
  have lo' : (-1 : ℤ) < z := by exact_mod_cast lo
  have hi' : z < (1 : ℤ) := by exact_mod_cast hi
  have zero : z=0 := by omega
  rw [zero,Int.cast_zero] at link
  linarith

/-- The sparse list of decimal lifts agrees with one real geometric sequence. -/
theorem decimal_lift_chain (a : ℝ) (v : ℕ → ℝ) (n : ℕ) (ha : 22*a ≤ 1)
    (small : ∀ j ≤ n, |v j| < 2*a) (link : ∀ j < n, ∃ z : ℤ, 10*v j-v (j+1)=z) :
    ∀ j ≤ n, v j=10^j*v 0 := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j < n := by omega
    obtain ⟨z,hz⟩ := link j hj'
    rw [decimal_lift_step a (v j) (v (j+1)) z ha (small j hj'.le) (small _ hj) hz,
        ih hj'.le, pow_succ]
    ring

/-- A true 3/N collision contributes a constant to the sparse coarse probe. -/
theorem decimal_ladder_weight (N d : ℝ) (pos : 0 < N) (small : d < 3/N) :
    (3/100 : ℝ) ≤ max 0 (2*(3/100)-(N/100)*d) := by
  have h := (lt_div_iff₀ pos).mp small
  exact (by nlinarith only [h] : (3/100 : ℝ) ≤ 2*(3/100)-(N/100)*d).trans (le_max_right _ _)

/-- On the digit grid the two true radii three and four hundredths
sandwich the integer test at three hundredths. Distances here are scaled by 100. -/
theorem decimal_word_sandwich (d : ℝ) (b : ℤ) (err : |d-(b : ℝ)| < 1) :
    (d < 3 → b ≤ 3) ∧ (b ≤ 3 → d < 4) := by
  rcases abs_lt.mp err with ⟨lo,hi⟩
  constructor
  · intro h
    have z : (b : ℝ) < 4 := by linarith
    have b4 : b < (4 : ℤ) := by exact_mod_cast z
    omega
  · intro h
    have z : (b : ℝ) ≤ (3 : ℝ) := by exact_mod_cast h
    linarith

/-- A fixed-radius code that separates J test inputs using m coordinates
over Q bins must have enough distinct coarse observation vectors. -/
theorem fixed_precision_packing (J Q m : ℕ) (code : Fin J → Fin m → Fin Q)
    (separates : Function.Injective code) : J ≤ Q^m := by
  simpa using Fintype.card_le_of_injective code separates

end DecimalBlocks.PrimeProbeOverlap
