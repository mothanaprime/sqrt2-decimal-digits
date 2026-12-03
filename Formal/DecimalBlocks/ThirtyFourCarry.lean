import DecimalBlocks.ThirtyFour
import DecimalBlocks.SparseCarryReal

namespace DecimalBlocks.ThirtyFour

open SparseCarry Filter Finset
open scoped Topology
noncomputable section

/-- Position one of this one-based indicator is the first digit after the
decimal prefix of length L. Position zero has no digit. -/
def twosAfter (x : ℝ) (L : ℕ) : ℕ → Bool
  | 0 => false
  | j+1 => decide (decimalDigit x (L+j)=2)

/-- The support count in the carry theorem counts precisely the actual twos
among the first N digits of the chosen tail. -/
theorem card_twosAfter (x : ℝ) (L N : ℕ) :
    (prefixSet (twosAfter x L) N).card =
      ((range N).filter (fun j => decimalDigit x (L+j)=2)).card := by
  classical
  refine Finset.card_bij' (fun j _ => j-1) (fun j _ => j+1) ?_ ?_ ?_ ?_
  · intro j hj
    cases j with
    | zero => simp [prefixSet,twosAfter] at hj
    | succ j =>
      simp [prefixSet,twosAfter] at hj
      simpa using hj
  · intro j hj
    simpa [prefixSet,twosAfter] using hj
  · intro j hj
    cases j with
    | zero => simp [prefixSet,twosAfter] at hj
    | succ j => rfl
  · intro j _; rfl

private theorem scaled_prefix_tendsto (x : ℝ) (hx : 0 ≤ x) (L : ℕ) :
    Tendsto (fun n : ℕ => (decimalPrefix x (L+n) : ℝ)*(1/10:ℝ)^n)
      atTop (𝓝 ((10:ℝ)^L*x)) := by
  let a := (10:ℝ)^L*x
  have geo : Tendsto (fun n : ℕ => (1/10:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lower : Tendsto (fun n : ℕ => a-(1/10:ℝ)^n) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).sub geo
  have cancel (n : ℕ) : (10:ℝ)^(L+n)*x*(1/10:ℝ)^n=a := by
    dsimp [a]; rw [pow_add]
    calc _ = (10:ℝ)^L*x*((10:ℝ)^n*(1/10:ℝ)^n) := by ring
         _ = _ := by rw [← mul_pow]; norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower (tendsto_const_nhds (x:=a))
  · intro n
    have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((10:ℝ)^(L+n)*x))
      (show 0<(1/10:ℝ)^n by positivity)
    rw [cancel] at h
    change a-(1/10:ℝ)^n ≤ (⌊(10:ℝ)^(L+n)*x⌋₊:ℝ)*(1/10:ℝ)^n
    linarith
  · intro n
    change (decimalPrefix x (L+n):ℝ)*(1/10:ℝ)^n ≤ a
    rw [←cancel n]
    exact mul_le_mul_of_nonneg_right
      (Nat.floor_le (show 0 ≤ (10:ℝ)^(L+n)*x by positivity))
      (show 0≤(1/10:ℝ)^n by positivity)

/-- Exact value of the one-based marker series, with the actual decimal
prefix retained. No algebraicity or spacing is needed for this identity. -/
theorem bitValue_twosAfter (x : ℝ) (hx : 0 ≤ x) (L : ℕ)
    (digits : ∀ n ≥ L, decimalDigit x n = 0 ∨ decimalDigit x n = 2) :
    2*bitValue (twosAfter x L)+(decimalPrefix x L : ℝ) = 10^L*x := by
  let f (j : ℕ) : ℝ := if twosAfter x L j then (1/10:ℝ)^j else 0
  have summable : Summable f := by
    apply Summable.of_nonneg_of_le _ _ (summable_geometric_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num))
    · intro i; simp only [f]; split <;> positivity
    · intro i; simp only [f]; split
      · exact le_rfl
      · positivity
  have shift (n : ℕ) : 2 * f (n+1) = (decimalDigit x (L+n):ℝ) * (1/10:ℝ)^(n+1) := by
    rcases digits (L+n) (by omega) with h | h <;> simp [f,twosAfter,h]
  have sums (n : ℕ) : 2*(∑ j ∈ range (n+1), f j)+(decimalPrefix x L:ℝ) =
      (decimalPrefix x (L+n):ℝ)*(1/10:ℝ)^n := by
    induction n with
    | zero => simp [f,twosAfter]
    | succ n ih =>
      rw [sum_range_succ _ (n+1),mul_add,add_right_comm,ih,shift]
      have q := decimalPrefix_succ_div x (L+n)
      have d : decimalPrefix x (L+n+1) = 10*decimalPrefix x (L+n)+decimalDigit x (L+n) := by
        unfold decimalDigit; omega
      have r : (decimalPrefix x (L+(n+1)):ℝ)=10*(decimalPrefix x (L+n):ℝ)+decimalDigit x (L+n) := by
        exact_mod_cast d
      rw [r,pow_succ]; ring
  have h := summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have finiteLimit : Tendsto (fun n : ℕ => 2*(∑ j ∈ range (n+1), f j)+(decimalPrefix x L:ℝ))
      atTop (𝓝 (2*(∑' j, f j)+(decimalPrefix x L:ℝ))) :=
    (tendsto_const_nhds.mul h).add_const _
  change 2*(∑' j, f j)+(decimalPrefix x L : ℝ) = 10^L*x
  exact tendsto_nhds_unique (finiteLimit.congr sums) (scaled_prefix_tendsto x hx L)

/-- A binary decimal tail of an irrational contains twos arbitrarily late. -/
theorem arbitrarily_late_twos (x : ℝ) (hx : 0 ≤ x) (irr : Irrational x) (L : ℕ)
    (digits : ∀ n ≥ L, decimalDigit x n = 0 ∨ decimalDigit x n = 2) :
    ∀ K : ℕ, ∃ j ≥ K, twosAfter x L j = true := by
  intro K
  by_contra! fail
  apply not_irrational_of_eventuallyConstant_decimalDigit hx _ irr
  refine ⟨L+K,0,fun n hn => ?_⟩
  rcases digits n (by omega) with z|two
  · exact z
  · have h := fail (n-L+1) (by omega)
    simp [twosAfter,show L+(n-L)=n by omega,two] at h

/-- The finite carry inequality for the actual twos of sqrt(2) under the
34-multiplier exception. All prefix lengths N use the same offset L and P. -/
theorem sqrt_two_carry_budget (miss : ¬HasBlockMultiplier 10 1 34 7 (Real.sqrt 2)) :
    ∃ L : ℕ, ∀ N : ℕ,
      let P := decimalPrefix (Real.sqrt 2) L
      let A := prefixSet (twosAfter (Real.sqrt 2) L) (N+4)
      18*N + 162*((range N).filter (fun j => coeff A P (j+4)=0)).card ≤
        A.card^2 + (P+199)*A.card+P+1 := by
  obtain ⟨L,s⟩ := sqrt_two_no_multiplier_seven_iff.mp miss
  let digits := fun n hn => (s n hn).1
  have hp : 0 < decimalPrefix (Real.sqrt 2) L := by
    apply Nat.floor_pos.mpr
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ)≤10))
      (Real.one_le_sqrt.mpr (by norm_num))
  exact ⟨L,fun N => sparse_root_budget _ _ L N hp
    (bitValue_twosAfter _ (Real.sqrt_nonneg _) L digits)
    (arbitrarily_late_twos _ (Real.sqrt_nonneg _) irrational_sqrt_two L digits)⟩

/-- The square-root count only needs digits zero and two after the specified cutoff. -/
theorem sqrt_two_twos_count_at (L : ℕ)
    (digits : ∀ n ≥ L, decimalDigit (Real.sqrt 2) n=0 ∨ decimalDigit (Real.sqrt 2) n=2)
    (N : ℕ) : Real.sqrt (18*N) ≤
      (((range (N+4)).filter (fun j => decimalDigit (Real.sqrt 2) (L+j)=2)).card +
        decimalPrefix (Real.sqrt 2) L+199 : ℕ) := by
  have hp : 0 < decimalPrefix (Real.sqrt 2) L := by
    apply Nat.floor_pos.mpr
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ)≤10))
      (Real.one_le_sqrt.mpr (by norm_num))
  rw [←card_twosAfter]
  exact sparse_root_count _ _ L N hp
    (bitValue_twosAfter _ (Real.sqrt_nonneg _) L digits)
    (arbitrarily_late_twos _ (Real.sqrt_nonneg _) irrational_sqrt_two L digits)

/-- The finite sqrt(18) counting bound written solely in terms of actual
decimal digits of sqrt(2). -/
theorem sqrt_two_twos_count (miss : ¬HasBlockMultiplier 10 1 34 7 (Real.sqrt 2)) :
    ∃ L : ℕ, ∀ N : ℕ, Real.sqrt (18*N) ≤
      (((range (N+4)).filter (fun j => decimalDigit (Real.sqrt 2) (L+j)=2)).card +
        decimalPrefix (Real.sqrt 2) L + 199 : ℕ) := by
  obtain ⟨L,after⟩ := sqrt_two_no_multiplier_seven_iff.mp miss
  exact ⟨L,sqrt_two_twos_count_at L (fun n hn => (after n hn).1)⟩

end
end DecimalBlocks.ThirtyFour
