import DecimalBlocks.ShiftedSevenCenters

namespace DecimalBlocks.ShiftedSevenSign

noncomputable section

/-- Distance to the nearest integer, written using the true fractional part. -/
def folded (t : ℝ) : ℝ := min (Int.fract t) (1 - Int.fract t)

/-- Negative means the nearest integer lies above the orbit point. -/
def Negative (t : ℝ) : Prop := 1/2 < Int.fract t

instance (t : ℝ) : Decidable (Negative t) := by unfold Negative; infer_instance

def beta : ℝ := Real.sqrt 2 - 7/9

def orbit (n : ℕ) : ℝ := 10^n * beta

theorem orbit_irrational (n : ℕ) : Irrational (orbit n) := by
  have hb : Irrational beta := by
    simpa [beta] using irrational_sqrt_two.sub_ratCast (7/9)
  simpa [orbit] using hb.natCast_mul (m := 10^n) (by positivity)

theorem initial_negative : Negative (orbit 0) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  have lo : (1:ℝ)/2 < beta := by unfold beta; nlinarith
  have hi : beta < 1 := by unfold beta; nlinarith
  have hfract : Int.fract beta = beta := Int.fract_eq_self.mpr ⟨by linarith, hi⟩
  simpa [Negative, orbit, hfract] using lo

private theorem irrational_fract {t : ℝ} (ht : Irrational t) : Irrational (Int.fract t) :=
  ht.sub_intCast ⌊t⌋

private theorem irrational_folded {t : ℝ} (ht : Irrational t) : Irrational (folded t) := by
  have hf := irrational_fract ht
  unfold folded
  rcases le_total (Int.fract t) (1 - Int.fract t) with h | h
  · simpa [min_eq_left h] using hf
  · simpa [min_eq_right h] using hf.natCast_sub 1

private theorem fract_ten (t : ℝ) : Int.fract (10*t) = Int.fract (10*Int.fract t) := by
  have decomp : 10*t = 10*Int.fract t + ((10 * ⌊t⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [decomp, Int.fract_add_intCast]

private theorem fold_of_negative {t : ℝ} (h : Negative t) :
    folded t = 1 - Int.fract t := by
  unfold Negative at h
  exact min_eq_right (by linarith)

private theorem fold_of_nonnegative {t : ℝ} (h : ¬Negative t) :
    folded t = Int.fract t := by
  unfold Negative at h
  exact min_eq_left (by linarith)

/-- Reflecting the phase before multiplication by ten reflects its next fractional part. -/
private theorem reflected_fract {t : ℝ} (ht : Irrational t) (h : Negative t) :
    Int.fract (10*t) = 1 - Int.fract (10*folded t) := by
  have hi : Irrational (10*folded t) := by
    simpa using (irrational_folded ht).natCast_mul (m := 10) (by decide)
  have decomp : 10*Int.fract t = -(10*folded t) + ((10:ℤ):ℝ) := by
    rw [fold_of_negative h]; push_cast; ring
  rw [fract_ten, decomp, Int.fract_add_intCast, Int.fract_neg (irrational_fract hi).ne_zero]

/-- The folded coordinate evolves by a deterministic map independent of orientation. -/
theorem folded_step {t : ℝ} (ht : Irrational t) : folded (10*t) = folded (10*folded t) := by
  by_cases h : Negative t
  · unfold folded at ⊢
    rw [reflected_fract ht h]
    rw [sub_sub_cancel, min_comm]
    rfl
  · change min (Int.fract (10*t)) (1 - Int.fract (10*t)) = _
    rw [fract_ten, fold_of_nonnegative h]
    rfl

private theorem parity_of_half {a : ℝ} (ha : Irrational a) :
    ⌊2*a⌋ % 2 = 0 ↔ Int.fract a < 1/2 := by
  have hsum := Int.floor_add_fract a
  have lo := Int.fract_nonneg a
  have hi := Int.fract_lt_one a
  have hn : Int.fract a ≠ 1/2 := by
    simpa using (irrational_fract ha).ne_rat (1/2)
  rcases lt_or_gt_of_ne hn with h | h
  · have hf : ⌊2*a⌋ = 2*⌊a⌋ := Int.floor_eq_iff.mpr (by
      push_cast; constructor <;> linarith)
    rw [hf]
    constructor <;> intro
    · exact h
    · omega
  · have hf : ⌊2*a⌋ = 2*⌊a⌋+1 := Int.floor_eq_iff.mpr (by
      push_cast; constructor <;> linarith)
    rw [hf]
    constructor
    · intro h'; omega
    · intro h'; linarith

/-- Even parity preserves the sign and odd parity reverses it. -/
theorem negative_step {t : ℝ} (ht : Irrational t) :
    Negative (10*t) ↔
      if ⌊20*folded t⌋ % 2 = 0 then Negative t else ¬Negative t := by
  have hi : Irrational (10*folded t) := by
    simpa using (irrational_folded ht).natCast_mul (m := 10) (by decide)
  have hn : Int.fract (10*folded t) ≠ 1/2 := by
    simpa using (irrational_fract hi).ne_rat (1/2)
  have he : ⌊20*folded t⌋ % 2 = 0 ↔ Int.fract (10*folded t) < 1/2 := by
    rw [show 20*folded t = 2*(10*folded t) by ring]; exact parity_of_half hi
  by_cases h : Negative t
  · change 1/2 < Int.fract (10*t) ↔ _
    rw [reflected_fract ht h]
    split <;> rename_i hp
    · have := he.mp hp; exact iff_of_true (by linarith) h
    · have := mt he.mpr hp; exact iff_of_false (by linarith) (not_not.mpr h)
  · have hs : Int.fract (10*t) = Int.fract (10*folded t) := by
      rw [fract_ten, fold_of_nonnegative h]
    change 1/2 < Int.fract (10*t) ↔ _
    rw [hs]
    split <;> rename_i hp
    · have := he.mp hp; exact iff_of_false (by linarith) h
    · have := mt he.mpr hp; exact iff_of_true (by rcases lt_or_gt_of_ne hn with h'|h' <;> tauto) h

/-- Reconstruct the sign using only the observed distances up to the preceding time. -/
def recoveredNegative (u : ℕ → ℝ) : ℕ → Prop
  | 0 => True
  | n+1 => if ⌊20*u n⌋ % 2 = 0 then recoveredNegative u n else ¬recoveredNegative u n

theorem recovered_iff_negative (n : ℕ) :
    recoveredNegative (fun j => folded (orbit j)) n ↔ Negative (orbit n) := by
  induction n with
  | zero => exact iff_of_true trivial initial_negative
  | succ n ih =>
    have step : orbit (n+1) = 10*orbit n := by unfold orbit; rw [pow_succ]; ring
    rw [recoveredNegative, step, negative_step (orbit_irrational n)]
    split <;> simp_all

/-- Recover the unfolded phase from an observation history with the prescribed initial sign. -/
def recoveredPhase (u : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if recoveredNegative u n then 1 - u n else u n

theorem recovered_phase_eq (n : ℕ) :
    recoveredPhase (fun j => folded (orbit j)) n = Int.fract (orbit n) := by
  unfold recoveredPhase
  by_cases h : Negative (orbit n)
  · simp only [if_pos ((recovered_iff_negative n).mpr h), fold_of_negative h, sub_sub_cancel]
  · simp only [if_neg (mt (recovered_iff_negative n).mp h), fold_of_nonnegative h]

/-- Every k-digit block of sqrt(2) can be read from the folded translated orbit. -/
theorem block_eq_recovered (n k : ℕ) :
    radixBlock 10 n k (Real.sqrt 2) =
      ⌊10^k * Int.fract (recoveredPhase (fun j => folded (orbit j)) n + 7/9)⌋ := by
  obtain ⟨m,hm⟩ := PeriodicTargets.cycle (t:=7/9) (P:=1) (a:=7) (by norm_num) n
  rw [one_mul] at hm
  have hsum := Int.floor_add_fract (orbit n)
  have hdec : (10:ℝ)^n * Real.sqrt 2 =
      (Int.fract (orbit n) + 7/9) + ((⌊orbit n⌋ + m : ℤ) : ℝ) := by
    push_cast
    conv_rhs at hsum => rw [orbit, beta, mul_sub, hm]
    linarith
  rw [radixBlock_eq_floor_fract, recovered_phase_eq]
  norm_num only [Nat.cast_ofNat]
  rw [hdec, Int.fract_add_intCast]

private theorem unique_nearest {t : ℝ} {a b : ℤ}
    (ha : |t-a| < 1/2) (hb : |t-b| < 1/2) : a = b := by
  obtain ⟨al,au⟩ := abs_lt.mp ha
  obtain ⟨bl,bu⟩ := abs_lt.mp hb
  have hi : (a:ℝ) < b+1 := by linarith
  have lo : (b:ℝ) < a+1 := by linarith
  have hi' : a < b+1 := by exact_mod_cast hi
  have lo' : b < a+1 := by exact_mod_cast lo
  omega

private theorem signed_interval {t : ℝ} (ht : Irrational t) :
    (∃ z : ℤ, -(7/90:ℝ) ≤ t-z ∧ t-z < 1/45) ↔
      if Negative t then folded t < 7/90 else folded t < 1/45 := by
  have decomp := Int.floor_add_fract t
  have lo := Int.fract_nonneg t
  have hi := Int.fract_lt_one t
  have hn : Int.fract t ≠ 1/2 := by simpa using (irrational_fract ht).ne_rat (1/2)
  have hp : Int.fract t ≠ 83/90 := by simpa using (irrational_fract ht).ne_rat (83/90)
  by_cases h : Negative t
  · rw [if_pos h, fold_of_negative h]
    unfold Negative at h
    have near : |t - ((⌊t⌋+1:ℤ):ℝ)| < 1/2 := by
      push_cast; apply abs_lt.mpr; constructor <;> linarith
    constructor
    · rintro ⟨z,hz,hz'⟩
      have ne := unique_nearest (a:=z) (b:=⌊t⌋+1)
        (abs_lt.mpr ⟨by linarith,by linarith⟩) near
      rw [ne] at hz; push_cast at hz
      rcases lt_or_gt_of_ne hp with hp'|hp' <;> linarith
    · intro hh
      refine ⟨⌊t⌋+1, ?_⟩; push_cast; constructor <;> linarith
  · rw [if_neg h, fold_of_nonnegative h]
    unfold Negative at h
    have small : Int.fract t < 1/2 := by rcases lt_or_gt_of_ne hn with h'|h' <;> tauto
    have near : |t - (⌊t⌋:ℝ)| < 1/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
    constructor
    · rintro ⟨z,hz,hz'⟩
      have ne := unique_nearest (a:=z) (b:=⌊t⌋)
        (abs_lt.mpr ⟨by linarith,by linarith⟩) near
      rw [ne] at hz'; linarith
    · intro hh; exact ⟨⌊t⌋, by constructor <;> linarith⟩

/-- The actual digit of sqrt(2) is determined by the folded orbit and its initial sign. -/
theorem seven_iff_recovered (n : ℕ) :
    radixBlock 10 n 1 (Real.sqrt 2) = 7 ↔
      (recoveredNegative (fun j => folded (orbit j)) n ∧ folded (orbit n) < 7/90) ∨
      (¬recoveredNegative (fun j => folded (orbit j)) n ∧ folded (orbit n) < 1/45) := by
  rw [ShiftedSevenCenters.seven_iff_signed]
  change (∃ z : ℤ, -(7/90:ℝ) ≤ orbit n-z ∧ orbit n-z < 1/45) ↔ _
  rw [signed_interval (orbit_irrational n), recovered_iff_negative]
  by_cases h : Negative (orbit n) <;> simp [h]

end

end DecimalBlocks.ShiftedSevenSign
