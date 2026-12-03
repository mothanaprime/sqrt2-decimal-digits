import DecimalBlocks.AperiodicReal
import DecimalBlocks.FiniteGraph

namespace DecimalBlocks

/-- x after its first n fractional decimal digits have been shifted away. -/
noncomputable def decimalTail (x : ℝ) (n : ℕ) : ℝ := Int.fract ((10 : ℝ)^n * x)

theorem decimalTail_step (x : ℝ) (n : ℕ) :
    decimalTail x (n+1) = Int.fract (10 * decimalTail x n) := by
  unfold decimalTail
  have h : (10 : ℝ)^(n+1)*x = 10 * Int.fract ((10 : ℝ)^n*x) +
      ((10 * ⌊(10 : ℝ)^n*x⌋ : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_mul, Int.cast_ofNat, pow_succ]
    ring
  rw [h, Int.fract_add_intCast]

theorem decimalTail_irrational {x : ℝ} (hx : Irrational x) (n : ℕ) :
    Irrational (decimalTail x n) := by
  have h : Irrational ((10 : ℝ)^n*x) := by
    simpa using hx.natCast_mul (m := 10^n) (by positivity)
  exact h.sub_intCast _

theorem decimalDigit_eq_tail_floor {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    decimalDigit x n = ⌊10 * decimalTail x n⌋₊ := by
  have h := radixBlock_eq_prefix_mod 10 n 1 (by decide) x hx
  rw [radixBlock_eq_floor_fract] at h
  have h0 : 0 ≤ (10 : ℝ)*decimalTail x n :=
    mul_nonneg (by norm_num) (Int.fract_nonneg _)
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_floor_eq_floor h0]
  simpa [decimalDigit, decimalPrefix, decimalTail] using h.symm

/-- Every candidate multiplier misses the word at this real tail. -/
def missesWord (k v M : ℕ) (y : ℝ) : Prop :=
  ∀ i : Fin M, ¬ ((v : ℝ) / (10 : ℝ)^k ≤ Int.fract ((i.val + 1 : ℕ) * y) ∧
    Int.fract ((i.val + 1 : ℕ) * y) < ((v : ℝ) + 1) / (10 : ℝ)^k)

/-- A cover of the safe irrational tails, verified transitions under the real
decimal shift, and absence of branching within SCCs imply a fixed forcing multiple. -/
theorem forcedWord_of_intervalGraph (k v M s : ℕ)
    (cell : Fin s → ℝ → Prop) (E : Fin s → ℕ → Fin s → Prop)
    (cover : ∀ y : ℝ, 0 ≤ y → y < 1 → Irrational y → missesWord k v M y →
      ∃ u, cell u y)
    (step : ∀ (y : ℝ) (u w : Fin s), 0 ≤ y → y < 1 → Irrational y →
      cell u y → cell w (Int.fract (10*y)) → E u ⌊10*y⌋₊ w)
    (nonbranching : ∀ {u a v b w}, E u a v → E u b w →
      LabeledReach E v u → LabeledReach E w u → v = w ∧ a = b)
    (x : ℝ) (hx0 : 0 ≤ x) (hx : Irrational x) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ radixBlock 10 n k ((m : ℝ)*x) = (v : ℤ) := by
  classical
  by_contra h
  have stops (i : Fin M) : ∃ t : ℕ, ∀ n : ℕ, t ≤ n →
      radixBlock 10 n k (((i.val + 1 : ℕ) : ℝ)*x) ≠ (v : ℤ) := by
    by_contra! h'
    exact h ⟨i.val+1, by omega, by omega, h'⟩
  choose cutoff hcut using stops
  let N := Finset.univ.sup cutoff
  have safe (j : ℕ) : missesWord k v M (decimalTail x (N+j)) := by
    intro i hi
    have hiN : cutoff i ≤ N := Finset.le_sup (Finset.mem_univ i)
    apply hcut i (N+j) (by omega)
    have hbridge := radixBlock_mul_eq_iff_tail 10 (N+j) k (by decide)
      (i.val+1 : ℕ) (v : ℤ) x
    simpa using hbridge.mpr (by simpa [decimalTail] using hi)
  have covered (j : ℕ) : ∃ u : Fin s, cell u (decimalTail x (N+j)) :=
    cover _ (Int.fract_nonneg _) (Int.fract_lt_one _) (decimalTail_irrational hx _) (safe j)
  choose state hstate using covered
  let digit := fun j => decimalDigit x (N+j)
  have path (j : ℕ) : E (state j) (digit j) (state (j+1)) := by
    dsimp [digit]
    rw [decimalDigit_eq_tail_floor hx0]
    apply step (decimalTail x (N+j)) (state j) (state (j+1))
      (Int.fract_nonneg _) (Int.fract_lt_one _) (decimalTail_irrational hx _) (hstate j)
    rw [← decimalTail_step]
    exact hstate (j+1)
  obtain ⟨K,p,hp,period⟩ := eventuallyPeriodicOfNonbranchingComponents E nonbranching state digit path
  apply not_irrational_of_eventuallyPeriodic_decimalDigit hx0 _ hx
  refine ⟨N+K, p, hp, ?_⟩
  intro n hn
  have hj : K ≤ n-N := by omega
  have hperiod := (period (n-N) hj).2
  dsimp [digit] at hperiod
  have h1 : N + (n-N+p) = n+p := by omega
  have h2 : N + (n-N) = n := by omega
  rwa [h1, h2] at hperiod

end DecimalBlocks
