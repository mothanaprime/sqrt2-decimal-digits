import Mathlib.Tactic

namespace DecimalBlocks.MultiplierWordLaws

def occurs {α : Type*} (s w : ℕ → α) (k n : ℕ) : Prop :=
  ∀ i < k, s (n+i) = w i

/-- Two occurrences at a lag shorter than the word force that lag to be a period. -/
theorem period_of_occurrences {α : Type*} {s w : ℕ → α} {k n d : ℕ}
    (first : occurs s w k n) (next : occurs s w k (n+d)) :
    ∀ i, i+d<k → w i = w (i+d) := by
  intro i h
  have a := first (i+d) h
  have b := next i (by omega)
  rw [show n+(i+d) = n+d+i by omega] at a
  exact b.symm.trans a

/-- A short overlap in a prefix of a primitive periodic stream is a multiple of its
least period. Only a full period of letters following the overlap is required. -/
theorem multiple_of_short_overlap {α : Type*} (w : ℕ → α) {k p d : ℕ}
    (pos : 0<p) (room : p+d≤k)
    (repeats : ∀ n, w n=w (n%p))
    (shortest : ∀ h, 0<h → h<p → ∃ i, i+h<k ∧ w i ≠ w (i+h))
    (overlap : ∀ i, i+d<k → w i=w (i+d)) : p ∣ d := by
  by_contra not_multiple
  have hn : d%p ≠ 0 := fun he => not_multiple (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨i,_,diff⟩ := shortest (d%p) (by omega) (Nat.mod_lt _ pos)
  apply diff
  calc
    w i = w (i%p) := repeats _
    _ = w (i%p+d) := overlap _ (by have := Nat.mod_lt i pos; omega)
    _ = w ((i%p+d)%p) := repeats _
    _ = w ((i+d%p)%p) := by simp [Nat.add_mod]
    _ = w (i+d%p) := (repeats _).symm

/-- Starts of two runs, each preceded by a different digit, are separated. -/
theorem separated_run_starts {α : Type*} (s : ℕ → α) (a : α)
    {n m k : ℕ} (order : n<m)
    (core : ∀ i<k, s (n+1+i)=a) (before : s m ≠ a) : n+k<m := by
  by_contra! near
  have hit := core (m-(n+1)) (by omega)
  rw [show n+1+(m-(n+1)) = m by omega] at hit
  exact before hit

/-- A Dirichlet approximant must lie on the minor arcs once all small multiples
have been separated from the integers. -/
theorem minor_arc_denominator {ω ε : ℝ} {a : ℤ} {q Q R : ℕ}
    (approximation : |(q : ℝ)*ω-a| ≤ ε) (upper : q≤Q) (pos : 0<q)
    (excluded : ∀ j : ℕ, 0<j → j≤R → ∀ z : ℤ, ε < |(j : ℝ)*ω-z|) :
    R<q ∧ q≤Q := by
  exact ⟨lt_of_not_ge (fun h => (not_lt_of_ge approximation) (excluded q pos h a)),upper⟩

/-- Comparison of any list of joint event probabilities controls the corresponding
binomial moment, uniformly over the choice of the finite sampling law. -/
theorem transfer_joint_sum {ι : Type*} (tuples : Finset ι) (p q : ι → ℝ) (err : ℝ)
    (bound : ∀ t ∈ tuples, |p t-q t| ≤ err) :
    |(∑ t ∈ tuples, p t) - ∑ t ∈ tuples, q t| ≤ tuples.card*err := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ tuples, |p t-q t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ tuples, err := Finset.sum_le_sum bound
    _ = _ := by simp

/-- The exact signed remainder for a nonempty set of hits. -/
theorem alternating_binomial (n s : ℕ) :
    (∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * ((n+1).choose j : ℤ)) =
      (-1 : ℤ)^s * (n.choose s : ℤ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, pow_succ]
    push_cast
    ring

/-- Truncating inclusion-exclusion approximates the absence indicator by observed
joint binomial moments, with an error bounded by the next binomial moment. -/
theorem absence_truncation (hits s : ℕ) :
    |(if hits = 0 then 1 else 0 : ℤ) -
      ∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (hits.choose j : ℤ)| ≤
      hits.choose (s+1) := by
  cases hits with
  | zero =>
    rw [Finset.sum_range_succ']
    simp
  | succ n =>
    rw [alternating_binomial]
    simp only [Nat.succ_ne_zero, if_false, zero_sub, abs_neg, abs_mul, abs_pow,
      abs_one, one_pow, one_mul, Int.abs_natCast, Nat.choose_succ_succ]
    push_cast
    omega

end DecimalBlocks.MultiplierWordLaws
