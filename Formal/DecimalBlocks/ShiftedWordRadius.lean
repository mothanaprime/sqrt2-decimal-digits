import Mathlib.Tactic

namespace DecimalBlocks.ShiftedWordRadius

/-- Two balls of radius r touching opposite endpoints have a prescribed center sum. -/
theorem endpoint_center_sum {a b left right r : ℝ}
    (lo : left-r=a) (hi : right+r=b) : left+right=a+b := by linarith

private theorem cycle (b d : ℕ) (s : ℝ) (z : ℤ)
    (step : (b:ℝ)^d*s=s+z) (j : ℕ) :
    ∃ v : ℤ, (b:ℝ)^(d*j)*s=s+v := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨z+(b:ℤ)^d*v,?_⟩
    rw [Nat.mul_succ, pow_add]
    push_cast
    linear_combination (b:ℝ)^d*hv+step

/-- A point which eventually maps to an integer can return to itself modulo one
at a positive time only if it is already an integer. -/
theorem integer_of_terminating_period {b k d : ℕ} {s : ℝ} (hd : 0<d)
    (terminates : ∃ a : ℤ, (b:ℝ)^k*s=a)
    (period : ∃ z : ℤ, (b:ℝ)^d*s=s+z) : ∃ v : ℤ, s=v := by
  obtain ⟨a,ha⟩ := terminates
  obtain ⟨z,hz⟩ := period
  obtain ⟨u,hu⟩ := cycle b d s z hz k
  have enough : k ≤ d*k := by simpa using Nat.mul_le_mul_right k hd
  have powForm : d*k = d*k-k+k := by omega
  conv_lhs at hu => rw [powForm,pow_add,mul_assoc,ha]
  refine ⟨(b:ℤ)^(d*k-k)*a-u, ?_⟩
  push_cast
  linarith only [hu]

theorem unique_time {b k : ℕ} {s x : ℝ}
    (terminates : ∃ a : ℤ, (b:ℝ)^k*s=a) (noninteger : ¬∃ z : ℤ, s=z)
    {i j : ℕ} (hi : ∃ a : ℤ, (b:ℝ)^i*x=s+a)
    (hj : ∃ a : ℤ, (b:ℝ)^j*x=s+a) : i=j := by
  wlog order : i≤j generalizing i j
  · exact (this hj hi (by omega)).symm
  by_contra ne
  have hd : 0<j-i := by omega
  obtain ⟨a,ha⟩ := hi
  obtain ⟨c,hc⟩ := hj
  apply noninteger (integer_of_terminating_period hd terminates ?_)
  refine ⟨c - (b:ℤ)^(j-i)*a,?_⟩
  conv_lhs at hc => rw [show j=(j-i)+i by omega,pow_add,mul_assoc,ha]
  push_cast
  linarith only [hc]

/-- Every available pair is a single orbit of center sums. -/
theorem finite_pair_budget {ι : Type*} [DecidableEq ι] (pairs : Finset ι)
    (times : Finset ℕ) (assign : ℕ → ι) (seed : ι → ℝ) (b k : ℕ) (s : ℝ)
    (terminates : ∃ a : ℤ, (b:ℝ)^k*s=a) (noninteger : ¬∃ z : ℤ, s=z)
    (valid : ∀ n ∈ times, assign n ∈ pairs)
    (hit : ∀ n ∈ times, ∃ a : ℤ, (b:ℝ)^n * seed (assign n)=s+a) :
    times.card ≤ pairs.card := by
  apply Finset.card_le_card_of_injOn assign valid
  intro i hi j hj same
  apply unique_time terminates noninteger (hit i hi)
  simp only [same]
  exact hit j hj

end DecimalBlocks.ShiftedWordRadius
