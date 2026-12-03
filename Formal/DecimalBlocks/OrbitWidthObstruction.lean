import DecimalBlocks.ForcingCriterion
import Mathlib.Tactic

namespace DecimalBlocks.OrbitWidth

private theorem shiftDigit {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    decimalTail x (n+1) = 10*decimalTail x n - (decimalDigit x n : ℝ) := by
  rw [decimalTail_step, decimalDigit_eq_tail_floor hx, Int.fract]
  have h : 0 ≤ 10*decimalTail x n := mul_nonneg (by norm_num) (Int.fract_nonneg _)
  rw [← Int.natCast_floor_eq_floor h]
  push_cast
  rfl

/-- A binary digit sequence with no adjacent ones lies in [0,10/99] at every shift. -/
theorem golden_tail_bound {x : ℝ} (hx : 0 ≤ x)
    (binary : ∀ n, decimalDigit x n ≤ 1)
    (separate : ∀ n, decimalDigit x n = 1 → decimalDigit x (n+1) = 0) (n : ℕ) :
    decimalTail x n ≤ 10/99 := by
  have two (i : ℕ) : 100*decimalTail x i - 10 ≤ decimalTail x (i+2) := by
    rw [show i+2=i+1+1 by omega, shiftDigit hx, shiftDigit hx i]
    by_cases hi : decimalDigit x i=1
    · rw [hi,separate _ hi]; push_cast; linarith
    · have hz : decimalDigit x i=0 := by have := binary i; omega
      have hb : (decimalDigit x (i+1) : ℝ) ≤ 1 := by exact_mod_cast binary (i+1)
      rw [hz]; push_cast; linarith
  by_contra! bad
  let d := decimalTail x n - 10/99
  have hd : 0<d := by dsimp [d]; linarith
  have grow (j : ℕ) : (100:ℝ)^j*d ≤ decimalTail x (n+2*j) - 10/99 := by
    induction j with
    | zero => simp [d]
    | succ j ih =>
      rw [pow_succ, Nat.mul_succ, ← Nat.add_assoc]
      linarith [two (n+2*j)]
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/d) (by norm_num : (1:ℝ)<100)
  have large := (div_lt_iff₀ hd).mp hj
  have small : decimalTail x (n+2*j)<1 := Int.fract_lt_one _
  have impossible := large.trans_le (grow j)
  linarith only [small,impossible]

private theorem samePrefix {x : ℝ} (hx : 0 ≤ x) (i j k : ℕ)
    (same : ∀ t<k, decimalDigit x (i+t) = decimalDigit x (j+t)) :
    decimalTail x (i+k) - decimalTail x (j+k) =
      (10:ℝ)^k * (decimalTail x i - decimalTail x j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (fun t ht => same t (by omega))
    rw [Nat.add_succ,Nat.add_succ,shiftDigit hx,shiftDigit hx,same k (by omega),pow_succ]
    linarith only [h]

/-- At two starts with tails more than 1/10 apart, the comparison gives
patterns 1u1 and 0u0, with the same middle at the two specified starts. -/
theorem pair_of_wide_tails {x : ℝ} (hx : 0 ≤ x)
    (binary : ∀ n, decimalDigit x n ≤ 1) (i j : ℕ)
    (wide : 1/10 < decimalTail x i - decimalTail x j) :
    decimalDigit x i=1 ∧ decimalDigit x j=0 ∧
      ∃ k : ℕ, (∀ t<k, decimalDigit x (i+1+t)=decimalDigit x (j+1+t)) ∧
        decimalDigit x (i+1+k)=1 ∧ decimalDigit x (j+1+k)=0 := by
  classical
  have nonneg (n : ℕ) : 0 ≤ decimalTail x n := Int.fract_nonneg _
  have ltOne (n : ℕ) : decimalTail x n < 1 := Int.fract_lt_one _
  have first : decimalDigit x i = 1 ∧ decimalDigit x j = 0 := by
    have hh := shiftDigit hx i
    have hl := shiftDigit hx j
    have bigger : (decimalDigit x j:ℝ)<decimalDigit x i := by
      linarith [nonneg (j+1),ltOne (i+1)]
    have : decimalDigit x j < decimalDigit x i := by exact_mod_cast bigger
    have := binary i
    omega
  refine ⟨first.1,first.2,?_⟩
  let d := decimalTail x (i+1) - decimalTail x (j+1)
  have hd : 0<d := by
    dsimp [d]; rw [shiftDigit hx,shiftDigit hx,first.1,first.2]; push_cast; linarith
  have diff : ∃ k, decimalDigit x (i+1+k) ≠ decimalDigit x (j+1+k) := by
    by_contra! all
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/d) (by norm_num : (1:ℝ)<10)
    have large := (div_lt_iff₀ hd).mp hk
    have h := samePrefix hx (i+1) (j+1) k (fun t _ => all t)
    change _ = (10:ℝ)^k*d at h
    linarith [nonneg (j+1+k),ltOne (i+1+k)]
  let k := Nat.find diff
  have mid (t : ℕ) (ht : t<k) : decimalDigit x (i+1+t)=decimalDigit x (j+1+t) := by
    exact Classical.not_not.mp (Nat.find_min diff ht)
  refine ⟨k,mid,?_⟩
  have hn := Nat.find_spec diff
  change decimalDigit x (i+1+k) ≠ decimalDigit x (j+1+k) at hn
  have h := samePrefix hx (i+1) (j+1) k mid
  have pos' : 0 < decimalTail x (i+1+k) - decimalTail x (j+1+k) := by
    rw [h]; exact mul_pos (by positivity) hd
  have order : decimalDigit x (j+1+k) ≤ decimalDigit x (i+1+k) := by
    by_contra! wrong
    have large : (decimalDigit x (i+1+k) : ℝ)+1 ≤ decimalDigit x (j+1+k) := by
      exact_mod_cast (show decimalDigit x (i+1+k)+1 ≤ _ by omega)
    have hh := shiftDigit hx (i+1+k)
    have hl := shiftDigit hx (j+1+k)
    linarith [nonneg (j+1+k+1),ltOne (i+1+k+1)]
  have := binary (i+1+k)
  omega

/-- For a witnessed pair with k middle digits, the excess over 1/10
lies between (89/99)·10^(-k-2) and (109/99)·10^(-k-2). -/
theorem excess_of_pair {x : ℝ} (hx : 0≤x) (binary : ∀ n, decimalDigit x n ≤ 1)
    (separate : ∀ n, decimalDigit x n = 1 → decimalDigit x (n+1) = 0) (i j k : ℕ)
    (hi : decimalDigit x i=1) (hj : decimalDigit x j=0)
    (mid : ∀ t<k, decimalDigit x (i+1+t)=decimalDigit x (j+1+t))
    (lastI : decimalDigit x (i+1+k)=1) (lastJ : decimalDigit x (j+1+k)=0) :
    let z := (10:ℝ)^(k+2) * (decimalTail x i-decimalTail x j-1/10)
    89/99 ≤ z ∧ z ≤ 109/99 := by
  have h := samePrefix hx (i+1) (j+1) k mid
  rw [shiftDigit hx i,shiftDigit hx j,hi,hj] at h
  push_cast at h
  have a := shiftDigit hx (i+1+k)
  have b := shiftDigit hx (j+1+k)
  rw [lastI] at a
  rw [lastJ] at b
  push_cast at a b
  have identical : (10:ℝ)^(k+2) * (decimalTail x i-decimalTail x j-1/10) =
      1+decimalTail x (i+1+k+1)-decimalTail x (j+1+k+1) := by
    rw [pow_add]; norm_num
    linarith only [h,a,b]
  dsimp only
  rw [identical]
  have ab := golden_tail_bound hx binary separate (i+1+k+1)
  have bb := golden_tail_bound hx binary separate (j+1+k+1)
  have na : 0 ≤ decimalTail x (i+1+k+1) := Int.fract_nonneg _
  have nb : 0 ≤ decimalTail x (j+1+k+1) := Int.fract_nonneg _
  constructor <;> linarith

end DecimalBlocks.OrbitWidth
