import Mathlib.Tactic

namespace DecimalBlocks.WeakSumsetEndpoints

/-- A real within 1/B of an integer has either the all-zero or the all-nine
block when B is a power of ten. No side condition on the perturbation is needed. -/
theorem endpoint_block (x : ℝ) (a B : ℤ) (hB : 1 ≤ B)
    (h : |(B:ℝ)*x - (B:ℝ)*a| < 1) :
    ⌊(B:ℝ)*x⌋ - B*⌊x⌋ = 0 ∨ ⌊(B:ℝ)*x⌋ - B*⌊x⌋ = B-1 := by
  have near := abs_lt.mp h
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hp : (0:ℝ) < B := by linarith
  by_cases e : x < (a:ℝ)
  · right
    have lo : (a:ℝ)-1 ≤ x := by
      by_contra! bad
      have hh := mul_lt_mul_of_pos_left bad hp
      nlinarith only [hh,hB',near.1]
    have flo : ⌊x⌋ = a-1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    have fhi : ⌊(B:ℝ)*x⌋ = B*a-1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      have hh := mul_lt_mul_of_pos_left e hp
      constructor <;> linarith
    rw [flo,fhi]
    ring
  · left
    have hi : x < (a:ℝ)+1 := by
      by_contra! bad
      have hh := mul_le_mul_of_nonneg_left bad hp.le
      nlinarith only [hh,hB',near.2]
    have flo : ⌊x⌋ = a := Int.floor_eq_iff.mpr ⟨by linarith,hi⟩
    have fhi : ⌊(B:ℝ)*x⌋ = B*a := by
      apply Int.floor_eq_iff.mpr
      push_cast
      exact ⟨mul_le_mul_of_nonneg_left (le_of_not_gt e) hp.le,by linarith⟩
    rw [flo,fhi]
    ring

def clipped (c : ℕ) : ℕ := if 0 < c then 1 else 0

def change (a b : ℕ) : ℕ := if a = b then 0 else 1

def ten (u : ℕ) : ℕ := if 10 ≤ u then 1 else 0

/-- A fall of a positive carry to zero has to be paid for by a coefficient ≥10. -/
theorem clipped_step (u d l r : ℕ) (row : u+r=d+10*l) :
    change (clipped l) (clipped r) + clipped l ≤ 2*ten u + clipped r := by
  unfold change clipped ten
  split_ifs <;> omega

open Finset

theorem clipped_variation (u d c : ℕ → ℕ) (row : ∀ i, u i+c (i+1)=d i+10*c i) (N : ℕ) :
    (∑ i ∈ range N, change (clipped (c i)) (clipped (c (i+1)))) + clipped (c 0) ≤
      2*(∑ i ∈ range N, ten (u i)) + clipped (c N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    have h := clipped_step (u n) (d n) (c n) (c (n+1)) (row n)
    omega

private theorem change_triangle (a b c : ℕ) : change a c ≤ change a b + change b c := by
  unfold change
  split_ifs <;> omega

private theorem interval_change (f : ℕ → ℕ) (n p : ℕ) :
    change (f n) (f (n+p)) ≤ ∑ j ∈ range p, change (f (n+j)) (f (n+j+1)) := by
  induction p with
  | zero => simp [change]
  | succ p ih =>
    rw [sum_range_succ]
    have h := change_triangle (f n) (f (n+p)) (f (n+p+1))
    change change (f n) (f (n+p+1)) ≤ _
    omega

private theorem shifted_sum_le (g : ℕ → ℕ) (M j p : ℕ) (hj : j ≤ p) :
    (∑ n ∈ range M, g (n+j)) ≤ ∑ n ∈ range (M+p), g n := by
  calc
    _ = ∑ n ∈ range M, g (j+n) := by simp_rw [Nat.add_comm _ j]
    _ ≤ ∑ n ∈ range (j+M), g n := by rw [sum_range_add]; omega
    _ ≤ _ := sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- Pairs of clipped carries p steps apart differ only over windows crossing
a transition. The bound is uniform over arbitrarily long all-zero digit runs. -/
theorem clipped_lag_variation (u d c : ℕ → ℕ) (row : ∀ i, u i+c (i+1)=d i+10*c i)
    (M p : ℕ) :
    (∑ n ∈ range M, change (clipped (c n)) (clipped (c (n+p)))) ≤
      p * (2*(∑ i ∈ range (M+p), ten (u i)) + 1) := by
  let f := fun n => clipped (c n)
  let g := fun n => change (f n) (f (n+1))
  have cv := clipped_variation u d c row (M+p)
  have hend : clipped (c (M+p)) ≤ 1 := by unfold clipped; split_ifs <;> omega
  have cap : (∑ i ∈ range (M+p), g i) ≤ 2*(∑ i ∈ range (M+p), ten (u i)) + 1 := by
    change (∑ i ∈ range (M+p), change (clipped (c i)) (clipped (c (i+1)))) ≤ _
    omega
  calc
    _ ≤ ∑ n ∈ range M, ∑ j ∈ range p, g (n+j) :=
      sum_le_sum fun n _ => interval_change f n p
    _ = ∑ j ∈ range p, ∑ n ∈ range M, g (n+j) := sum_comm
    _ ≤ ∑ _j ∈ range p, (2*(∑ i ∈ range (M+p), ten (u i)) + 1) :=
      sum_le_sum fun j hj => (shifted_sum_le g M j p (mem_range.mp hj).le).trans cap
    _ = _ := by simp

end DecimalBlocks.WeakSumsetEndpoints
