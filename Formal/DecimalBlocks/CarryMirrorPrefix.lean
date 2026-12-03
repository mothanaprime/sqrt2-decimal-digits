import Mathlib

namespace DecimalBlocks.CarryMirrorPrefix

open Finset

/-- At the first failed linear envelope allow an extra unit for the last hit. -/
theorem pair_upper (n : ℕ) (s k : ℕ → ℝ) (b c : ℝ)
    (hs : ∀ i < n, 0 ≤ s i)
    (hk : ∀ j ≤ n, k j ≤ c*j + b)
    (mass : ∑ i ∈ range n, s i = k n)
    (moment : ∑ i ∈ range n, s i * ((n-i : ℕ) : ℝ) =
      ∑ j ∈ range n, k (j+1)) :
    ∑ i ∈ range n, s i * k (n-i) ≤
      c * (∑ j ∈ range n, k (j+1)) + b * k n := by
  calc
    _ ≤ ∑ i ∈ range n, s i * (c*((n-i : ℕ) : ℝ) + b) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (hk _ (Nat.sub_le _ _)) (hs i (mem_range.mp hi))
    _ = _ := by
      rw [← moment, ← mass, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intros
      ring

theorem first_moment (s k : ℕ → ℝ) (mass : ∀ n, ∑ i ∈ range n, s i = k n)
    (n : ℕ) : ∑ i ∈ range n, s i * ((n-i : ℕ) : ℝ) =
      ∑ j ∈ range n, k (j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (f := fun j => k (j+1)), ← mass (n+1),
        sum_range_succ (f := s), ← ih]
    have h : (∑ i ∈ range n, s i * ((n+1-i : ℕ) : ℝ)) =
        (∑ i ∈ range n, s i * ((n-i : ℕ) : ℝ)) + ∑ i ∈ range n, s i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i hi
      have hi' := mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega, Nat.cast_add, Nat.cast_one]
      ring
    rw [h, show n+1-n = 1 by omega, Nat.cast_one]
    ring

/-- c = 16/99. The pair budget and the stopped envelope give
  area ≤ 99 B n / 4, with both sources of error at most B n. -/
theorem area_bound (P A B n : ℝ)
    (lo : 16*A ≤ 99*(P+B*n)) (hi : 99*P ≤ 8*A+99*B*n) :
    4*A ≤ 99*B*n := by linarith

theorem no_crossing (A B n k : ℝ) (hn : 0 < n)
    (hl : 8000*B < n) (hk : 8*n ≤ 99*k)
    (ha : k^2 ≤ 2*A) (hu : 4*A ≤ 99*B*n) : False := by
  have h : (8*n)^2 ≤ (99*k)^2 := by
    exact pow_le_pow_left₀ (by linarith) hk 2
  nlinarith [mul_lt_mul_of_pos_right hl hn]

theorem small_root (x e : ℝ) (hx : 0 ≤ x) (hs : x ≤ 8/99)
    (he : |x*(x-16/99)| ≤ e) : 8*x ≤ 99*e := by
  have h := (abs_le.mp he).1
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hs)]

theorem radial_choice (c d p : ℝ) (hc : 0 < c) (hd : 0 ≤ d)
    (h : c/2 ≤ d → c^2/4 ≤ p)
    (h' : d*|d-c| ≤ p) : c*d ≤ 8*p := by
  rcases le_total d (c/2) with h1|h1
  · have a := neg_le_abs (d-c)
    nlinarith [mul_le_mul_of_nonneg_left a hd]
  rcases le_total d (2*c) with h2|h2
  · nlinarith [h h1, mul_le_mul_of_nonneg_left h2 hc.le]
  · nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (d-c)) hd,
      mul_le_mul_of_nonneg_left h2 hd]

/-- Either possible sign of the eventual imbalance pays for twice the larger count. -/
theorem history_bound (u v b : ℝ)
    (hp : u ≤ v → 360*(u+v)+1000*(v-u) ≤ b)
    (hn : v ≤ u → 360*(u+v)+600*(u-v) ≤ b) :
    720 * max u v ≤ b := by
  rcases le_total u v with h|h
  · rw [max_eq_right h]
    linarith [hp h]
  · rw [max_eq_left h]
    linarith [hn h]

theorem history_floor (u v b : ℝ) (hv : 50082 ≤ v)
    (h : 720 * max u v ≤ b) : 36059040 ≤ b := by
  linarith [le_max_right u v]

end DecimalBlocks.CarryMirrorPrefix
