import DecimalBlocks.AvoidanceMassRecurrence
import Mathlib.Tactic
import Mathlib.Data.Real.Irrational

namespace DecimalBlocks.PellResonanceDigits

/-- A nonzero signed base carry forces an exceptional rounding error on at least
one endpoint of its edge. -/
theorem adjacent_roundings {B : ℕ} {x : ℝ} {p q : ℤ} {e : ℝ}
    (he : ((B:ℝ) + 1)*e < 1) (hp : |(B:ℝ)*x - p| ≤ e)
    (hq : |x - q| ≤ e) : p = (B:ℤ)*q := by
  rw [abs_le] at hp hq
  have h₁ := mul_le_mul_of_nonneg_left hq.1 (Nat.cast_nonneg (α := ℝ) B)
  have h₂ := mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg (α := ℝ) B)
  have hl : (-1 : ℝ) < ((p - (B:ℤ)*q : ℤ) : ℝ) := by push_cast; nlinarith
  have hr : ((p - (B:ℤ)*q : ℤ) : ℝ) < 1 := by push_cast; nlinarith
  have hl' : (-1 : ℤ) < p - (B:ℤ)*q := by exact_mod_cast hl
  have hr' : p - (B:ℤ)*q < 1 := by exact_mod_cast hr
  omega

/-- Telescoping the signed carries exactly recovers the integer, including
the unrestricted coefficient above the observed block. -/
theorem signed_expansion (B : ℤ) (r : ℕ → ℤ) (m : ℕ) :
    r 0 = B^m * r m +
      ∑ j ∈ Finset.range m, B^j * (r j - B*r (j+1)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linear_combination ih

/-- No signed prefix can equal the main Pell term, including the full prefix.
This supplies the nonvanishing hypothesis of the logarithm estimate. -/
theorem pell_prefix_ne {d p : ℤ} (hd : d ≠ 0) (hp : p ≠ 0) (q S : ℤ) :
    (d : ℝ)*((p : ℝ) + q*√2) ≠ (2:ℝ)*√2*S := by
  intro h
  have he : (((2*S-d*q : ℤ) : ℝ))*√2 = ((d*p : ℤ) : ℝ) := by
    push_cast
    linarith only [h]
  by_cases hz : 2*S-d*q = 0
  · rw [hz] at he
    have hp' : ((d*p : ℤ) : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero hd hp
    simp only [Int.cast_zero, zero_mul] at he
    exact hp' he.symm
  · exact (irrational_sqrt_two.intCast_mul hz).ne_int _ he

/-- Iterating the three-logarithm gap inequality also controls the last gap
down to exponent zero. -/
theorem span_bound {s : ℕ} (T : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hstep : ∀ i < s, T (i+1) ≤ K*T i) : T s ≤ K^s*T 0 := by
  have aux : ∀ i ≤ s, T i ≤ K^i*T 0 := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      intro hn
      calc
        T (n+1) ≤ K*T n := hstep n (by omega)
        _ ≤ K*(K^n*T 0) := mul_le_mul_of_nonneg_left (ih (by omega)) hK
        _ = K^(n+1)*T 0 := by rw [pow_succ]; ring
  exact aux s (le_refl _)

open DecimalBlocks.AvoidanceMassRecurrence in
/-- Four safe cells loop into themselves and their images exhaust the image
of the entire safe set. The fixed gap (23/34,16/17) survives every depth. -/
theorem cyclic_images :
    image 0 = cut 0 1 7 34 ∧ image 3 = cut 3 11 11 32 ∧
    image 8 = cut 20 33 23 34 ∧ image 11 = cut 16 17 1 1 ∧
    (∀ i : Fin 12, ∃ j ∈ ([0,3,8,11] : List (Fin 12)),
      (image j).1 ≤ (image i).1 ∧ (image i).2 ≤ (image j).2) ∧
    (∀ j ∈ ([0,3,8,11] : List (Fin 12)),
      (image j).1 ≤ (cell j).1 ∧ (cell j).2 ≤ (image j).2) := by decide +kernel

end DecimalBlocks.PellResonanceDigits
