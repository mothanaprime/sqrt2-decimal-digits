import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.GeomSum
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowMechanical

open Finset

/-- Decimal repunit as an integer. -/
def rep (n : ℕ) : ℤ := ∑ j ∈ range n, (10:ℤ)^j

theorem rep_scale (n : ℕ) : rep n * 9 = (10:ℤ)^n-1 := by
  simpa [rep] using geom_sum_mul (10:ℤ) n

theorem rep_product (h v : ℕ) :
    rep h * (∑ j ∈ range v, (10:ℤ)^(h*j)) = rep (h*v) := by
  have geom := geom_sum_mul ((10:ℤ)^h) v
  simp only [← pow_mul] at geom
  have scaled : (rep h * ∑ j ∈ range v, (10:ℤ)^(h*j)) * 9 =
      rep (h*v) * 9 := by
    calc
      _ = (∑ j ∈ range v, (10:ℤ)^(h*j)) * (rep h * 9) := by ring
      _ = _ := by rw [rep_scale, rep_scale, geom]
  linarith

/-- When hv = 1 modulo s, the geometric mask is a multiplicative inverse
of the h-digit repunit modulo the s-digit repunit. -/
theorem rep_mask_inverse {s h v w : ℕ} (hw : h*v=1+s*w) :
    rep s ∣ rep h * (∑ j ∈ range v, (10:ℤ)^(h*j)) - 1 := by
  rw [rep_product, hw]
  use 10 * ∑ j ∈ range w, (10:ℤ)^(s*j)
  have hstep : rep (1+s*w) = 1 + 10*rep (s*w) := by
    have ha := rep_scale (1+s*w)
    have hb := rep_scale (s*w)
    rw [pow_add, pow_one] at ha
    linarith
  rw [hstep, ← rep_product s w]
  ring

/-- Reducing a decimal exponent modulo s preserves its value modulo the repunit. -/
theorem rotated_power (s n : ℕ) :
    (10:ℤ)^n ≡ (10:ℤ)^(n%s) [ZMOD rep s] := by
  have h : (10:ℤ)^s ≡ 1 [ZMOD rep s] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-9, by linarith [rep_scale s]⟩
  have hh := (h.pow (n/s)).mul (Int.ModEq.refl ((10:ℤ)^(n%s)))
  simpa [← pow_mul, ← pow_add, Nat.div_add_mod] using hh

/-- An input cylinder whose affine image has length less than one output cell
meets at most two consecutive cells before the final reduction modulo the base. -/
theorem adjacent_output_cells {x y : ℝ} (lo : x ≤ y) (hi : y-x < 1) :
    ⌊y⌋ = ⌊x⌋ ∨ ⌊y⌋ = ⌊x⌋ + 1 := by
  have lower := Int.floor_mono lo
  have fy := Int.floor_le y
  have fx := Int.lt_floor_add_one x
  have upper : (⌊y⌋ : ℝ) < (⌊x⌋ : ℝ) + 2 := by linarith
  have upper' : ⌊y⌋ < ⌊x⌋ + 2 := by exact_mod_cast upper
  omega

/-- Number of high digits in a mechanical segment of specified length. -/
def bit (s v j : ℕ) : ℕ := ((j+1)*v)/s - (j*v)/s

theorem segment_count (s v a n : ℕ) :
    (∑ j ∈ range n, bit s v (a+j)) = ((a+n)*v)/s - (a*v)/s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h₁ : a*v/s ≤ (a+n)*v/s :=
      Nat.div_le_div_right (Nat.mul_le_mul_right v (by omega))
    have h₂ : (a+n)*v/s ≤ (a+n+1)*v/s :=
      Nat.div_le_div_right (Nat.mul_le_mul_right v (by omega))
    change ((a+n)*v/s - a*v/s) + ((a+n+1)*v/s - (a+n)*v/s) =
      ((a+(n+1))*v/s - a*v/s)
    rw [← Nat.add_assoc a n 1]
    omega

theorem segment_two_counts {s : ℕ} (hs : 0<s) (v a n : ℕ) :
    let count := ∑ j ∈ range n, bit s v (a+j)
    count = n*v/s ∨ count = n*v/s+1 := by
  dsimp only
  rw [segment_count, Nat.add_mul, Nat.add_div hs]
  split <;> simp [Nat.add_assoc]

end DecimalBlocks.PrimeWindowMechanical
