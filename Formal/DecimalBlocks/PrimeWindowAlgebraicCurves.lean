import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowAlgebraicCurves

/-- Two one-sided estimates bound the full central span by four times
the local width, as soon as the additive error is small enough. -/
theorem local_span {a u v z A W : ℕ}
    (hau : a ≤ u) (huv : u ≤ v) (hvz : v ≤ z)
    (right : z - u ≤ A * (v - u) + W)
    (left : v - a ≤ A * (v - u) + W)
    (large : 4 * W < z - a) :
    z - a ≤ (4 * A) * (v - u) := by
  rw [Nat.mul_assoc]
  omega

/-- Count the gaps of a strictly increasing integer sequence from windows
of l gaps. The same bound holds for arbitrarily large endpoint values.
The additive term allows the strip width to vary. -/
theorem count_from_two_ends (x : ℕ → ℕ) (hx : StrictMono x)
    {m l A W : ℕ} (hl : 0 < l)
    (right : ∀ i, i + l ≤ m →
      x m - x i ≤ A * (x (i+l) - x i) + W)
    (left : ∀ i, i + l ≤ m →
      x (i+l) - x 0 ≤ A * (x (i+l) - x i) + W) :
    m ≤ max (4 * W) ((4 * A + 1) * l) := by
  have gap : ∀ n : ℕ, x 0 + n ≤ x n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have inc := hx (Nat.lt_succ_self n)
      exact Nat.succ_le_of_lt (ih.trans_lt inc)
  by_cases small : x m - x 0 ≤ 4 * W
  · exact (show m ≤ 4 * W by have := gap m; omega).trans (le_max_left _ _)
  have large : 4 * W < x m - x 0 := by omega
  have pack (j : ℕ) (hj : j * l ≤ m) :
      j * (x m - x 0) ≤ (4 * A) * (x (j*l) - x 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul] at hj ⊢
      have prev := ih (show j*l ≤ m by omega)
      have h₁ := hx.monotone (Nat.zero_le (j*l))
      have h₂ := hx.monotone (Nat.le_add_right (j*l) l)
      have each := local_span h₁ h₂ (hx.monotone hj)
        (right _ hj) (left _ hj) large
      have telescope : x (j*l) - x 0 + (x (j*l+l) - x (j*l)) =
          x (j*l+l) - x 0 := by omega
      calc
        _ ≤ (4 * A) * (x (j*l) - x 0) +
            (4 * A) * (x (j*l+l) - x (j*l)) := add_le_add prev each
        _ = _ := by rw [← Nat.mul_add, telescope, Nat.add_mul, Nat.one_mul]
  have hlast := Nat.div_mul_le_self m l
  have hspan : x ((m/l)*l) - x 0 ≤ x m - x 0 := by
    exact Nat.sub_le_sub_right (hx.monotone hlast) _
  have bound := (pack (m/l) hlast).trans (Nat.mul_le_mul_left (4*A) hspan)
  have blocks : m/l ≤ 4*A := Nat.le_of_mul_le_mul_right bound (by omega)
  have final₁ : m < (4*A+1)*l :=
    (Nat.div_lt_iff_lt_mul hl).mp (by omega)
  exact final₁.le.trans (le_max_right _ _)

/-- Carrying higher digits does not alter the exact divisibility depth
of the first nonzero digit, even when the base is composite. -/
theorem exact_depth_of_leading_term {B u z : ℤ} {a h v : ℕ}
    (hB : B ≠ 0) (hv : v < h)
    (low : B^v ∣ u) (first : ¬B^(v+1) ∣ u) :
    B^(a+v) ∣ B^a*(u+B^h*z) ∧
      ¬B^(a+(v+1)) ∣ B^a*(u+B^h*z) := by
  have higher : B^(v+1) ∣ B^h*z := (pow_dvd_pow B hv).mul_right z
  rw [pow_add, pow_add, mul_dvd_mul_iff_left (pow_ne_zero a hB),
    mul_dvd_mul_iff_left (pow_ne_zero a hB)]
  constructor
  · exact dvd_add low (((pow_dvd_pow B (Nat.le_succ v)).trans higher))
  · intro bad
    exact first ((dvd_add_left higher).mp bad)

/-- Two descriptions of the same fixed integer by a leading digit and a
tail in base B force the same exponent in the reverse branch. -/
theorem reverse_exponent_unique {B u z₁ z₂ : ℤ} {s h₁ h₂ v : ℕ}
    (hB : B ≠ 0) (hs : 0 < s) (hv₁ : v < h₁) (hv₂ : v < h₂)
    (low : B^v ∣ u) (first : ¬B^(v+1) ∣ u)
    (same : B^(s*h₁)*(u+B^h₁*z₁) = B^(s*h₂)*(u+B^h₂*z₂)) :
    h₁ = h₂ := by
  have d₁ := exact_depth_of_leading_term (a := s*h₁) (z := z₁) hB hv₁ low first
  have d₂ := exact_depth_of_leading_term (a := s*h₂) (z := z₂) hB hv₂ low first
  rw [same] at d₁
  have eqmul : s*h₁ = s*h₂ := by
    rcases lt_trichotomy (s*h₁) (s*h₂) with lt | eq | gt
    · exact False.elim (d₁.2 ((pow_dvd_pow B (show s*h₁+(v+1) ≤ s*h₂+v by omega)).trans d₂.1))
    · exact eq
    · exact False.elim (d₂.2 ((pow_dvd_pow B (show s*h₂+(v+1) ≤ s*h₁+v by omega)).trans d₁.1))
  exact Nat.eq_of_mul_eq_mul_left hs eqmul

end DecimalBlocks.PrimeWindowAlgebraicCurves
