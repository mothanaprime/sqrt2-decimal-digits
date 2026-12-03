import Mathlib.Tactic

namespace DecimalBlocks.PellHarmonicThreshold

/-- The interpolation loss uses the upper bound 1040 on the absolute
second derivative, a mesh of 1/100000 and the standard chord inequality. -/
theorem chord_cost (t loss : ℝ)
    (h : loss ≤ (1040 / 2) * t * (1-t) * ((1:ℝ)/100000)^2) :
    loss ≤ (13000:ℝ)/10^12 := by
  nlinarith [sq_nonneg (t - 1/2)]

/-- Interpolation of the two vertex bounds on a cell where the digit
indicator is constant in the interior. The potential difference is affine. -/
theorem cell (t a b phi psi score loss target charge : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : target + a + phi + loss ≤ charge)
    (hb : target + b + psi + loss ≤ charge)
    (hs : score ≤ (1-t)*a + t*b + loss) :
    target + score + ((1-t)*phi+t*psi) ≤ charge := by
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'),
            mul_le_mul_of_nonneg_left hb ht]

/-- Sum of potential differences over a finite orbit. -/
theorem telescope (g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (g (i+1) - g i)) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Count after replacing the true phase by the Pell phase and dropping
the potential, then bounding the directed score by nine Fourier means. -/
theorem test (m a score pell h jump : ℝ)
    (h0 : 0.0358636*m + score + jump ≤ (6/5)*a)
    (h1 : -0.21 ≤ jump)
    (h2 : pell - score ≤ (2*(22/7)*9)*0.006/9)
    (h3 : -m*h ≤ pell) :
    0.0358636*m + pell - 1/4 ≤ (6/5)*a ∧
    m*(0.0358636-h) - 1/4 ≤ (6/5)*a := by
  constructor <;> linarith

end DecimalBlocks.PellHarmonicThreshold
