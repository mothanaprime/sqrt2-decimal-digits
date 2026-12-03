import Mathlib.Tactic

namespace DecimalBlocks.PellNineHarmonics

/-- Pointwise major charge. Here u is the centered cosine, c is the
endpoint cosine, w is 1 - cos(2 pi B x), and p is the degree B-1 test. -/
theorem pointwise (u c w p : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (hu : -1 ≤ u) (hw : 0 ≤ w) (hw' : w ≤ 2)
    (hp : p ≤ 2/(1-c)) (he : (u-c)*p = w)
    (edge : u = c → p = 0) :
    w + (1+c)*p ≤ if c < u then 4/(1-c) else 0 := by
  split
  · have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+c by linarith)
    have hi : 2 + (1+c)*(2/(1-c)) = 4/(1-c) := by
      have hn : 1-c ≠ 0 := by linarith
      field_simp [hn]
      ring
    linarith
  · have hn : p ≤ 0 := by
      rcases lt_or_eq_of_le (show u ≤ c by linarith) with h|h
      · by_contra hn
        have := mul_neg_of_neg_of_pos (show u-c < 0 by linarith) (lt_of_not_ge hn)
        linarith
      · exact (edge h).le
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+u by linarith) hn]

/-- Finite-window implication after summing the pointwise major charge.
The resonant average is controlled with a 6/M boundary allowance. -/
theorem ninth (c h p M : ℝ) (hc : 0 < c) (hc' : c ≤ 95106/100000)
    (hh : 0 ≤ h) (hp : 0 ≤ p)
    (ine : 1-(1+(1+c)*(2/(1-c)))*h-6/M ≤ (4/(1-c))*p) :
    1-81*h-6/M ≤ 82*p := by
  have hb : 0 < 1-c := by linarith
  have h1 : 1+(1+c)*(2/(1-c)) ≤ 81 := by
    rw [← mul_div_assoc]
    have ht : (1+c)*2/(1-c) ≤ 80 := (div_le_iff₀ hb).mpr (by linarith)
    linarith
  have h2 : 4/(1-c) ≤ 82 := (div_le_iff₀ hb).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_right h1 hh, mul_le_mul_of_nonneg_right h2 hp]

/-- The counterexample orbit consists of the nine residues congruent to 2
modulo 9 in [0,81). Their first digits avoid seven. -/
theorem orbit (i : Fin 9) :
    ((10*(2+9*i.val))%81)%9=2 ∧ (10*(2+9*i.val))/81 ≠ 7 := by
  revert i
  decide

theorem abel (a d u v : ℝ) :
    let h := (u+v)/2
    (a+2*d-u-v)^2-2*(a+d-u)^2+a^2-2*d^2 =
      (u-v)*(2*a+2*d-u-h)-2*h*(2*d-h) := by
  dsimp
  ring

end DecimalBlocks.PellNineHarmonics
