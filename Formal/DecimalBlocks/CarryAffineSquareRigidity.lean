import Mathlib.Tactic

namespace DecimalBlocks.CarryAffineSquareRigidity

/-- The constant block is subtracted at the integer coefficient too. -/
theorem shifted (X A m : ℚ) :
    X + A/99 - m/(1-1/100) = X + (A-100*m)/99 := by ring

theorem squareZero (X p q : ℚ) (hq : q ≠ 0) :
    q*(X+p/q)^2-2*p*(X+p/q)+p^2/q-q*X^2=0 := by
  field_simp
  ring

/-- T is the scaled integral carry q*T_j. Here q divides 99. -/
theorem preserve (T Q p q : ℤ) (hd : q ∣ 99)
    (h : q ∣ T-p^2) : q ∣ (100*T+q*Q)-p^2 := by
  rw [show 100*T+q*Q-p^2 = 99*T+q*Q+(T-p^2) by ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hd T) (dvd_mul_right q Q)) h

theorem nonzero (T p q : ℤ) (h : q ∣ T-p^2)
    (hp : ¬q ∣ p^2) : 1 ≤ |T| := by
  have ht : T ≠ 0 := by
    intro he
    subst T
    exact hp (by simpa using h)
  rw [le_abs]
  omega

theorem massStep (T V Q : ℤ) (h : V = 100*T+Q) :
    100*|T| ≤ |V|+|Q| := by
  have ha := abs_sub V Q
  rw [show V-Q=100*T by linarith, abs_mul] at ha
  simpa using ha

theorem bothSigns (P N H : ℝ) (h : H ≤ P+N) (hs : |P-N| ≤ H/2) :
    H/4 ≤ P ∧ H/4 ≤ N := by
  rw [abs_le] at hs
  constructor <;> linarith

end DecimalBlocks.CarryAffineSquareRigidity

namespace DecimalBlocks.CarryAffineSquareRigidity

/-- Normalized elimination in the large-jump branch of (12).
The constants in the two hypotheses have been absorbed in H and R. -/
theorem energyTradeoff (N H J R : ℝ)
    (hn : 0 < N) (hh : 0 < H) (hr : 0 ≤ R)
    (hcov : N ≤ H*J) (hen : J^3 ≤ H*N*R^2) : N ≤ H^2*R := by
  have h1 := pow_le_pow_left₀ hn.le hcov 3
  have h2 := mul_le_mul_of_nonneg_left hen (pow_nonneg hh.le 3)
  have h3 : N * N^2 ≤ N * (H^2*R)^2 := by nlinarith only [h1,h2]
  have h4 := le_of_mul_le_mul_left h3 hn
  nlinarith [show 0 ≤ H^2*R by positivity]

end DecimalBlocks.CarryAffineSquareRigidity
