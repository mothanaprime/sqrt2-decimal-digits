import Mathlib.Tactic

/-! Rounding error and integer rigidity for overlapping forward and complement
readbacks. Here l is the width of a suffix cylinder, at most 1/100. -/

namespace DecimalBlocks.OverlappingReadback

/-- The deterministic error remaining after the two rounding errors and
the term -w/2 have been removed. -/
private theorem center_remainder {A w z l θ : ℝ}
    (hw : 2*A*l = w) (hl : 0 ≤ l) (hl' : l ≤ 1/100)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hθ : z ≤ θ) (hθ' : θ ≤ z+l) :
    |((2*A*z-z^2 + (2*A*(1-z-l)+(1-z-l)^2)-1)/2 - (A-θ)) + w/2|
      < 11/1000 := by
  have hprod : 0 ≤ (1-z)*l := mul_nonneg (by linarith) hl
  have hprod' : (1-z)*l ≤ l := by nlinarith [mul_nonneg hz hl]
  have hsq : l^2 ≤ 1/10000 := by nlinarith [mul_nonneg (show 0 ≤ 1/100 - l by linarith) (show 0 ≤ 1/100+l by linarith)]
  apply abs_lt.mpr
  constructor <;> nlinarith [sq_nonneg l]

/-- Each floor-plus-one has rounding error in (0,1]. The recovered center
is within 0.88 of the real center. -/
theorem readback_center {A w z l θ km kp : ℝ}
    (hw : 2*A*l = w) (hwlo : 28/100 ≤ w) (hwhi : w ≤ 29/100)
    (hl : 0 ≤ l) (hl' : l ≤ 1/100) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hθ : z ≤ θ) (hθ' : θ ≤ z+l)
    (hm : 0 < km-(2*A*z-z^2)) (hm' : km-(2*A*z-z^2) ≤ 1)
    (hp : 0 < kp-(2*A*(1-z-l)+(1-z-l)^2))
    (hp' : kp-(2*A*(1-z-l)+(1-z-l)^2) ≤ 1) :
    |(km+kp-1)/2 - (A-θ)| < 22/25 := by
  obtain ⟨lo, hi⟩ := abs_lt.mp (center_remainder hw hl hl' hz hz' hθ hθ')
  apply abs_lt.mpr
  constructor <;> linarith

/-- Checking both individual real widths improves 0.88 to 0.17. -/
theorem readback_center_two_widths {A w z l θ km kp : ℝ}
    (hw : 2*A*l = w) (hwhi : w ≤ 29/100)
    (hl : 0 ≤ l) (hl' : l ≤ 1/100) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hθ : z ≤ θ) (hθ' : θ ≤ z+l)
    (hm : 0 < km-(2*A*z-z^2)) (hm' : km-(2*A*z-z^2) ≤ w)
    (hp : 0 < kp-(2*A*(1-z-l)+(1-z-l)^2))
    (hp' : kp-(2*A*(1-z-l)+(1-z-l)^2) ≤ w+2*l) :
    |(km+kp-1)/2 - (A-θ)| < 17/100 := by
  obtain ⟨lo, hi⟩ := abs_lt.mp (center_remainder hw hl hl' hz hz' hθ hθ')
  apply abs_lt.mpr
  constructor <;> linarith

/-- The readback congruence H ≡ Q mod 10 supplies the integer representative. -/
theorem residual_of_readback {A H Q u : ℝ} (k : ℤ)
    (hread : H-Q=10*(k:ℝ)) (hcenter : |H-(A-u)| < 22/25) :
    |(A-(Q+u))/10-(k:ℝ)| < 11/125 := by
  obtain ⟨lo, hi⟩ := abs_lt.mp hcenter
  apply abs_lt.mpr
  constructor <;> linarith

/-- At two consecutive passing rows the integer representatives must scale
by ten because their discrepancy has absolute value less than one. -/
theorem adjacent_representatives {y : ℝ} {a b : ℤ}
    (ha : |y-(a:ℝ)| < 11/125) (hb : |10*y-(b:ℝ)| < 11/125) :
    b = 10*a := by
  obtain ⟨a₁, a₂⟩ := abs_lt.mp ha
  obtain ⟨b₁, b₂⟩ := abs_lt.mp hb
  have low : (-1:ℝ) < (b:ℝ)-10*(a:ℝ) := by linarith
  have high : (b:ℝ)-10*(a:ℝ) < 1 := by linarith
  have ilow : (-1:ℤ) < b-10*a := by exact_mod_cast low
  have ihigh : b-10*a < 1 := by exact_mod_cast high
  omega

/-- In a run indexed from zero through L every representative is determined
by the first. The integer factor also determines the sign of the error. -/
theorem representatives_on_run (L : ℕ) (y : ℝ) (k : ℕ → ℤ)
    (good : ∀ j ≤ L, |(10:ℝ)^j*y-(k j:ℝ)| < 11/125) :
    ∀ j ≤ L, k j = (10:ℤ)^j * k 0 := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ L := by omega
    have next : |10*((10:ℝ)^j*y)-(k (j+1):ℝ)| < 11/125 := by
      simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using good (j+1) hj
    rw [adjacent_representatives (good j hj') next, ih hj', pow_succ]
    ring

/-- L+1 consecutive successful rows control the entire block after scaling
by its full decimal length. -/
theorem scaled_error_on_run (L : ℕ) (y : ℝ) (k : ℕ → ℤ)
    (good : ∀ j ≤ L, |(10:ℝ)^j*y-(k j:ℝ)| < 11/125) :
    |(10:ℝ)^(L+1)*(y-(k 0:ℝ))| < 22/25 := by
  have h := good L le_rfl
  rw [representatives_on_run L y k good L le_rfl] at h
  push_cast at h
  rw [show (10:ℝ)^(L+1)*(y-(k 0:ℝ)) = 10*(10^L*y-10^L*(k 0:ℝ)) by ring, abs_mul]
  norm_num
  linarith

end DecimalBlocks.OverlappingReadback
