import Mathlib

namespace DecimalBlocks.CarryAbelSpikes

/-- Odd residues below the larger cutoff have the second label. -/
theorem odd_label (u v k : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 1)
    (ha : |40*u-56*v+99*k| < 59) (ho : (40*u-56*v+99*k)%2 = 1) :
    v = 1 := by
  rw [abs_lt] at ha
  have f : (u=0 ∧ v=0) ∨ (u=1 ∧ v=0) ∨ (u=0 ∧ v=1) := by omega
  rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem exact_label (u v k : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 1)
    (ha : |40*u-56*v+99*k| < 56) :
    (40*u-56*v+99*k)%2 = v := by
  rw [abs_lt] at ha
  have f : (u=0 ∧ v=0) ∨ (u=1 ∧ v=0) ∨ (u=0 ∧ v=1) := by omega
  rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

/-- A one-step inequality controlling spikes without bounding their heights. -/
theorem spike_step (j b x y : ℝ) (hj : 0 ≤ j) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (j+x)*y ≤ (j+x)*(b+y) - j*b ∧ (j+x)^2 - j^2 ≤ 2*(j+x) := by
  constructor
  · nlinarith
  · nlinarith [mul_nonneg hj (sub_nonneg.mpr hx'),mul_nonneg hx (sub_nonneg.mpr hx')]

/-- Numerical loss in the two-sided Abel estimate. -/
theorem loss (L : ℝ) (hl : L ≤ 2+8/99) :
    4*L+808/99 ≤ 1632/99 := by linarith

theorem drift (t prev L c b : ℝ) (hl : 0 < L) (ht : 0 < t)
    (h : t*(c-t)/2 ≤ (t-prev)*L + t*b/2)
    (gap : t < c-b) : prev < t := by
  by_contra! he
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hl.le,
    mul_pos ht (sub_pos.mpr gap)]

end DecimalBlocks.CarryAbelSpikes

namespace DecimalBlocks.CarryAbelSpikes

/-- Finite discounted comparison. The term at the cutoff is kept. -/
theorem discounted (z : ℝ) (hz : 0 ≤ z) 
    (a P : ℕ → ℝ) (h0 : P 0 = 0)
    (ha : ∀ i, a i ≤ P (i+1) - P i) (n : ℕ) :
    (∑ i ∈ Finset.range n, z^i * a i) ≤
      (1-z)*(∑ i ∈ Finset.range n, z^i * P (i+1)) + z^n * P n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
    linarith [mul_le_mul_of_nonneg_left (ha n) (pow_nonneg hz n)]

/-- Iterating backwards along z, z², z⁴, ... below a fixed gap. -/
theorem iterate_gap (t : ℕ → ℝ) (q cut : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (pos : ∀ n, 0 ≤ t n) (init : t 0 < cut)
    (step : ∀ n, t n < cut → t (n+1) ≤ q*t n) (n : ℕ) :
    t n < cut ∧ t n ≤ q^n*t 0 := by
  induction n with
  | zero => simpa using init
  | succ n ih =>
    have h := step n ih.1
    constructor
    · exact lt_of_le_of_lt (h.trans (mul_le_of_le_one_left (pos n) hq')) ih.1
    · rw [pow_succ', mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left ih.2 hq)

end DecimalBlocks.CarryAbelSpikes
