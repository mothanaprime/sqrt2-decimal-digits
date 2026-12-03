import Mathlib

namespace DecimalBlocks.MovingRecurrence

theorem box_count (p D L : ℕ) (hl : 0 < L) (h : 10*(p+1)*D ≤ L) :
    (1+2*(2*p+1)*D*L)^p < (L+1)^(2*p+1) := by
  have h1 : 2*(2*p+1)*D ≤ L := by nlinarith
  have h2 : 1+2*(2*p+1)*D*L ≤ (L+1)^2 := by
    nlinarith [Nat.mul_le_mul_right L h1]
  rw [pow_succ, pow_mul]
  exact lt_of_le_of_lt (Nat.pow_le_pow_left h2 p)
    (lt_mul_of_one_lt_right (by positivity) (by omega))

theorem zero_after_growth (B y z : ℤ) (k : ℕ)
    (hz : z = B^k*y) (h : |z| < |B^k|) : y = 0 := by
  by_contra hn
  have hy : 1 ≤ |y| := by have := abs_pos.mpr hn; omega
  rw [hz, abs_mul] at h
  nlinarith [abs_nonneg (B^k)]

theorem norm_conflict (b u v : ℝ) (hb : 0 < b)
    (hu : |u| ≤ b^2) (hv : |v| < 1/b^2)
    (hn : 1 ≤ |u*v|) : False := by
  rw [abs_mul] at hn
  have h := (lt_div_iff₀ (by positivity : 0 < b^2)).mp hv
  nlinarith [mul_le_mul_of_nonneg_right hu (abs_nonneg v)]

theorem separated (i j a b error gap : ℤ)
    (h : i + gap + 2*error < j)
    (ha : |a-i| ≤ error) (hb : |b-j| ≤ error) : a+gap < b := by
  rw [abs_le] at ha hb
  omega

end DecimalBlocks.MovingRecurrence
