import Mathlib.Tactic

namespace DecimalBlocks.CarryTwoPhaseDiameter

/-- The local separation step. The current two digits differ by a,b
and the next pair by a',b'. The three carry-state differences stay
in [-10,10] because 100 ≡ 1 (mod 11). -/
theorem forced (p q r a b a' b' : ℤ)
    (hp : p = 0) (hr : |r| ≤ 10)
    (hc : q = 100*p + 10*a - b)
    (hn : r = 100*q + 10*a' - b')
    (hb : |b| ≤ 9) (ha' : |a'| ≤ 8) (hb' : |b'| ≤ 9) :
    a = 0 ∧ b = 0 := by
  rw [abs_le] at hr hb ha' hb'
  omega

theorem samePast (prev curr : ℤ) 
    (hc : |curr| ≤ 10) (h : curr = 100*prev) : curr = 0 := by
  rw [abs_le] at hc
  omega

theorem narrow (u v : ℤ) (hu : |19602*u| < 98010)
    (hv : |19602*v| < 98010) : |u-v| ≤ 8 := by
  rw [abs_lt] at hu hv
  rw [abs_le]
  omega

/-- Given the first phase's length-m block, the second phase has at
most 11 options. Here M = 100^m and 2/11 is the fixed fractional
shift at every starting point. -/
theorem secondBlock (x : ℝ) (M : ℕ) (a b : ℤ)
    (ha : (a : ℝ) ≤ M*x) (ha' : M*x < (a : ℝ)+1)
    (hb : (b : ℝ) ≤ M*(10*x-2/11))
    (hb' : M*(10*x-2/11) < (b : ℝ)+1) :
    -1 < (b : ℝ) - (10*a - 2*M/11) ∧
        (b : ℝ) - (10*a - 2*M/11) < 10 := by
  constructor <;> linarith

end DecimalBlocks.CarryTwoPhaseDiameter
