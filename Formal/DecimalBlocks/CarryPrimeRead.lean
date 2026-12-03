import Mathlib

namespace DecimalBlocks.CarryPrimeRead

/-- After earlier terms are removed, the label is determined before the unknown digit. -/
theorem label (u v a b : ℤ) (hu : -1 ≤ u) (hu' : u ≤ 1)
    (hv : -1 ≤ v) (hv' : v ≤ 1)
    (h : (15*u - |u| + 20*a) % 20 = (15*v - |v| + 20*b) % 20) :
    u = v := by
  rcases le_total 0 u with h1|h1 <;> rcases le_total 0 v with h2|h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2] at h; omega
  · rw [abs_of_nonneg h1, abs_of_nonpos h2] at h; omega
  · rw [abs_of_nonpos h1, abs_of_nonneg h2] at h; omega
  · rw [abs_of_nonpos h1, abs_of_nonpos h2] at h; omega

/-- A non-seven adjusted digit is in a complete interval of nine residues. -/
theorem backward (a b t m : ℤ) (hm : 9 ≤ m)
    (ha : -2 ≤ a) (ha' : a ≤ 6) (hb : -2 ≤ b) (hb' : b ≤ 6)
    (h : (a+t) % m = (b+t) % m) : a = b := by
  have hd : m ∣ a-b := by
    rw [show a-b = -((b+t)-(a+t)) by ring]
    exact dvd_neg.mpr (Int.modEq_iff_dvd.mp h)
  obtain ⟨k,hk⟩ := hd
  rcases lt_trichotomy k 0 with h1|h1|h1
  · have he : k ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ m by omega)]
  · subst k; simp at hk; omega
  · have he : 1 ≤ k := by omega
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ m by omega)]

end DecimalBlocks.CarryPrimeRead

namespace DecimalBlocks.CarryPrimeRead

/-- Thirty possible residue pairs, after translating the digit interval to 0..9. -/
def code (k m : ℕ) (i : Fin 3) (j : Fin 10) : ℤ :=
  let u := (i.val : ℤ) - 1
  (40 * (15*u - |u| + 20*j.val) + 800*k*u) % (m : ℤ)

def separates (k m : ℕ) : Bool :=
  (List.finRange 3 |>.flatMap fun i => (List.finRange 10).map (code k m i)).eraseDups.length == 30

theorem three_tables : separates 0 51 && separates 1 41 && separates 21 39 := by
  decide +kernel

theorem peak_floor (m p q e : ℝ) (hm : 100178 ≤ m)
    (hq : 9*m/10 - 82500 < q)
    (he : e^2 ≤ p*(1-p))
    (h : q*(1-p) ≤ 9*(m-99800)*p + 3024*p + 21200*e) :
    1/11 < p := by
  by_contra! hsmall
  have he' : e ≤ 29/100 := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall)
      (show 0 ≤ 1 - 1/11 - p by linarith)]
  have h1 := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 9*(m-99800) by linarith)
  have h2 := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ q by linarith)
  linarith

end DecimalBlocks.CarryPrimeRead
