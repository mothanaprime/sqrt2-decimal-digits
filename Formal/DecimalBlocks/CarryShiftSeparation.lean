import Mathlib.Tactic

namespace DecimalBlocks.CarryShiftSeparation

/-- In a digit interval of width less than twice the modulus, two equal
residues differ by at most one full period. -/
theorem one_period {p B x y : ℤ} (hp : 0 < p) (hB : B ≤ 2*p)
    (hx : 0 ≤ x ∧ x < B) (hy : 0 ≤ y ∧ y < B) (h : p ∣ x-y) :
    x = y ∨ x = y+p ∨ y = x+p := by
  obtain ⟨k, hk⟩ := h
  have hklo : -2 < k := by
    by_contra! hle
    have := mul_le_mul_of_nonneg_left hle hp.le
    nlinarith
  have hkhi : k < 2 := by
    by_contra! hge
    have := mul_le_mul_of_nonneg_left hge hp.le
    nlinarith
  interval_cases k <;> simp at hk <;> omega

/-- A pair of modular reports from shifts separated by d/(B-1) determines
the unshifted digit. The two possible fractional carries e and e' need
not be equal. The bits w and w' record wrap around B. -/
theorem recover {p h B d b b' c c' e e' w w' : ℤ}
    (hB : B = p+h) (hh : 2 ≤ h) (hp : h ≤ p-2)
    (hd : h ≤ d ∧ d ≤ p-1)
    (hb : 0 ≤ b ∧ b < B) (hb' : 0 ≤ b' ∧ b' < B)
    (hc : 0 ≤ c ∧ c < B) (hc' : 0 ≤ c' ∧ c' < B)
    (he : 0 ≤ e ∧ e ≤ 1) (he' : 0 ≤ e' ∧ e' ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ 1) (hw' : 0 ≤ w' ∧ w' ≤ 1)
    (hshift : c = b+d+e-B*w) (hshift' : c' = b'+d+e'-B*w')
    (h1 : p ∣ b-b') (h2 : p ∣ c-c') : b = b' := by
  have hbb := one_period (by omega : 0 < p) (by omega : B ≤ 2*p) hb hb' h1
  have hcc := one_period (by omega : 0 < p) (by omega : B ≤ 2*p) hc hc' h2
  have hw0 : w = 0 ∨ w = 1 := by omega
  have hw1 : w' = 0 ∨ w' = 1 := by omega
  rcases hw0 with hw0|hw0 <;> rcases hw1 with hw1|hw1 <;>
    simp [hw0,hw1] at hshift hshift' <;> omega

/-- For base 100 and modulus 97, ambiguity confines the shifted tail
to the first or last three hundredths of the unit interval. -/
theorem ambiguous_97 {b b' : ℤ}
    (hb : 0 ≤ b ∧ b < 100) (hb' : 0 ≤ b' ∧ b' < 100)
    (heq : 97 ∣ b-b') (hne : b ≠ b') : b ≤ 2 ∨ 97 ≤ b := by
  have := one_period (by decide : (0:ℤ) < 97)
    (by decide : (100:ℤ) ≤ 2*97) hb hb' heq
  omega

/-- Undoing the shift 25/99 puts both ambiguous end intervals strictly
inside the decimal 7 cylinder. -/
theorem ambiguous_forces_seven {x y : ℝ}
    (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1)
    (hshift : y = x+25/99 ∨ y = x+25/99-1)
    (hend : y ≤ 3/100 ∨ 97/100 ≤ y) :
    7/10 < x ∧ x < 8/10 := by
  rcases hshift with h|h <;> rcases hend with h'|h' <;> constructor <;> linarith

/-- A prime shared by the base and q distinguishes the two possible
backward digits even when their masks are arbitrary integers. -/
theorem backward_separation {l B q a p D D' M M' : ℤ}
    (hl : Prime l) (hB : l ∣ B) (hq : l ∣ q)
    (ha : ¬ l ∣ a) (hp : ¬ l ∣ p)
    (hd : B ∣ D-D'-p ∨ B ∣ D-D'+p) :
    ¬ B ∣ a*(D-D')-q*(M-M') := by
  intro h
  have hprod : l ∣ a*(D-D') := by
    have hsum := dvd_add (dvd_trans hB h) (dvd_mul_of_dvd_left hq (M-M'))
    simpa using hsum
  have hx := (hl.dvd_or_dvd hprod).resolve_left ha
  apply hp
  rcases hd with hm|hm
  · have ht := dvd_sub hx (dvd_trans hB hm)
    simpa using ht
  · have ht := dvd_sub (dvd_trans hB hm) hx
    simpa using ht

end DecimalBlocks.CarryShiftSeparation
