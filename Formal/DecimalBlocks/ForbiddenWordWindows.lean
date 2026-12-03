import Mathlib.Tactic

namespace DecimalBlocks.ForbiddenWordWindows

/-- An interval of width at most one divisor meets at most two quotient values. -/
theorem consecutive_quotients {q l x : ℤ} (hq : 0 < q) (hl : l ≤ x)
    (hu : x ≤ l+q) : x/q = l/q ∨ x/q = l/q+1 := by
  have lo := Int.ediv_le_ediv hq hl
  have hi := Int.ediv_le_ediv hq hu
  have hv : (l+q)/q = l/q+1 := by
    simpa using Int.add_mul_ediv_right l 1 (ne_of_gt hq)
  rw [hv] at hi
  omega

/-- The low remainder and a possible unit correction jointly cost two values
for either sign, uniformly even for a segment starting at the units digit. -/
theorem segment_carry_pair {q b u e : ℤ} (hq : 0 < q) (hu : 0 ≤ u)
    (huq : u < q) (he : 0 ≤ e) (he1 : e ≤ 1) :
    ((b+u+e)/q = b/q ∨ (b+u+e)/q = b/q+1) ∧
    ((b-u+e)/q = (b-q+1)/q ∨ (b-u+e)/q = (b-q+1)/q+1) := by
  constructor <;> apply consecutive_quotients hq <;> omega

/-- Both signs yield a permutation modulo the segment modulus. -/
theorem affine_residue_injective {m b x y : ℤ} (hx : 0 ≤ x) (hxm : x < m)
    (hy : 0 ≤ y) (hym : y < m)
    (h : (b+x)%m = (b+y)%m ∨ (b-x)%m = (b-y)%m) : x = y := by
  have eqv : x ≡ y [ZMOD m] := by
    rcases h with h | h
    · exact Int.ModEq.add_left_cancel' b h
    · simp only [sub_eq_add_neg] at h
      simpa using (Int.ModEq.add_left_cancel' b h).neg
  change x%m = y%m at eqv
  simpa [Int.emod_eq_of_lt hx hxm, Int.emod_eq_of_lt hy hym] using eqv

/-- The arithmetic step for the path and cycle independence polynomials. -/
theorem strict_cycle_difference {a p q prev old path far : ℝ} {k : ℕ}
    (hold : 0 < old) (hfar : 0 < far)
    (hprev : a^k*old < prev)
    (hcap : p ≤ (1-a)*a^k) (hr : 0 < 1-a)
    (hpath : a^(k+1)*far < path) (hq : q ≤ a^(k+1)) :
    a*prev < prev-p*old ∧ 0 < path-q*far := by
  constructor
  · have h1 := mul_lt_mul_of_pos_left hprev hr
    have h2 := mul_le_mul_of_nonneg_right hcap hold.le
    nlinarith only [h1,h2]
  · have h := mul_le_mul_of_nonneg_right hq hfar.le
    linarith

def fits (k r : ℕ) : Prop :=
  ((2*r+1)+(k-1)*(4*r-3))^k ≤ 10^k*((k-1)*(4*r-3))^(k-1)

instance (k r : ℕ) : Decidable (fits k r) := by unfold fits; infer_instance

theorem block_examples : fits 2 11 ∧ fits 3 63 ∧ fits 4 449 ∧ fits 5 3468 ∧
    fits 6 28223 ∧ fits 7 237932 := by decide

end DecimalBlocks.ForbiddenWordWindows
