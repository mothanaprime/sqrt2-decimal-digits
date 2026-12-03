import Mathlib.Tactic

namespace DecimalBlocks.PeriodicTargetFirstHit

/-- The norm is signed. A positive norm approaches the target from below. -/
def norm (p q : ℤ) : ℤ := p^2 - 2*q^2

/-- Least positive and least absolute negative norm, indexed by the digit. -/
def bounds (c : ℤ) : ℤ × ℤ :=
  if c = 1 ∨ c = 8 then (1,8)
  else if c = 2 ∨ c = 7 then (4,14)
  else if c = 3 ∨ c = 6 then (9,18)
  else if c = 4 ∨ c = 5 then (7,2)
  else (81,81)

/-- Modulo 216 one sees both the mod-8 obstruction to -5 and the mod-27
obstruction to -9 in the classes P = 3,6 mod 9. -/
private theorem finite_residues : ∀ p q : Fin 216,
    (q.val : ℤ) % 9 = 0 → (p.val : ℤ) % 9 ≠ 0 →
    (bounds ((p.val : ℤ)%9)).1 ≤ (norm p.val q.val)%216 ∧
    (bounds ((p.val : ℤ)%9)).2 ≤ 216 - (norm p.val q.val)%216 := by
  native_decide

/-- The finite residue table excludes every smaller norm of either sign for
arbitrary integer representatives, including negative representatives. -/
theorem signed_norm_gap (p q : ℤ) (hq : q%9 = 0) (hp : p%9 ≠ 0) :
    (bounds (p%9)).1 ≤ norm p q ∨ norm p q ≤ -(bounds (p%9)).2 := by
  let i : Fin 216 := ⟨(p%216).toNat, by omega⟩
  let j : Fin 216 := ⟨(q%216).toNat, by omega⟩
  have hi : (i.val : ℤ) = p%216 := by dsimp [i]; omega
  have hj : (j.val : ℤ) = q%216 := by dsimp [j]; omega
  have pi : (i.val : ℤ)%9 = p%9 := by rw [hi]; omega
  have qj : (j.val : ℤ)%9 = q%9 := by rw [hj]; omega
  have ranges := finite_residues i j (qj.trans hq) (pi ▸ hp)
  have pm := (Int.mod_modEq p 216).pow 2
  have qm := ((Int.mod_modEq q 216).pow 2).mul_left 2
  have congr : norm i.val j.val % 216 = norm p q % 216 := by
    rw [hi, hj]
    exact pm.sub qm
  rw [pi, congr] at ranges
  omega

/-- For a pure zero or nine target, both Pell coordinates are divisible by
nine; every nonzero norm has absolute value at least 81. -/
theorem endpoint_norm_gap (p q : ℤ) (hp : 9 ∣ p) (hq : 9 ∣ q)
    (hne : norm p q ≠ 0) : 81 ≤ norm p q ∨ norm p q ≤ -81 := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  have h : norm (9*a) (9*b) = 81 * norm a b := by unfold norm; ring
  rw [h] at hne ⊢
  omega

/-- Coordinates of (1 + √2)^n in the integral basis 1,√2. -/
def unitPow : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 =>
    let (p,q) := unitPow n
    (p + 2*q, p + q)

def shift (z : ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  let (a,b) := unitPow n
  (z.1*a + 2*z.2*b, z.1*b + z.2*a)

theorem unit_period :
    unitPow 12 = (19601,13860) ∧ (unitPow 12).1 % 9 = 8 ∧ (unitPow 12).2 % 9 = 0 ∧
    (unitPow 24).1 % 9 = 1 ∧ (unitPow 24).2 % 9 = 0 ∧ norm (unitPow 24).1 (unitPow 24).2 = 1 := by
  native_decide

/-- Every twenty-fourth step preserves both signed coordinates modulo nine
and the exact norm, for any starting vector. -/
theorem shift24_preserves (z : ℤ × ℤ) :
    (shift z 24).1%9 = z.1%9 ∧ (shift z 24).2%9 = z.2%9 ∧
    norm (shift z 24).1 (shift z 24).2 = norm z.1 z.2 := by
  have value : unitPow 24 = (768398401,543339720) := by native_decide
  simp only [shift, value, norm]
  exact ⟨by omega, by omega, by ring⟩

/-- Base seeds for c=1,2,3,4; multiplication by the twelfth unit power
gives c=8,7,6,5 respectively, without changing either norm. -/
def seedPair (c : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  match c with
  | 1 => ((1,0), shift (0,2) 6)
  | 2 => ((2,0), shift (2,3) 8)
  | 3 => ((3,0), shift (0,3) 2)
  | _ => (shift (3,1) 2, shift (0,1) 18)

def seedFits (c expected : ℤ) (z : ℤ × ℤ) : Prop :=
  0 < z.1 ∧ 0 ≤ z.2 ∧ z.1%9 = c ∧ z.2%9 = 0 ∧ norm z.1 z.2 = expected

instance (c expected : ℤ) (z : ℤ × ℤ) : Decidable (seedFits c expected z) := by
  unfold seedFits
  infer_instance

theorem seeds_attain : ∀ i : Fin 4, ∀ complement : Bool,
    let c := i.val+1
    let digit : ℤ := if complement then 9-(c : ℤ) else (c : ℤ)
    let extra := if complement then 12 else 0
    seedFits digit (bounds digit).1 (shift (seedPair c).1 extra) ∧
    seedFits digit (-(bounds digit).2) (shift (seedPair c).2 extra) := by
  native_decide

theorem endpoint_seeds :
    seedFits 0 81 (9,0) ∧ seedFits 0 (-81) (9,9) := by native_decide

/-- Divide the two signed norm minima by their respective column widths.
These rational numbers are the finite inputs to the liminf formula. -/
def scaledCost (c : ℕ) : ℚ :=
  if c = 0 ∨ c = 9 then 81/9
  else min (((bounds c).1 : ℚ) / c) (((bounds c).2 : ℚ) / (9-(c : ℚ)))

theorem cost_table : (List.range 10).map scaledCost =
    [9,1,2,3,2/5,1/2,3/2,4/7,1/8,9] := by native_decide

end DecimalBlocks.PeriodicTargetFirstHit
