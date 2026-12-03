import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

namespace DecimalBlocks.AutomaticLagTarget

/-- Read each periodic row at its prescribed residue using one common
offset in the indicated interval of length the product of the moduli. -/
theorem align_in_interval {ι : Type*} (rows : List ι) (p off r : ι → ℕ) (L : ℕ)
    (cop : rows.Pairwise (fun i j => (p i).Coprime (p j)))
    (pos : ∀ i ∈ rows, p i ≠ 0) :
    ∃ s, L ≤ s ∧ s < L + (rows.map p).prod ∧
      ∀ i ∈ rows, s + off i ≡ r i [MOD p i] := by
  let a (i : ι) := (p i - (L + off i) % p i) + r i
  let z := Nat.chineseRemainderOfList a p rows cop
  have hz : (z : ℕ) < (rows.map p).prod :=
    Nat.chineseRemainderOfList_lt_prod a p rows cop pos
  refine ⟨L + z, by omega, by omega, ?_⟩
  intro i hi
  have rem := Nat.mod_lt (L + off i) (Nat.pos_of_ne_zero (pos i hi))
  have divId := Nat.mod_add_div (L + off i) (p i)
  have dv : p i ∣ (L + off i) + (p i - (L + off i) % p i) := by
    refine ⟨(L + off i) / p i + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega
  calc
    L + (z : ℕ) + off i ≡ (L + off i) + (z : ℕ) [MOD p i] := by
      rw [Nat.add_right_comm]
    _ ≡ (L + off i) + a i [MOD p i] := (z.property i hi).add_left _
    _ ≡ r i [MOD p i] := by
      dsimp [a]
      rw [← Nat.add_assoc]
      simpa using dv.modEq_zero_nat.add_right (r i)

/-- Two numbers in the same two-significant-digit cell grow by less than
11/10. This contradicts the lower bound for two of the eight row indices. -/
theorem same_cell_impossible {x y a step : ℕ}
    (ha : 10 ≤ a) (lo : a * step ≤ x) (hi : y < (a+1)*step)
    (gap : 9*x ≤ 8*y) : False := by
  have scale : 10 * step ≤ a * step := Nat.mul_le_mul_right step ha
  nlinarith

/-- Even adjacent decades with the same two significant digits
would require a ratio greater than eight. -/
theorem higher_cell_impossible {x y a step : ℕ} (ha : 10 ≤ a)
    (hx : x < (a+1)*step) (hy : 10*(a*step) ≤ y)
    (gap : y ≤ 8*x) : False := by
  have scale : 10 * step ≤ a * step := Nat.mul_le_mul_right step ha
  nlinarith

/-- Each failed test uses a distinct corrupted position. -/
theorem surviving_tests {ι κ : Type*} [DecidableEq ι] (tests failed : Finset ι)
    (errors : Finset κ) (hsub : failed ⊆ tests) (charge : ι → κ)
    (inside : ∀ i ∈ failed, charge i ∈ errors)
    (inj : Set.InjOn charge failed) :
    tests.card - errors.card ≤ (tests \ failed).card := by
  have h := Finset.card_le_card_of_injOn charge inside inj
  rw [Finset.card_sdiff hsub]
  omega

end DecimalBlocks.AutomaticLagTarget
