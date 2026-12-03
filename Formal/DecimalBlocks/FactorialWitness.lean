import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.Tactic

namespace DecimalBlocks

/-- The exact factorial series used to defeat the first 34 multipliers.
Its first nonzero decimal position is 3! = 6. -/
noncomputable def factorialWitness : ℝ :=
  2 * ∑' j : ℕ, 1 / (10 : ℝ) ^ (j+3).factorial

theorem factorialWitness_liouville : Liouville factorialWitness := by
  have parts := LiouvilleNumber.partialSum_add_remainder (m:=10) (by norm_num) 2
  have first : LiouvilleNumber.partialSum 10 2 = (21/100 : ℝ) := by
    norm_num [LiouvilleNumber.partialSum,Finset.sum_range_succ,Nat.factorial]
  have eq : factorialWitness = 2*(liouvilleNumber 10 - (21/100 : ℝ)) := by
    rw [first] at parts
    change 2*LiouvilleNumber.remainder 10 2 = _
    linarith
  rw [eq]
  apply forall_liouvilleWith_iff.mp
  intro p
  have base : LiouvilleWith p (liouvilleNumber 10) :=
    (liouville_liouvilleNumber (m:=10) (by decide)).liouvilleWith p
  have shifted := base.sub_rat (21/100 : ℚ)
  have scaled := shifted.rat_mul (r:=2) (by norm_num)
  norm_num at scaled ⊢
  exact scaled

theorem factorialWitness_transcendental : Transcendental ℤ factorialWitness :=
  factorialWitness_liouville.transcendental

end DecimalBlocks
