import Mathlib.Tactic

namespace DecimalBlocks.ElevenForcing

/-- Seven places, including a possible leading zero, in the quotient block. -/
def containsSeven (q : ℕ) : Bool :=
  (List.range 7).any fun j => q / 10^j % 10 == 7

theorem word_forces_all_remainders : ∀ r : Fin 11,
    containsSeven ((r.val*10^7+7017177)/11) = true := by decide

/-- The map r ↦ (10r+e) mod 11 permutes the residue classes. -/
theorem next_remainder_injective (e : ℕ) (r s : Fin 11)
    (h : (10*r.val+e)%11 = (10*s.val+e)%11) : r = s := by
  apply Fin.ext
  omega

/-- Each surviving input remainder contributes a distinct output bit. -/
def transition (mask digit : ℕ) : ℕ :=
  (List.range 11).foldl (fun out r =>
    if mask.testBit r && ((10*r+digit)/11 != 7) then
      out + 2^((10*r+digit)%11) else out) 0

def transitionTable : Array (Array ℕ) :=
  (List.range 2048).toArray.map fun mask => (List.range 10).toArray.map (transition mask)

/-- At depth h, entry s counts input words whose survivors from s are empty. -/
def counts : ℕ → Array ℕ
  | 0 => (List.range 2048).toArray.map fun mask => if mask = 0 then 1 else 0
  | h+1 =>
    let prev := counts h
    transitionTable.map fun row => row.foldl (fun n t => n + prev[t]!) 0

theorem first_counts :
    ((List.range 9).map fun h => (counts h)[2047]!) =
      [0, 0, 0, 0, 0, 0, 0, 1, 971] := by native_decide

end DecimalBlocks.ElevenForcing
