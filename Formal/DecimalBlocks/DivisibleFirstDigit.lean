import Mathlib.Tactic

/-! Finite norm sieves and Pell seed certificates for first repeated decimal
digits when a fixed integer divides the multiplier. -/

namespace DecimalBlocks.DivisibleFirstDigit

private def squareMod (n : Nat) (x : Int) : Bool :=
  (List.range n).any fun t => ((t : Int)^2 - x) % n == 0

private def interior (b : Nat) (c : Int) : List Int :=
  ((List.range 145).map (fun t => (t : Int) - 64)).filter fun d =>
    decide (-c * (9-c) < d ∧ d < c*c ∧ d ≠ 0) &&
    (d - c*c) % 9 == 0 &&
    (!(c == 3 || c == 6) || (d - 9) % 27 == 0) &&
    squareMod (2*b*b) d

theorem norm_sieve_for_even_coefficients :
    ([1,2,3,4,5,6,7,8] : List Int).map (interior 2) =
      [[], [], [], [], [16], [9], [4,40], [1,28]] := by native_decide

theorem norm_sieve_for_coefficients_divisible_by_four :
    ([1,2,3,4,5,6,7,8] : List Int).map (interior 4) =
      [[], [], [], [], [16], [9], [4], [1]] := by native_decide

private def zeroCandidates (b : Nat) : List Nat :=
  (List.range 32).filter fun d => d != 0 && squareMod (2*b*b) (-(d : Int))

theorem zero_digit_sieves :
    ([10,20,40] : List Nat).map zeroCandidates =
      [[4,16,24,31], [16,31], [31]] := by native_decide

private def pellPower (b : Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | n+1 =>
      let ⟨x,y⟩ := pellPower b n
      ((x+2*y)%b, (x+y)%b)

theorem signs_modulo_nine :
    (List.range 24).filter (fun n => pellPower 9 n == (8,0)) = [12] ∧
    pellPower 9 24 = (1,0) := by native_decide

theorem signs_modulo_three :
    (List.range 8).filter (fun n => pellPower 3 n == (2,0)) = [4] ∧
    pellPower 3 8 = (1,0) := by native_decide

theorem zero_digit_seeds :
    (14 : Int)^2 - 2*10^2 = -4 ∧
    (1103228 : Int)^2 - 2*780100^2 = -16 ∧
    (113 : Int)^2 - 2*80^2 = -31 ∧
    (99 : Int)^2 - 2*70^2 = 1 := by norm_num

/-- Positive sign in the real embedding of the quadratic field. -/
private def positive (a b : Int) : Bool :=
  if 0 ≤ a then
    if 0 ≤ b then decide (0 < a+b) else decide (2*b^2 < a^2)
  else decide (0 < b ∧ a^2 < 2*b^2)

private def reducedSeeds : List (Int × Int) :=
  let coords := (List.range 119).map fun i => (i : Int) - 59
  (coords.flatMap fun x => coords.map fun y => (x,y)).filter fun pair =>
    let (x,y) := pair
    let d := x^2 - 2*y^2
    decide (0 < d.natAbs ∧ d.natAbs ≤ 112) &&
      !positive (1-x) (-y) && positive (3-x) (2-y)

private def visitCosts : List (Nat × Nat) :=
  reducedSeeds.flatMap fun pair =>
    let (x,y) := pair
    let d := x^2-2*y^2
    (List.range 24).filterMap fun n =>
      let (a,b) := pellPower 144 (2*n)
      let p := (x*a+2*y*b) % 144
      let q := (x*b+y*a) % 144
      if p%9 = 7 ∧ q%9 = 0 then
        some (q.toNat / 9, (if 0 < d then 2 else 7) * d.natAbs)
      else none

private def minimumCost (costs : List (Nat × Nat)) (j : Nat) : Nat :=
  costs.foldl (fun best pair => if pair.1 = j then min best pair.2 else best) 1000

/-- The entries are fourteen times the costs in the convention C = 18√2 liminf. -/
theorem all_sixteen_residues :
    pellPower 144 48 = (1,0) ∧
    (List.range 16).map (minimumCost visitCosts) =
      [98,188,98,62,224,62,98,206,8,206,98,62,224,62,98,188] := by native_decide

end DecimalBlocks.DivisibleFirstDigit
