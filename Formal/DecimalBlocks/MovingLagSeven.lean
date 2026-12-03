import Mathlib.Tactic

namespace DecimalBlocks.MovingLagSeven

/-- At least one of the two digits in a zero-padded two-digit word is 7. -/
def hasSeven (n : ℕ) : Bool :=
  n / 10 == 7 || n % 10 == 7

/-- At the midpoint (2c+1)/6600 of cell c, read the first two digits
of the indicated affine phase on the circle. The two rows are the even
and odd multiples of the lag, after advancing one decimal place. -/
def rowHits (c l : ℕ) (reflected : Bool) : Bool :=
  let m := 2 * c + 1
  let n := if reflected then 12400 + 600 * l - m else 6600 + m - 600 * l
  hasSeven (n % 6600 / 66)

/-- At each grid boundary the same row works on both adjacent cells. -/
theorem common_row :
    ∀ k : Fin 3300, (List.range 6).any (fun l =>
      [false, true].any (fun a =>
        rowHits k l a && rowHits ((k.val + 3299) % 3300) l a)) = true := by
  native_decide

/-- Base-100 periods of the eleven consecutive blocks in the lower example.
The following block, starting with the period 17, contains a 7. -/
theorem lower_example_periods :
    (List.range 6).map (fun l => 16 + 9*l) = [16,25,34,43,52,61] ∧
    (List.range 5).map (fun l => 62 - 9*l) = [62,53,44,35,26] ∧
    ([16,25,34,43,52,61,62,53,44,35,26] : List ℕ).all
      (fun w => !hasSeven w) = true := by decide

/-- The first two digits of a row for the target 98/99. -/
def row98 (c i : ℕ) : Bool :=
  let m := 2 * c + 1
  let l := i / 2
  let n := if i % 2 == 0 then 19800 + m - 1800*l
           else 39400 + 1800*l - m
  hasSeven (n % 19800 / 198)

theorem common_row_98 :
    ∀ k : Fin 9900, (List.range 10).any (fun i =>
      row98 k i && row98 ((k.val + 9899) % 9900) i) = true := by native_decide

def avoidsThree (n : ℕ) : Bool := n / 100 != 7 && !hasSeven (n % 100)

/-- Check the periodic middle and the terminal three digits of a long block.
The signed modular calculation includes the wrap around 0. -/
def periodicWitness (p a l : ℤ) : Bool :=
  (List.range 9).all fun i =>
    let shift := 9 * p * Int.ofNat (i / 2)
    let even := i % 2 == 0
    let c := (if even then a + shift else p - a - shift) % 99
    let numerator := (1001*c + (if even then l else -l)) % (99*1001)
    !hasSeven c.toNat && avoidsThree (1000*numerator / (99*1001)).toNat

theorem all_periodic_witnesses :
    ∀ p : Fin 99, (p.val == 27 || p.val == 72 ||
      (List.range 99).any (fun a =>
        let l := ((p.val : ℤ) - 11*a) % 99
        [l-99, l, l+99].any (periodicWitness p.val a))) = true := by native_decide

/-- Run one prescribed normalized numerator word for the two targets of
denominator 11. Starting at 0, the state tracks (residue, all rows valid). -/
def path11 (p : ℤ) (word : List ℕ) : ℤ × Bool :=
  word.zipIdx.foldl (fun (state : ℤ × Bool) entry =>
    let c := Int.ofNat entry.1
    let ph := if entry.2 % 2 == 0 then p else 10*p
    let good := (List.range 9).all fun i =>
      let s := 9 * ph * Int.ofNat (i / 2)
      let num := if i % 2 == 0 then 10 * ((state.1 + s) % 11) + c
                 else 10 * ((ph-1-state.1-s) % 11) + 9 - c
      num / 11 != 7
    ((10*state.1+c) % 11, state.2 && good)) (0, true)

theorem two_pumped_witnesses :
    path11 3 [0,4,9,5] = (0,true) ∧
    path11 3 [0,4,9,4,8,0,4] = (2,true) ∧
    path11 3 [0,4,9,4,8,0,4,9,4,8,0,4,9,4,8,0,4] = (2,true) ∧
    path11 8 [4,9,5,0] = (0,true) ∧
    path11 8 [4,9,4,8,0,4,9] = (7,true) ∧
    path11 8 [4,9,4,8,0,4,9,4,8,0,4,9,4,8,0,4,9] = (7,true) := by native_decide

/-- For d=1, multiply each output radius by 99·10^22. The remainders
in the decimal expansion of an exact preimage repeat within 22 steps. -/
def unitLagRadiusNumerator (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let s := (10*r) % 1089
    if (10*r)/1089 == 7 then min s (1089-s) * 10^n
    else unitLagRadiusNumerator s n

def radiusAtUnitLag (p : ℕ) : ℕ :=
  ((List.range 11).map (fun k => unitLagRadiusNumerator (99*k+p) 22)).foldl min
    (1089 * 10^22)

theorem unique_best_unit_lag : 10^22 % 1089 = 1 ∧
    radiusAtUnitLag 27 = 27*10^14 ∧
    ∀ p : Fin 99, p.val ≠ 27 → radiusAtUnitLag p.val < 27*10^14 := by native_decide

theorem all_unit_lag_27_within_nine :
    ∀ k : Fin 11, 0 < unitLagRadiusNumerator (99*k.val+27) 9 := by native_decide

end DecimalBlocks.MovingLagSeven
