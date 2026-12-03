import DecimalBlocks.NineRowForbiddenDigits

namespace DecimalBlocks.CriticalLagCarry

def cleanTwo (x : ℕ) : Bool := x < 100 && x % 10 != 7 && x / 10 != 7

/-- A common high carry in eight rows whose two-digit outputs are all 77. -/
def path77 (total mask : ℕ) : ℕ → ℕ → Bool
  | 0, x => cleanTwo x
  | n + 1, x =>
    let a := mask / 2^n % 2
    cleanTwo x && x + a ≤ total && path77 total mask n (total - x - a)

theorem both_outputs_for_every_low_state : ∀ mask : Fin 256,
    ((List.range 100).any fun x => path77 77 mask.val 8 x) = true ∧
    ((List.range 100).any fun x => path77 177 mask.val 8 x) = true := by
  native_decide

theorem low_or_high {x y c : ℕ} (hx : cleanTwo x = true) (hy : cleanTwo y = true)
    (hc : c ≤ 1) : (x+y+c=77 → x ≤ 69 ∧ y ≤ 69) ∧
    (x+y+c=177 → 80 ≤ x ∧ 80 ≤ y) := by
  simp [cleanTwo] at hx hy
  omega

def cleanThree (x : ℕ) : Bool := x % 10 != 7 && x / 10 % 10 != 7 && x / 100 != 7

def nextRow (a : Array Bool) (t : ℕ) : Array Bool :=
  (List.range 1000).toArray.map fun y => cleanThree y &&
    (a[(t+1000-y)%1000]! || a[(t+999-y)%1000]!)

def counts : List ℕ :=
  let a := (List.range 1000).toArray.map cleanThree
  let targets := [989,898,989,898,989,898,989,898,989]
  (targets.scanl nextRow a).map fun s => (s.toList.filter id).length

theorem nine_row_extinction : counts = [729,585,472,372,277,202,134,74,34,0] := by
  native_decide

/-- One pair of ten-digit rows, including the leading zero of the first,
contains a three-column obstruction for each of the ten forbidden digits. -/
theorem joint_ten_column_word :
    ([2,8,3,3,1,7,5,8,8,3] : List ℕ).zipIdx.all (fun (start, e) =>
      let place := 10^(8-start)
      !NineRowForbiddenDigits.possible 3 e ((802765191/place)%1000)
        ((4621857000/place)%1000)) = true := by native_decide

/-- A full rectangular low relation frees the seam after the high columns. -/
theorem rectangular_seam {R L C V : Type} (allowed : L → Prop) (high : L → C → V → Prop)
    (seam : V → R) (low : R → L → Prop) (h : ∀ r l, low r l ↔ allowed l) :
    (∃ r l c v, low r l ∧ high l c v ∧ seam v = r) ↔
      ∃ l c v, allowed l ∧ high l c v := by
  constructor
  · rintro ⟨r,l,c,v,hL,hH,_⟩
    exact ⟨l,c,v,(h r l).mp hL,hH⟩
  · rintro ⟨l,c,v,hL,hH⟩
    exact ⟨seam v,l,c,v,(h (seam v) l).mpr hL,hH,rfl⟩

end DecimalBlocks.CriticalLagCarry
