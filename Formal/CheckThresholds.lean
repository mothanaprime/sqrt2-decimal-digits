import Std
import Lean.Util.SCC

/-! Standalone independent recomputation of the two-digit CSV using exact natural
arithmetic. Run from Formal with `lake env lean --run CheckThresholds.lean
../two-digit-thresholds.csv`, optionally followed by a single two-digit word.

The executable sorts all forbidden intervals at once, checks that every
intersecting transition covers the target interval, and uses Lean's Tarjan
implementation. This is an executable numerical check, not a kernel theorem
about the CSV or the correspondence between paths and real numbers. -/

namespace DecimalThresholdCheck

structure Point where
  p : Nat
  q : Nat
  deriving Inhabited, BEq, Hashable

def Point.lt (x y : Point) : Bool := x.p*y.q < y.p*x.q

def Point.reduced (x : Point) : Point :=
  let g := Nat.gcd x.p x.q
  ⟨x.p/g, x.q/g⟩

def Point.shift (x : Point) : Point := (⟨(10*x.p)%x.q, x.q⟩ : Point).reduced

structure Interval where
  lo : Point
  hi : Point
  deriving Inhabited

/-- First index that passes a monotone test, or the array size. -/
@[specialize] partial def firstPassing {α : Type} [Inhabited α] (xs : Array α)
    (test : α → Bool) (lo hi : Nat) : Nat :=
  if lo ≥ hi then lo else
    let mid := (lo+hi)/2
    if test xs[mid]! then firstPassing xs test lo mid
    else firstPassing xs test (mid+1) hi

def allowed (block mult : Nat) : Array Interval := Id.run do
  -- A forbidden interval is [(p/q), (p+1)/q]. Its left endpoint stores
  -- the unnormalised denominator so that the right endpoint is recovered exactly.
  let mut starts : Array Point := Array.mkEmpty (mult*(mult+1)/2)
  for m in [1:mult+1] do
    for j in [:m] do
      starts := starts.push ⟨100*j+block, 100*m⟩
  let sorted := starts.qsort Point.lt
  let mut last : Point := ⟨0,1⟩
  let mut gaps := #[]
  for start in sorted do
    let stop : Point := ⟨start.p+1, start.q⟩
    if last.lt start then gaps := gaps.push ⟨last.reduced, start.reduced⟩
    if last.lt stop then last := stop
  if last.lt ⟨1,1⟩ then gaps := gaps.push ⟨last.reduced, ⟨1,1⟩⟩
  return gaps

def cells (gaps : Array Interval) : Array Interval := Id.run do
  let mut queue : Array Point := #[]
  for i in [:11] do queue := queue.push (⟨i,10⟩ : Point).reduced
  for interval in gaps do queue := (queue.push interval.lo).push interval.hi
  let mut seen : Std.HashSet Point := {}
  let mut next := 0
  while next < queue.size do
    let x := queue[next]!
    next := next+1
    if seen.contains x then continue
    let i := firstPassing gaps (fun g => !(g.hi.lt x)) 0 gaps.size
    if i < gaps.size && !(x.lt gaps[i]!.lo) then
      seen := seen.insert x
      queue := queue.push x.shift
  let cuts := seen.toArray.qsort Point.lt
  let mut pieces := #[]
  for g in gaps do
    let mut i := firstPassing cuts (fun x => !(x.lt g.lo)) 0 cuts.size
    while i+1 < cuts.size && !(g.hi.lt cuts[i+1]!) do
      pieces := pieces.push ⟨cuts[i]!,cuts[i+1]!⟩
      i := i+1
  return pieces

structure Counts where
  pieces : Nat
  cyclic : Nat
  branching : Nat
  deriving BEq, Repr

def classify (block mult : Nat) : Except String Counts := do
  let pieces := cells (allowed block mult)
  let mut edges : Array (List Nat) := Array.mkEmpty pieces.size
  for piece in pieces do
    -- One-sided endpoints of the image belong to the same affine branch.
    let digit := 10*piece.lo.p/piece.lo.q
    let image := fun x : Point => (⟨10*x.p-digit*x.q,x.q⟩ : Point)
    let lo := image piece.lo
    let hi := image piece.hi
    let mut targets := []
    let mut i := firstPassing pieces (fun v => lo.lt v.hi) 0 pieces.size
    while i < pieces.size && pieces[i]!.lo.lt hi do
      let target := pieces[i]!
      if target.lo.lt lo || hi.lt target.hi then
        throw "Markov refinement left a partial target intersection"
      targets := i :: targets
      i := i+1
    edges := edges.push targets
  let comps := Lean.SCC.scc (List.range pieces.size) (fun u => edges[u]!)
  let mut label := Array.replicate pieces.size pieces.size
  for comp in comps do
    for v in comp do label := label.set! v comp.head!
  let mut cyclic := 0
  let mut branching := 0
  for comp in comps do
    let mut highest := 0
    for u in comp do
      let internal := edges[u]!.countP (fun v => label[v]! == label[u]!)
      highest := max highest internal
    if highest > 0 then cyclic := cyclic+1
    if highest > 1 then branching := branching+1
  return ⟨pieces.size,cyclic,branching⟩

def readNat (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"unexpected noninteger CSV field {s}")

def verify (path : String) (selected : Option String) : IO Unit := do
  let text ← IO.FS.readFile path
  let lines := (text.trim.splitOn "\n").drop 1
  if lines.length != 100 then throw (IO.userError "expected all 100 words")
  let mut checked := 0
  for (line, index) in lines.zipIdx do
    let fields := line.trim.splitOn ","
    let [word,limit,p0,c0,b0,p1,c1,b1] := fields
      | throw (IO.userError s!"bad CSV row {index+2}")
    let block ← readNat word
    if word.length != 2 || block != index then throw (IO.userError s!"wrong word {word}")
    if selected.isSome && selected != some word then continue
    let m ← readNat limit
    if m == 0 then throw (IO.userError s!"zero threshold for {word}")
    for (n,p,c,b,below) in [(m-1,p0,c0,b0,true),(m,p1,c1,b1,false)] do
      let expected : Counts := ⟨← readNat p, ← readNat c, ← readNat b⟩
      let result ← IO.ofExcept (classify block n)
      if result != expected || (!(result.branching == 0)) != below then
        throw (IO.userError s!"block {word}, limit {n}: got {repr result}, expected {repr expected}")
      checked := checked+1
    if selected.isSome || index%10 == 9 then
      IO.println s!"Verified through {word} ({checked} graphs)."
  if checked == 0 then throw (IO.userError "requested word not found")
  IO.println s!"All {checked} threshold-side checks passed."

end DecimalThresholdCheck

def main (args : List String) : IO Unit :=
  match args with
  | [path] => DecimalThresholdCheck.verify path none
  | [path,word] => DecimalThresholdCheck.verify path (some word)
  | _ => throw (IO.userError "usage: CheckThresholds CSV [TWO_DIGIT_WORD]")
