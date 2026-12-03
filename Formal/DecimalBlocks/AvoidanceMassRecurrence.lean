import Mathlib.Tactic

namespace DecimalBlocks.AvoidanceMassRecurrence

/-- Common denominator for all one-digit exclusions of the first 34 multiples. -/
def D : ℕ := 1444035528936000

abbrev Interval := ℕ × ℕ

def cut (a b c d : ℕ) : Interval := (a*(D/b), c*(D/d))

/-- The allowed half-open intervals, splitting the one crossing 1/2 to keep
    the decimal map affine on each piece. Coordinates are in units of 1/D. -/
def cell : Fin 12 → Interval := fun i =>
  match i.val with
  | 0 => cut 0 1 7 340
  | 1 => cut 24 145 57 340
  | 2 => cut 1 5 67 330
  | 3 => cut 18 55 107 320
  | 4 => cut 2 5 137 340
  | 5 => cut 42 85 1 2
  | 6 => cut 1 2 167 330
  | 7 => cut 3 5 187 310
  | 8 => cut 109 165 227 340
  | 9 => cut 4 5 257 320
  | 10 => cut 129 155 267 320
  | _ => cut 169 170 1 1

private def insertInterval (v : Interval) : List Interval → List Interval
  | [] => [v]
  | w::ws => if v.1 ≤ w.1 then v::w::ws else w :: insertInterval v ws

def forbidden : List Interval :=
  ((List.range 34).flatMap fun k =>
    let m := k+1
    (List.range m).map fun j => cut (10*j+7) (10*m) (10*j+8) (10*m)).foldr insertInterval []

/-- Gaps left by a sweep over the forbidden intervals in increasing left endpoint. -/
def complement (right : ℕ) : List Interval → List Interval
  | [] => if right < D then [(right,D)] else []
  | (a,b)::xs => (if right < a then [(right,a)] else []) ++ complement (max right b) xs

theorem scale_exact : ∀ k : Fin 34, D % (10*(k.val+1)) = 0 := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem safe_sweep :
    complement 0 forbidden =
    [cell 0, cell 1, cell 2, cell 3, cell 4, ((cell 5).1, (cell 6).2),
      cell 7, cell 8, cell 9, cell 10, cell 11] := by decide +kernel

def image (i : Fin 12) : Interval :=
  let a := (cell i).1
  let b := (cell i).2
  let base := 10*a/D*D
  (10*a - base, 10*b - base)

def targets : Fin 12 → List (Fin 12) := ![
  [0,1,2], [8], [0], [3], [0], [11], [0], [0], [8], [0], [3], [11]]

/-- Each image stays inside the unit interval on its decimal branch.
    On the twelve safe cells, intersections are full or empty. -/
theorem markov_cells :
    (cell 5).2 = (cell 6).1 ∧
    (∀ i : Fin 12, (cell i).1 < (cell i).2 ∧ (image i).2 ≤ D) ∧
    (∀ i j : Fin 12,
      if j ∈ targets i then
        (image i).1 ≤ (cell j).1 ∧ (cell j).2 ≤ (image i).2
      else (image i).2 ≤ (cell j).1 ∨ (cell j).2 ≤ (image i).1) := by decide

abbrev State := Fin 12 → ℤ
def adjacency : Matrix (Fin 12) (Fin 12) ℤ :=
  fun j i => if j ∈ targets i then 1 else 0

def step (x : State) : State := adjacency.mulVec x
def density : ℕ → State
  | 0 => 1
  | n+1 => step (density n)

def residual (n : ℕ) : State := density (n+2) - density (n+1) - density n
def witness : State := fun i =>
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => -2
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 4
  | 9 => 0
  | 10 => 0
  | _ => -2

private theorem initial_residual : residual 1 = witness := by
  let a : State := ![6,1,1,2,0,0,0,0,2,0,0,2]
  let b : State := ![7,6,6,2,0,0,0,0,3,0,0,2]
  let c : State := ![13,7,7,2,0,0,0,0,9,0,0,2]
  have ha : step 1 = a := by decide
  have hb : step a = b := by decide
  have hc : step b = c := by decide
  change step (step (step 1)) - step (step 1) - step 1 = witness
  rw [ha,hb,hc]
  decide

private theorem fixed : step witness = witness := by decide

theorem stationary_residual (n : ℕ) : residual (n+1) = witness := by
  induction n with
  | zero => exact initial_residual
  | succ n ih =>
    have hl (x y : State) : step (x-y) = step x-step y := adjacency.mulVec_sub x y
    calc
      _ = step (residual (n+1)) := by simp only [residual, hl]; rfl
      _ = witness := by rw [ih, fixed]

def mass (x : State) : ℚ :=
  ∑ i, 10 * (((cell i).2 - (cell i).1 : ℕ) : ℚ) / D * (x i : ℚ)

def scaledMass : ℕ → ℚ
  | 0 => 1
  | n+1 => mass (density n)

theorem witness_mass : mass witness = 197/8976 := by decide +kernel

/-- The exact unweighted inhomogeneous recurrence of the geometric transfer
    model, starting at N=2. Its interpretation as scaled Lebesgue measure uses
    the decimal inverse branches, each with Jacobian 1/10. -/
theorem mass_recurrence (n : ℕ) :
    scaledMass (n+4) = scaledMass (n+3) + scaledMass (n+2) + 197/8976 := by
  have hl (x y : State) : mass (x-y) = mass x - mass y := by
    simp [mass, mul_sub, Finset.sum_sub_distrib]
  have h := congrArg mass (stationary_residual n)
  simp only [residual, hl, witness_mass] at h
  change mass (density (n+3)) = mass (density (n+2)) + mass (density (n+1)) + _
  linarith only [h]


namespace Weighted

set_option maxHeartbeats 4000000

/-- Refinement at the five changes in the digit indicator for the 35th multiple. -/
def part : Fin 17 → Interval := fun i =>
  match i.val with
  | 0 => cut 0 1 1 50
  | 1 => cut 1 50 7 340
  | 2 => cut 24 145 29 175
  | 3 => cut 29 175 57 340
  | 4 => cell 2
  | 5 => cut 18 55 117 350
  | 6 => cut 117 350 107 320
  | 7 => cell 4
  | 8 => cell 5
  | 9 => cut 1 2 177 350
  | 10 => cut 177 350 167 330
  | 11 => cell 7
  | 12 => cell 8
  | 13 => cell 9
  | 14 => cell 10
  | 15 => cut 169 170 174 175
  | _ => cut 174 175 1 1

def mark : Fin 17 → Bool := fun i =>
  match i.val with
  | 0 => false
  | 1 => true
  | 2 => true
  | 3 => false
  | 4 => false
  | 5 => false
  | 6 => true
  | 7 => false
  | 8 => false
  | 9 => false
  | 10 => true
  | 11 => false
  | 12 => false
  | 13 => false
  | 14 => false
  | 15 => true
  | _ => false

def pred : Fin 17 → List (Fin 17) := fun i =>
  match i.val with
  | 0 => [0,4,7,9,11,13]
  | 1 => [0,4,7,9,11,13]
  | 2 => [0]
  | 3 => [0]
  | 4 => [1]
  | 5 => [5,14]
  | 6 => [5,14]
  | 7 => []
  | 8 => []
  | 9 => []
  | 10 => []
  | 11 => []
  | 12 => [3,12]
  | 13 => []
  | 14 => []
  | 15 => [8,16]
  | _ => [8,16]

def img (i : Fin 17) : Interval :=
  let base := 10*(part i).1/D*D
  (10*(part i).1-base, 10*(part i).2-base)

theorem refines :
    (List.ofFn part).length = 17 ∧
    (∀ i : Fin 17, (part i).1 < (part i).2 ∧ (img i).2 ≤ D ∧
      ∃ j : Fin 12, (cell j).1 ≤ (part i).1 ∧ (part i).2 ≤ (cell j).2) ∧
    (∀ i j : Fin 17, i < j → (part i).2 ≤ (part j).1) ∧
    ((List.ofFn part).map (fun ab => ab.2-ab.1)).sum =
      ((List.ofFn cell).map (fun ab => ab.2-ab.1)).sum := by decide +kernel

theorem geometry :
    (∀ i j : Fin 17,
      if i ∈ pred j then (img i).1 ≤ (part j).1 ∧ (part j).2 ≤ (img i).2
      else (img i).2 ≤ (part j).1 ∨ (part j).2 ≤ (img i).1) ∧
    (∀ i : Fin 17, (pred i).Nodup) ∧
    (∀ i : Fin 17, if mark i then ∃ j : Fin 35,
      (10*j.val+7)*(D/350) ≤ (part i).1 ∧ (part i).2 ≤ (10*j.val+8)*(D/350)
      else ∀ j : Fin 35, (part i).2 ≤ (10*j.val+7)*(D/350) ∨
        (10*j.val+8)*(D/350) ≤ (part i).1) := by decide +kernel

abbrev Row := Fin 17 → ℚ
def step (s : ℚ) (x : Row) (j : Fin 17) : ℚ :=
  ((pred j).map fun i => (if mark i then s else 1)*x i).sum

def dens (s : ℚ) : ℕ → Row
  | 0 => 1
  | n+1 => step s (dens s n)

def res (s : ℚ) (n : ℕ) : Row := dens s (n+2) - dens s (n+1) - s • dens s n
def wit (s : ℚ) (i : Fin 17) : ℚ :=
  match i.val with
  | 5 | 6 | 15 | 16 => -2*s
  | 12 => 6-2*s
  | _ => 0

private theorem initial (s : ℚ) : res s 1 = wit s := by
  funext i
  fin_cases i <;> norm_num [res, dens, step, wit, pred, mark, Matrix.cons_val] <;> ring

private theorem stable (s : ℚ) : step s (wit s) = wit s := by
  funext i
  fin_cases i <;> norm_num [step, wit, pred, mark, Matrix.cons_val]

private theorem linear (s : ℚ) (x y z : Row) :
    step s (x-y-s • z) = step s x-step s y-s • step s z := by
  funext i
  change ((pred i).map _).sum = ((pred i).map _).sum - ((pred i).map _).sum - s*((pred i).map _).sum
  generalize pred i = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem residual_all (s : ℚ) (n : ℕ) : res s (n+1) = wit s := by
  induction n with
  | zero => exact initial s
  | succ n ih =>
    calc
      _ = step s (res s (n+1)) := by simp only [res,linear]; rfl
      _ = wit s := by rw [ih,stable]

def mass (s : ℚ) (x : Row) : ℚ :=
  ∑ i, (10 * (((part i).2-(part i).1 : ℕ) : ℚ) / D * (if mark i then s else 1)) * x i

def constant (s : ℚ) := 79/187 - (3595/8976)*s - (7/680)*(s*(s-1)/2)

theorem witness_mass (s : ℚ) : mass s (wit s) = constant s := by
  norm_num [mass, wit, part, cell, cut, D, mark, constant, Fin.sum_univ_succ, Matrix.cons_val]
  ring

def weightedMass (s : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => mass s (dens s n)

theorem mass_recurrence (s : ℚ) (n : ℕ) :
    weightedMass s (n+4) = weightedMass s (n+3) + s * weightedMass s (n+2) + constant s := by
  have hl (x y z : Row) : mass s (x-y-s • z) = mass s x - mass s y - s * mass s z := by
    simp [mass, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
  have h := congrArg (mass s) (residual_all s n)
  simp only [res, hl, witness_mass] at h
  change mass s (dens s (n+3)) = mass s (dens s (n+2)) + s * mass s (dens s (n+1)) + _
  linarith only [h]

end Weighted

end DecimalBlocks.AvoidanceMassRecurrence
