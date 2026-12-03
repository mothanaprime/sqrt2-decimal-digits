import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowTightChains

/-- Normalization removes the alternating signs from a chain modulo a divisor of N+1. -/
theorem alternating_walk {K : Type*} [CommRing K] (p : ℕ → K) (ε : K)
    (step : ∀ j, p (j+1) = -p j + (-1)^j * ε) (n : ℕ) :
    p n = (-1)^n * (p 0 - (n:K)*ε) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step, ih, pow_succ, Nat.cast_succ]
    ring

/-- Pointwise, the squared norm in a tight chain has the indicated roots. -/
theorem normalized_norm {K : Type*} [CommRing K] (p Q ε : K) (j : ℕ) :
    ((-1)^j * (p - (j:K)*ε))^2 - 2*((-1)^j*Q)^2 =
    (p-(j:K)*ε)^2 - 2*Q^2 := by
  have h : ((-1 : K)^j)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
  rw [mul_pow, mul_pow, h, one_mul, one_mul]

/-- The class of Q up to sign, listed in multiplication-by-10 order modulo 7. -/
def qClass (a : Fin 3) : ℕ := if a.val = 0 then 1 else if a.val = 1 then 3 else 2

def good (a : Fin 3) (w : Fin 21) : Bool :=
  decide (w.val % 3 ≠ 0 ∧ w.val^2 % 7 ≠ 2*(qClass a)^2 % 7)

def residue (z : ℤ) : Fin 21 := ⟨(z % 21).toNat % 21, Nat.mod_lt _ (by decide)⟩
def nextClass (a : Fin 3) : Fin 3 := ⟨(a.val+1) % 3, Nat.mod_lt _ (by decide)⟩
def unitDigit (h : Fin 4) : ℤ :=
  if h.val = 0 then 1 else if h.val = 1 then 3 else if h.val = 2 then 7 else 9

/-- Entries not visited by a prime row can be assigned an arbitrary potential. -/
def potential (a : Fin 3) (w : Fin 21) : ℤ :=
  match a.val, w.val with
  | 0, 2 => -12 | 0, 8 => -9 | 0, 13 => -3 | 0, 14 => -6
  | 0, 19 => -3 | 0, 20 => -3
  | 1, 1 => -4 | 1, 4 => -1 | 1, 7 => -4 | 1, 8 => -10
  | 1, 10 => -1 | 1, 11 => -4 | 1, 13 => -1 | 1, 14 => -7
  | 1, 17 => -1 | 1, 20 => -4
  | 2, 2 => -2 | 2, 4 => -2 | 2, 5 => -11 | 2, 10 => -2
  | 2, 11 => -8 | 2, 17 => -5 | 2, 19 => -2
  | _, _ => 0

theorem potential_range : ∀ (a : Fin 3) (w : Fin 21),
    -12 ≤ potential a w ∧ potential a w ≤ 0 := by decide

/-- With no excess gap the sign switches and the normalized correction is -1. -/
theorem tight_edge : ∀ (a : Fin 3) (w : Fin 21),
    let w' := residue (1-13*(w.val:ℤ))
    good a w → good a w' → potential a w' - potential a w ≤ -3 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
/-- For one unit of excess, a correction of magnitude 1 preserves the error sign. -/
theorem one_extra_edge : ∀ (a : Fin 3) (w : Fin 21) (h : Fin 4) (same : Bool),
    let w' := residue ((if same then 1 else -1)*(130*(w.val:ℤ)-unitDigit h))
    (h.val = 0 → same = true) → good a w → good (nextClass a) w' →
      potential (nextClass a) w' - potential a w ≤ 8 := by decide

theorem two_extra_edge (a a' : Fin 3) (w w' : Fin 21) {g : ℕ} (hg : 2 ≤ g) :
    potential a' w' - potential a w ≤ 11*(g:ℤ)-3 := by
  obtain ⟨h₀,_⟩ := potential_range a w
  obtain ⟨_,h₁⟩ := potential_range a' w'
  omega

/-- Phases 0 through 10 form the critical cycle; phase 11 can only move to
the sink 12. No positive-length zero-slack path can leave phase 12. -/
def phase (a : Fin 3) (w : Fin 21) : ℕ :=
  match a.val, w.val with
  | 0, 2 => 0 | 1, 20 => 1 | 1, 14 => 2 | 1, 8 => 3
  | 2, 2 => 4 | 2, 17 => 5 | 2, 11 => 6 | 0, 5 => 7
  | 0, 20 => 8 | 0, 14 => 9 | 0, 8 => 10
  | 1, 17 => 11 | 2, 5 => 11 | _, _ => 12

abbrev StepLabel := Bool × ℕ × Bool

def cycleLabel (i : ℕ) (alternative : Bool) : StepLabel :=
  match i with
  | 0 => if alternative then (true,7,false) else (true,9,true)
  | 3 => (true,9,true)
  | 6 => (true,7,false)
  | _ => (false,1,false)

def criticalTransition (start finish : ℕ) (lab : StepLabel) : Bool :=
  if start < 11 then
    if finish < 11 then
      decide (finish = (start+1)%11 ∧ (lab = cycleLabel start false ∨ lab = cycleLabel start true))
    else true
  else start == 11 && finish == 12

theorem critical_tight : ∀ (a : Fin 3) (w : Fin 21),
    let w' := residue (1-13*(w.val:ℤ))
    good a w → good a w' → potential a w' - potential a w = -3 →
    criticalTransition (phase a w) (phase a w') (false,1,false) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem critical_one_extra : ∀ (a : Fin 3) (w : Fin 21) (h : Fin 4) (same : Bool),
    let w' := residue ((if same then 1 else -1)*(130*(w.val:ℤ)-unitDigit h))
    (h.val = 0 → same = true) → good a w → good (nextClass a) w' →
    potential (nextClass a) w' - potential a w = 8 →
    criticalTransition (phase a w) (phase (nextClass a) w') (true,(unitDigit h).toNat,same) := by decide

/-- Iterate labels modulo 17 for k = 45 (mod 48), testing the norm at
every point, including both endpoints. The offset is a multiple of 17. -/
def survives17 : List StepLabel → ℕ → ℕ → Bool
  | [], w, z => (w*w)%17 != (2*z*z)%17
  | (extra,h,same)::tail, w, z =>
    let scale := if extra then 110 else 11
    let v := (scale*w+170-h)%17
    (w*w)%17 != (2*z*z)%17 && survives17 tail (if same then v else (17-v)%17) ((scale*z)%17)

def lap17 (alternative : Bool) := (List.range 11).map (fun i => cycleLabel i alternative)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem no_three_laps : ∀ (w z : Fin 17) (a b c : Bool),
    z.val ≠ 0 → survives17 (lap17 a ++ lap17 b ++ lap17 c) w.val z.val = false := by decide

set_option maxRecDepth 8192 in
/-- When 17 divides Q, three laps force the single viable anchor residue. -/
theorem singular_anchor : ∀ (w : Fin 17) (a b c : Bool),
    survives17 (lap17 a ++ lap17 b ++ lap17 c) w.val 0 → w.val = 2 := by decide

def advanceW (modulus base : ℕ) (step : StepLabel) (w : ℕ) : ℕ :=
  let (extra,h,same) := step
  let scale := if extra then 10*base else base
  let v := (scale*w + 10*modulus-h)%modulus
  if same then v else (modulus-v)%modulus

theorem singular_successor :
    survives17 (lap17 true) 2 0 = false ∧
    (lap17 false).foldl (fun w l => advanceW 17 11 l w) 2 = 2 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- For the forced lap, the residue mod 281 translates by 202 while Q
changes sign whenever k = 141 (mod 336). -/
theorem forced_translation :
    10^28%281=1 ∧ 10^141%281=10 ∧ 10^14%281=280 ∧ 132^2%281=2 ∧
    Nat.Prime 281 ∧ Nat.Coprime 202 281 ∧
    ∀ w : Fin 281,
      (lap17 false).foldl (fun v l => advanceW 281 10 l v) w.val = (w.val+202)%281 := by decide

/-- Only magnitude 9 and an unchanged sign can join two full six-point
chains when the denominator vanishes modulo 7. -/
theorem six_bridge : ∀ (h : Fin 4) (same : Bool),
    residue ((if same then 1 else -1)*(130*20-unitDigit h)) = 8 →
    unitDigit h = 9 ∧ same = true := by decide

def sixLabels : List StepLabel := List.replicate 5 (false,1,false) ++ [(true,9,true)]

theorem six_translation :
    10^22%23=1 ∧ 10^141%23=20 ∧ (6*141+1)%22=11 ∧ 10^11%23=22 ∧ 5^2%23=2 ∧
    Nat.Prime 23 ∧ Nat.Coprime 18 23 ∧
    ∀ w : Fin 23,
      sixLabels.foldl (fun v l => advanceW 23 20 l v) w.val = (w.val+18)%23 := by decide

end DecimalBlocks.PrimeWindowTightChains
