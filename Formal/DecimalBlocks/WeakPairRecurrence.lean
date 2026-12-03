import DecimalBlocks.RealDigits
import Mathlib.Tactic

namespace DecimalBlocks.WeakPairRecurrence

def denominator (three : Bool) : ℕ := if three then 33 else 11
def offsets (three : Bool) (j : Fin 5) : ℕ :=
  if three then ![0,1,4,7,30] j else ![0,1,2,6,7] j

def residue (odd : Bool) : ℕ := if odd then 100 else 10
def readShift (three odd : Bool) (v c : ℕ) : ℕ :=
  ((v+residue odd*c)%(10*denominator three))/denominator three

def hit (three odd : Bool) (v : ℕ) : Bool := (List.finRange 5).any fun j =>
  let t := readShift three odd v (offsets three j)
  t == 7 || t == (if three then 3 else 4)

def step (three : Bool) (v b : ℕ) : ℕ := (10*v+b)%(10*denominator three)
def label (three : Bool) (v : ℕ) : ℕ := if three then v/3%10 else v%10

private def rank3 (odd : Bool) (v : ℕ) : ℕ :=
  if hit true odd v then 0 else if odd then
    match v with
    | 324 | 325 => 0
    | 266 | 297 | 298 | 326 | 327 | 328 => 2
    | 293 | 296 | 299 => 3
    | _ => 1
  else
    match v with
    | 24 | 25 => 0
    | 26 | 27 | 28 | 296 | 327 | 328 => 2
    | 323 | 326 | 329 => 3
    | _ => 1

private def rank4 (odd : Bool) (v : ℕ) : ℕ :=
  if odd then
    match v with
    | 16 | 76 => 1
    | 21 => 2
    | 22 => 3
    | _ => 0
  else
    match v with
    | 56 | 106 => 1
    | 1 => 2
    | 2 => 3
    | _ => 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem three_step : ∀ (p : Bool) (v : Fin 330) (b : Fin 10),
    (if label true v.val ≠ 8 then 1 else 0) + rank3 (!p) (step true v b) ≤
      4*(hit true p v.val).toNat + rank3 p v.val := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem four_step : ∀ (p : Bool) (v : Fin 110) (b : Fin 10),
    (if label false v.val ≠ label false (step false v b) then 1 else 0) +
      rank4 (!p) (step false v b) ≤
      4*(hit false p v.val).toNat + (hit false (!p) (step false v b)).toNat +
        rank4 p v.val := by decide

def phase (n : ℕ) : Bool := n%2 == 1

theorem phase_next (n : ℕ) : phase (n+1) = !(phase n) := by
  unfold phase
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;>
    simp [h,show (n+1)%2 = 1-n%2 by omega]

private theorem decimal_power (n : ℕ) : ∃ k : ℕ, 10^(n+1) = 330*k+residue (phase n) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    rw [pow_succ,hk,phase_next]
    cases phase n
    · exact ⟨10*k,by simp [residue]; ring⟩
    · exact ⟨10*k+3,by simp [residue]; ring⟩

noncomputable def cell (three : Bool) (x : ℝ) (n : ℕ) : ℕ :=
  decimalPrefix ((denominator three:ℝ)*x) (n+1) % (10*denominator three)

theorem actual_step (three : Bool) (x : ℝ) (n : ℕ) :
    ∃ b : Fin 10, cell three x (n+1) = step three (cell three x n) b := by
  let u := decimalPrefix ((denominator three:ℝ)*x) (n+1+1)
  refine ⟨⟨u%10, Nat.mod_lt _ (by decide)⟩, ?_⟩
  have hu : u/10 = decimalPrefix ((denominator three:ℝ)*x) (n+1) :=
    decimalPrefix_succ_div _ _
  change u%(10*denominator three) =
    (10*(decimalPrefix ((denominator three:ℝ)*x) (n+1)%(10*denominator three))+u%10)%
    (10*denominator three)
  rw [←hu]
  cases three <;> simp only [denominator,Bool.false_eq_true,if_false,if_true] <;> omega

theorem actual_shift (three : Bool) (x : ℝ) (hx : 0 ≤ x) (n c : ℕ) :
    decimalDigit (x+(c:ℝ)/(denominator three:ℝ)) n =
      readShift three (phase n) (cell three x n) c := by
  let q := denominator three
  let g := decimalPrefix ((q:ℝ)*x) (n+1)
  have hq : 0 < q := by cases three <;> decide
  have hqR : (q:ℝ) ≠ 0 := by positivity
  have he : (10:ℝ)^(n+1)*(x+(c:ℝ)/q) =
      ((10:ℝ)^(n+1)*(q*x) + ((10^(n+1)*c:ℕ):ℝ))/q := by
    push_cast; field_simp; ring
  have hg : decimalPrefix (x+(c:ℝ)/q) (n+1) = (g+10^(n+1)*c)/q := by
    unfold decimalPrefix
    rw [he,Nat.floor_div_natCast,Nat.floor_add_natCast (by positivity)]
    rfl
  obtain ⟨k,hk⟩ := decimal_power n
  have hs : 10^(n+1)*c = 330*(k*c)+residue (phase n)*c := by rw [hk]; ring
  change decimalPrefix (x+(c:ℝ)/q) (n+1)%10 = ((g%(10*q)+residue (phase n)*c)%(10*q))/q
  rw [hg,hs]
  cases three <;> simp only [q,denominator,Bool.false_eq_true,if_false,if_true] <;> omega

theorem actual_label (three : Bool) (x : ℝ) (n : ℕ) :
    label three (cell three x n) = decimalDigit (11*x) n := by
  cases three
  · unfold label cell denominator decimalDigit
    simp
  · let g := decimalPrefix (33*x) (n+1)
    have hg : decimalPrefix (11*x) (n+1) = g/3 := by
      unfold decimalPrefix
      rw [show (10:ℝ)^(n+1)*(11*x) = ((10:ℝ)^(n+1)*(33*x))/3 by ring,
        Nat.floor_div_ofNat]
      rfl
    change (g%330)/3%10 = decimalPrefix (11*x) (n+1)%10
    rw [hg]; omega

noncomputable def hitAt (three : Bool) (x : ℝ) (n : ℕ) : ℕ :=
  (hit three (phase n) (cell three x n)).toNat

private theorem path_budget (cost toll rank : ℕ → ℕ)
    (one : ∀ n, cost n + rank (n+1) ≤ toll n + rank n) (N : ℕ) :
    (∑ n ∈ Finset.range N, cost n) + rank N ≤
      (∑ n ∈ Finset.range N, toll n) + rank 0 := by
  induction N with
  | zero => simp
  | succ N ih => have hh := one N; simp only [Finset.sum_range_succ]; omega

set_option maxRecDepth 16384 in
/-- The finite prefix inequality for the five translates with denominator 33. -/
theorem three_count (x : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, if decimalDigit (11*x) n ≠ 8 then 1 else 0) ≤
    (∑ n ∈ Finset.range N, 4*hitAt true x n)+3 := by
  let r (n : ℕ) := rank3 (phase n) (cell true x n)
  have one (n : ℕ) :
      (if decimalDigit (11*x) n ≠ 8 then 1 else 0) + r (n+1) ≤
      4*hitAt true x n + r n := by
    obtain ⟨b,hb⟩ := actual_step true x n
    let v : Fin 330 := ⟨cell true x n,Nat.mod_lt _ (by decide)⟩
    have h := three_step (phase n) v b
    simpa only [r,hitAt,v,←hb,←phase_next,actual_label] using h
  have h := path_budget _ _ _ one N
  have bound : ∀ (p : Bool) (v : Fin 330), rank3 p v ≤ 3 := by decide
  have h0 := bound (phase 0) ⟨cell true x 0,Nat.mod_lt _ (by decide)⟩
  change r 0 ≤ 3 at h0
  omega

set_option maxRecDepth 16384 in
/-- The finite joint-hit bound for the five translates with denominator 11. -/
theorem four_count (x : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      if decimalDigit (11*x) n ≠ decimalDigit (11*x) (n+1) then 1 else 0) ≤
    (∑ n ∈ Finset.range N, (4*hitAt false x n + hitAt false x (n+1)))+3 := by
  let r (n : ℕ) := rank4 (phase n) (cell false x n)
  have one (n : ℕ) :
      (if decimalDigit (11*x) n ≠ decimalDigit (11*x) (n+1) then 1 else 0) + r (n+1) ≤
      (4*hitAt false x n + hitAt false x (n+1)) + r n := by
    obtain ⟨b,hb⟩ := actual_step false x n
    let v : Fin 110 := ⟨cell false x n,Nat.mod_lt _ (by decide)⟩
    have h := four_step (phase n) v b
    simpa only [r,hitAt,v,←hb,←phase_next,actual_label] using h
  have h := path_budget _ _ _ one N
  have bound : ∀ (p : Bool) (v : Fin 110), rank4 p v ≤ 3 := by decide
  have h0 := bound (phase 0) ⟨cell false x 0,Nat.mod_lt _ (by decide)⟩
  change r 0 ≤ 3 at h0
  omega

end DecimalBlocks.WeakPairRecurrence
