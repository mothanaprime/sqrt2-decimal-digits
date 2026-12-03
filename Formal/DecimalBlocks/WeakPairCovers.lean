import DecimalBlocks.RealDigits
import Mathlib.Tactic

namespace DecimalBlocks.WeakPairCovers

/-- The nine rows are indexed by the companion digit, omitting 7. -/
def companion (r : Fin 9) : ℕ := ![0,1,2,3,4,5,6,8,9] r

def period (r : Fin 9) : ℕ := ![2,3,3,3,2,3,3,3,2] r

def offsets (r : Fin 9) : List ℕ := ![
  [0,19,39,59,80], [0,102,202,252,372,482], [0,102,212,272,382],
  [0,102,212,222,332,442], [0,2,22,42,62,82], [0,102,212,222,552,662],
  [0,210,430,647,880], [0,120,340,558,770], [0,9,19,29,59,70]] r

def hits (r : Fin 9) (u : ℕ) : Bool :=
  (List.range (period r)).any fun i =>
    let d := u / 10^i % 10
    d == 7 || d == companion r

def certifies (r : Fin 9) (u a : ℕ) : Bool :=
  hits r ((u+a)%(10^period r)) && (a == 0 || hits r ((u+a+1)%(10^period r)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem table : ∀ (r : Fin 9) (u : Fin (10^period r)),
    (offsets r).any (certifies r u) = true := by decide

private theorem parameters : ∀ r : Fin 9,
    1 < 10^period r ∧ ∀ a ∈ offsets r, a < 10^period r - 1 := by decide

private theorem power_decomposition (B n : ℕ) (hB : 1 < B) :
    ∃ t : ℕ, B^(n+1) = (B-1)*(B*t+1)+1 := by
  obtain ⟨D,rfl⟩ : ∃ D, B=D+1 := ⟨B-1,by omega⟩
  simp only [Nat.add_sub_cancel]
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨(D+1)*t+1,by rw [pow_succ, ht]; ring⟩

/-- At a multiple of the period, adding the recurring block a changes the
integer-coded block by a and at most one unit of carry from the right. -/
theorem aligned_block (B n a : ℕ) (hB : 1 < B) (ha : a < B-1)
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ e : ℕ, e ≤ 1 ∧ (a=0 → e=0) ∧
      ⌊(B:ℝ)^(n+1)*(x+a/(B-1:ℝ))⌋₊ % B =
      (⌊(B:ℝ)^(n+1)*x⌋₊ % B+a+e) % B := by
  obtain ⟨t,ht⟩ := power_decomposition B n hB
  have hBr : (1:ℝ) < B := by exact_mod_cast hB
  have har : (a:ℝ) < B-1 := by
    have h : (a : ℝ) < (↑(B-1:ℕ) : ℝ) := by exact_mod_cast ha
    simpa [Nat.cast_sub (show 1 ≤ B by omega)] using h
  have hd : (B:ℝ)-1 ≠ 0 := by linarith
  have ht' : (B:ℝ)^(n+1) = (B-1)*((B:ℝ)*t+1)+1 := by
    have h := congrArg (fun k : ℕ => (k:ℝ)) ht
    push_cast [Nat.cast_sub (show 1 ≤ B by omega)] at h
    exact h
  let z := (B:ℝ)^(n+1)*x
  let f := (a:ℝ)/(B-1)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hf : 0 ≤ f := div_nonneg (by positivity) (by linarith)
  have hf' : f < 1 := (div_lt_one (by linarith : (0:ℝ)<B-1)).mpr har
  have heq : (B:ℝ)^(n+1)*(x+(a:ℝ)/(B-1)) = (z+f)+(((B*t+1)*a:ℕ):ℝ) := by
    dsimp [z,f]; push_cast; rw [ht']; field_simp [hd]; ring
  have lower : ⌊z⌋₊ ≤ ⌊z+f⌋₊ := Nat.floor_mono (by linarith)
  have upper : ⌊z+f⌋₊ < ⌊z⌋₊+2 := by
    apply (Nat.floor_lt' (by omega)).mpr
    push_cast
    linarith only [Nat.lt_floor_add_one z,hf']
  refine ⟨⌊z+f⌋₊-⌊z⌋₊,by omega,?_,?_⟩
  · rintro rfl
    simp [f]
  · rw [heq,Nat.floor_add_natCast (by linarith)]
    change (⌊z+f⌋₊+(B*t+1)*a)%B = (⌊z⌋₊%B + a + (⌊z+f⌋₊-⌊z⌋₊))%B
    rw [show (B*t+1)*a = a+B*(t*a) by ring, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
    have := Nat.sub_add_cancel lower
    rw [Nat.add_comm (⌊z⌋₊%B + a), ← Nat.add_assoc, Nat.add_comm _ (⌊z⌋₊%B),
      Nat.add_assoc, Nat.mod_add_mod]
    congr 1
    omega

/-- In every aligned period, the decimal block of one specified real translate
contains a target digit (tested at all positions, including leading zeroes). -/
theorem every_aligned_block (r : Fin 9) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∃ a ∈ offsets r, hits r (⌊((10^period r:ℕ):ℝ)^(n+1)*
      (x+(a:ℝ)/(((10^period r:ℕ):ℝ)-1))⌋₊ % (10^period r)) = true := by
  let B := 10^period r
  let u : Fin B := ⟨⌊(B:ℝ)^(n+1)*x⌋₊ % B, Nat.mod_lt _ (by
    have := (parameters r).1
    dsimp [B]; omega)⟩
  obtain ⟨a,ha,hc⟩ := List.any_eq_true.mp (table r u)
  refine ⟨a,ha,?_⟩
  obtain ⟨e,he,hzero,heq⟩ := aligned_block B n a (parameters r).1
    ((parameters r).2 a ha) x hx
  change hits r (⌊(B:ℝ)^(n+1)*(x+a/(B-1:ℝ))⌋₊ % B) = true
  rw [heq]
  change hits r ((u.val+a+e)%B) = true
  change (hits r ((u.val+a)%B) && (a == 0 || hits r ((u.val+a+1)%B)))=true at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  rcases (show e=0 ∨ e=1 by omega) with h|h
  · simpa [h] using hc.1
  · rcases hc.2 with hzero'|hpos
    · have := hzero hzero'; omega
    · simpa [h] using hpos

/-- The columns of the five four-digit recurring offsets, rightmost first. -/
private def fiveSevenColumn (h : Fin 4) : List ℕ := ![
  [0,6,3,9,2], [8,4,9,3,2], [2,8,3,6,9], [3,0,4,6,9]] h

private def fiveSevenStates : Nat → List ℕ
  | 0 => List.range 32
  | 1 => [0,8,10,14,30,31]
  | 2 => [0,5,15,31]
  | 3 => [0,26,31]
  | _ => [0,31]

private def columnTransition (column : List ℕ) (s digit : ℕ) : Option ℕ :=
  let totals := column.zipIdx.map fun (a, j) => digit+a+s/2^j%2
  if totals.any (fun v => v%10 == 5 || v%10 == 7) then none
  else some ((totals.zipIdx.map fun (v, j) => v/10*2^j).sum)

set_option maxRecDepth 16000 in
theorem five_seven_carry_certificate : ∀ (h : Fin 4) (s : Fin 32) (digit : Fin 10),
    s.val ∈ fiveSevenStates h.val →
    (match columnTransition (fiveSevenColumn h) s.val digit.val with
    | none => true
    | some t => decide (t ∈ fiveSevenStates (h.val+1) ∧
        (s.val=0 → digit.val=0 ∧ t=0) ∧ (s.val=31 → digit.val=9 ∧ t=31))) = true := by decide

end DecimalBlocks.WeakPairCovers
