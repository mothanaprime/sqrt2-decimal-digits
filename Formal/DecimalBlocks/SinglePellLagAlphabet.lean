import Mathlib.Tactic
import DecimalBlocks.RepeatedNines

namespace DecimalBlocks.SinglePellLagAlphabet

def target : ℕ := 414213562373095048801688724209698

def prefixDigits : List ℕ := [4,1,4,2,1,3,5,6,2,3,7,3,0,9,5,0,4,8,8,0,1,6,8,8,7,2,4,2,0,9,6,9,8]

theorem decoded_prefix : Nat.ofDigits 10 prefixDigits.reverse = target := by decide +kernel

/-- Exact 33 decimal digits with a margin greater than 27 times 10^-36
on both sides; this also tolerates every finer hit. -/
theorem target_margin :
    (target : ℝ) / 10^33 + 27/10^36 < Real.sqrt 2 - 1 ∧
    Real.sqrt 2 - 1 < ((target:ℝ)+1)/10^33 - 27/10^36 := by
  constructor
  · rw [lt_sub_iff_add_lt, Real.lt_sqrt (by positivity)]
    norm_num [target]
  · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num [target])]
    norm_num [target]

/-- The digit sum is on the left of the plus sign; the right carry comes
from less significant positions, and the left one goes to the next column. -/
def permits (sums : List ℕ) (v : ℕ) (left right : Bool) : Bool :=
  sums.any fun s => s + right.toNat == v + 10 * left.toNat

def possible (sums : List ℕ) : List ℕ → Bool × Bool
  | [] => (true,true)
  | v :: vs =>
    let next := possible sums vs
    let works := fun left =>
      (permits sums v left false && next.1) || (permits sums v left true && next.2)
    (works false, works true)

def sumsOfFour (a b c d : ℕ) : List ℕ :=
  [a+a,a+b,a+c,a+d,b+b,b+c,b+d,c+c,c+d,d+d]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- A concrete bound on the longest surviving prefix, checked by the kernel.
The carry at either end of the inspected word is unrestricted. -/
theorem all_four_rejected :
    ∀ a b c d : Fin 10, a < b → b < c → c < d →
    possible (sumsOfFour a b c d) prefixDigits = (false,false) := by
  decide +kernel

inductive CarryPath (sums : List ℕ) : List ℕ → Bool → Prop where
  | nil (left) : CarryPath sums [] left
  | cons {v vs left right} : permits sums v left right = true →
      CarryPath sums vs right → CarryPath sums (v::vs) left

theorem possible_of_path {sums vs : List ℕ} {left : Bool} (h : CarryPath sums vs left) :
    (if left then (possible sums vs).2 else (possible sums vs).1) = true := by
  induction h with
  | nil left => cases left <;> rfl
  | @cons v vs left right hp _ ih =>
    cases left <;> cases right <;> simp_all [possible]

theorem no_four_digit_path (a b c d : Fin 10) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (left : Bool) :
    ¬ CarryPath (sumsOfFour a b c d) prefixDigits left := by
  intro hp
  have h := possible_of_path hp
  rw [all_four_rejected a b c d hab hbc hcd] at h
  cases left <;> cases h

private theorem actual_carry (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ) :
    ∃ c : Bool, decimalPrefix (u+v) k = decimalPrefix u k + decimalPrefix v k + c.toNat := by
  let m := (10:ℝ)^k
  have a : 0 ≤ m*u := by dsimp [m]; positivity
  have b : 0 ≤ m*v := by dsimp [m]; positivity
  have lo := Int.le_floor_add (m*u) (m*v)
  have hi := Int.le_floor_add_floor (m*u) (m*v)
  rw [← Int.natCast_floor_eq_floor a, ← Int.natCast_floor_eq_floor b,
    ← Int.natCast_floor_eq_floor (add_nonneg a b)] at lo hi
  change ∃ c : Bool, ⌊m*(u+v)⌋₊ = ⌊m*u⌋₊ + ⌊m*v⌋₊ + c.toNat
  rw [mul_add]
  by_cases eq : ⌊m*u + m*v⌋₊ = ⌊m*u⌋₊ + ⌊m*v⌋₊
  · exact ⟨false, by simpa using eq⟩
  · exact ⟨true, by simp; omega⟩

private theorem path_of_columns (sums : List ℕ) (carry : ℕ → Bool)
    (ws : List ℕ) (k : ℕ)
    (cols : ∀ i : Fin ws.length,
      permits sums ws[i] (carry (k+i.val)) (carry (k+i.val+1)) = true) :
    CarryPath sums ws (carry k) := by
  induction ws generalizing k with
  | nil => exact .nil _
  | cons v ws ih =>
    have first := cols ⟨0,by simp⟩
    apply CarryPath.cons (right := carry (k+1)) (by simpa using first)
    apply ih
    intro i
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using cols i.succ

/-- The automaton reads the usual decimal digits of the actual sum of two
nonnegative real numbers with the usual addition carries. -/
theorem actual_sum_path (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (sums ws : List ℕ)
    (out : ∀ i : Fin ws.length, ws[i] = decimalDigit (u+v) i)
    (allowed : ∀ i : Fin ws.length, decimalDigit u i + decimalDigit v i ∈ sums) :
    ∃ left, CarryPath sums ws left := by
  choose c hc using actual_carry u v hu hv
  refine ⟨c 0, path_of_columns sums c ws 0 ?_⟩
  intro i
  simp only [Nat.zero_add]
  rw [out]
  apply List.any_eq_true.mpr
  refine ⟨_, allowed i, beq_iff_eq.mpr ?_⟩
  have place (a : ℝ) (j : ℕ) : decimalPrefix a (j+1) =
      10*decimalPrefix a j + decimalDigit a j := by
    have h := decimalPrefix_succ_div a j
    unfold decimalDigit
    omega
  have eq := hc (i.val+1)
  rw [place, place u, place v, hc] at eq
  omega

theorem actual_four_excluded {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (a b c d : Fin 10) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (out : ∀ i : Fin prefixDigits.length, prefixDigits[i] = decimalDigit (u+v) i) :
    ∃ i : Fin prefixDigits.length,
      decimalDigit u i + decimalDigit v i ∉ sumsOfFour a b c d := by
  by_contra! h
  obtain ⟨left,path⟩ := actual_sum_path u v hu hv _ _ out h
  exact no_four_digit_path a b c d hab hbc hcd left path

private theorem digits_numeric : ∀ i : Fin prefixDigits.length,
    prefixDigits[i] = target / 10^(32-i.val) % 10 := by decide +kernel

private theorem near_digits (t : ℝ) (ht : 0 ≤ t) (m : ℕ)
    (near : |t - (m + (Real.sqrt 2-1))| ≤ 27/10^36) :
    ∀ i : Fin prefixDigits.length, prefixDigits[i] = decimalDigit t i := by
  have low := target_margin.1
  have high := target_margin.2
  have close := abs_le.mp near
  have pre : decimalPrefix t 33 = target + m*10^33 := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    constructor <;> norm_num at * <;> linarith
  intro i
  have hi : i.val < 33 := i.isLt
  have place : i.val+1+(32-i.val) = 33 := by omega
  have div := decimalPrefix_dropPlaces t (i.val+1) (32-i.val)
  rw [place,pre] at div
  have split : m*10^33 = m*10^(i.val+1) * 10^(32-i.val) := by
    rw [mul_assoc, ← pow_add,place]
  rw [split,Nat.add_mul_div_right _ _ (by positivity)] at div
  rw [digits_numeric,decimalDigit,← div]
  have factor : m*10^(i.val+1) = 10 * (m*10^i.val) := by rw [pow_succ]; ring
  rw [factor,Nat.add_mul_mod_self_left]

private theorem sum_in_four {a b c d y z : ℕ} (hy : y ∈ [a,b,c,d]) (hz : z ∈ [a,b,c,d]) :
    y+z ∈ sumsOfFour a b c d := by
  simp at hy hz
  rcases hy with h|h|h|h <;> rcases hz with g|g|g|g <;>
    subst y <;> subst z <;> simp [sumsOfFour, Nat.add_comm]

/-- A numerical near hit gives an actual position in one of the two real
input words outside any nominated four-element decimal alphabet. -/
theorem near_sum_excludes_four {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (m : ℕ)
    (near : |u+v - (m + (Real.sqrt 2-1))| ≤ 27/10^36)
    (a b c d : Fin 10) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ i : Fin prefixDigits.length,
      decimalDigit u i ∉ [a.val,b.val,c.val,d.val] ∨
      decimalDigit v i ∉ [a.val,b.val,c.val,d.val] := by
  obtain ⟨i,hi⟩ := actual_four_excluded hu hv a b c d hab hbc hcd
    (near_digits (u+v) (add_nonneg hu hv) m near)
  exact ⟨i,not_and_or.mp (fun h => hi (sum_in_four h.1 h.2))⟩

private theorem shift_digit (x : ℝ) (t i : ℕ) :
    decimalDigit ((10:ℝ)^t*x) i = decimalDigit x (t+i) := by
  simp only [decimalDigit,decimalPrefix]
  rw [Nat.add_assoc, pow_add]
  congr 2
  ring

/-- The exact single-Pell-hit hypothesis of the question, at every
precision N >= 36, excludes each four-digit alphabet in actual sqrt(2)
positions I+i and d+i, with i among the first 33 digits. -/
theorem pell_hit_excludes_four (I d N : ℕ) (p : ℤ) (hN : 36 ≤ N)
    (hit : |((10:ℝ)^I + 10^d - 1)*Real.sqrt 2 - p| ≤ 27/10^N)
    (a b c e : Fin 10) (hab : a < b) (hbc : b < c) (hce : c < e) :
    ∃ i : Fin 33,
      decimalDigit (Real.sqrt 2) (I+i.val) ∉ [a.val,b.val,c.val,e.val] ∨
      decimalDigit (Real.sqrt 2) (d+i.val) ∉ [a.val,b.val,c.val,e.val] := by
  have powle : (10:ℝ)^36 ≤ 10^N := pow_le_pow_right₀ (by norm_num) hN
  have eps : (27:ℝ)/10^N ≤ 27/10^36 := by
    gcongr
  have bound := hit.trans eps
  have lowerI : (1:ℝ) ≤ 10^I := one_le_pow₀ (by norm_num)
  have lowerD : (1:ℝ) ≤ 10^d := one_le_pow₀ (by norm_num)
  have sq : (1:ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have base : (1:ℝ) ≤ ((10:ℝ)^I + 10^d - 1)*Real.sqrt 2 := by
    calc _ = 1*1 := by ring
         _ ≤ _ := mul_le_mul (by linarith) sq.le (by norm_num) (by linarith)
  have pint : 0 ≤ p := by
    have upper := (abs_le.mp bound).2
    have : (0:ℝ) ≤ p := by norm_num at upper; linarith
    exact_mod_cast this
  have near : |(10:ℝ)^I*Real.sqrt 2 + 10^d*Real.sqrt 2 -
      ((↑(p.toNat+1):ℝ) + (Real.sqrt 2-1))| ≤ 27/10^36 := by
    rw [Nat.cast_add, Nat.cast_one, ← Int.cast_natCast (R := ℝ) p.toNat,
      Int.toNat_of_nonneg pint]
    convert bound using 2
    ring
  have h := near_sum_excludes_four (u := (10:ℝ)^I*Real.sqrt 2)
    (v := (10:ℝ)^d*Real.sqrt 2) (by positivity) (by positivity)
    (p.toNat+1) near a b c e hab hbc hce
  simpa only [shift_digit] using h

end DecimalBlocks.SinglePellLagAlphabet
