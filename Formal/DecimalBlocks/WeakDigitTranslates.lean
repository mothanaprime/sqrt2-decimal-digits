import DecimalBlocks.RealDigits
import Mathlib.Tactic

namespace DecimalBlocks.WeakDigitTranslates

def offset (j : Fin 5) : ℕ := ![0, 1, 3, 5, 7] j

def cellDigit (v : Fin 90) (j : Fin 5) : ℕ := ((v.val + 10 * offset j) % 90) / 9

def remaining (v : Fin 90) : ℕ :=
  match v.val with
  | 82 => 4
  | 12 => 3
  | 32 => 2
  | 11 | 31 | 51 | 52 | 81 => 1
  | _ => 0

def step (v : Fin 90) (b : Fin 10) : Fin 90 :=
  ⟨(10*v.val+b.val) % 90, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem cell_certificate : ∀ (v : Fin 90) (b : Fin 10),
    (∃ j : Fin 5, cellDigit v j = 7 ∨ cellDigit v j = 8) ∨
      remaining (step v b) < remaining v := by decide

private theorem remaining_le : ∀ v, remaining v ≤ 4 := by decide

private noncomputable def cell (x : ℝ) (n : ℕ) : Fin 90 :=
  ⟨decimalPrefix (9*x) (n+1) % 90, Nat.mod_lt _ (by decide)⟩

private theorem cell_step (x : ℝ) (n : ℕ) :
    ∃ b : Fin 10, cell x (n+1) = step (cell x n) b := by
  let u := decimalPrefix (9*x) (n+1+1)
  refine ⟨⟨u % 10, Nat.mod_lt _ (by decide)⟩, Fin.ext ?_⟩
  have hu : u / 10 = decimalPrefix (9*x) (n+1) := decimalPrefix_succ_div _ _
  change u % 90 = (10*(decimalPrefix (9*x) (n+1) % 90) + u%10)%90
  omega

private theorem power_residue (n : ℕ) : ∃ t : ℕ, 10^(n+1) = 90*t+10 := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨10*t+1, by rw [pow_succ, ht]; ring⟩

private theorem grid_digit (x : ℝ) (hx : 0 ≤ x) (n c : ℕ) :
    decimalDigit (x + (c : ℝ)/9) n = (((cell x n).val + 10*c)%90)/9 := by
  let g := decimalPrefix (9*x) (n+1)
  have he : (10:ℝ)^(n+1)*(x+(c:ℝ)/9) =
      ((10:ℝ)^(n+1)*(9*x) + ((10^(n+1)*c : ℕ):ℝ))/9 := by push_cast; ring
  have hg : decimalPrefix (x+(c:ℝ)/9) (n+1) = (g+10^(n+1)*c)/9 := by
    unfold decimalPrefix
    rw [he, Nat.floor_div_ofNat, Nat.floor_add_natCast (by positivity)]
    rfl
  obtain ⟨t,ht⟩ := power_residue n
  have hs : 10^(n+1)*c = 90*(t*c)+10*c := by rw [ht]; ring
  change decimalPrefix (x+(c:ℝ)/9) (n+1) % 10 = ((g%90+10*c)%90)/9
  rw [hg, hs]
  omega

private theorem translated_digit (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (j : Fin 5) :
    decimalDigit (x + (offset j : ℝ)/9) n = cellDigit (cell x n) j :=
  grid_digit x hx n (offset j)

/-- Every five consecutive decimal positions, for the actual five translated reals. -/
theorem five_positions (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    ∃ i < 5, ∃ j : Fin 5,
      decimalDigit (x+(offset j : ℝ)/9) (n+i) = 7 ∨
      decimalDigit (x+(offset j : ℝ)/9) (n+i) = 8 := by
  by_contra! none
  have dec (i : ℕ) (hi : i < 5) :
      remaining (cell x (n+i+1)) < remaining (cell x (n+i)) := by
    obtain ⟨b,hb⟩ := cell_step x (n+i)
    rcases cell_certificate (cell x (n+i)) b with ⟨j,hj⟩ | hd
    · rw [← translated_digit x hx] at hj
      exact False.elim (hj.elim (none i hi j).1 (none i hi j).2)
    · rwa [← hb] at hd
  have h₀ := dec 0 (by decide)
  have h₁ := dec 1 (by decide)
  have h₂ := dec 2 (by decide)
  have h₃ := dec 3 (by decide)
  have h₄ := dec 4 (by decide)
  have h := remaining_le (cell x (n+0))
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at h₀ h₁ h₂ h₃ h₄ h
  omega

def secondOffset (nine : Bool) (j : Fin 5) : ℕ :=
  if nine then ![0, 1, 2, 5, 6] j else j.val

private def potential (nine : Bool) (v : Fin 90) : ℕ :=
  if nine then
    match v.val with
    | 2 | 30 | 42 | 52 | 80 => 1
    | 12 | 40 | 41 => 2
    | 0 | 1 => 3
    | _ => 0
  else
    match v.val with
    | 22 | 42 | 78 => 1
    | 52 | 88 => 2
    | 8 | 18 | 19 | 20 | 21 | 32 => 3
    | _ => 0

private def cost (nine : Bool) (a b : ℕ) : ℕ :=
  if nine then (if a = b then 0 else 1) else (if a = 2 then 0 else 1)

private def isHit (nine : Bool) (d : ℕ) : Bool :=
  d == 7 || d == (if nine then 9 else 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem two_certificates : ∀ (nine : Bool) (v : Fin 90) (b : Fin 10),
    cost nine (v.val/9) ((step v b).val/9) + potential nine (step v b) ≤
      potential nine v + (if ∃ j : Fin 5,
        isHit nine (((v.val+10*secondOffset nine j)%90)/9) = true then 4 else 0) := by decide

private theorem potential_bound : ∀ (nine : Bool) (v : Fin 90), potential nine v ≤ 3 := by decide

/-- Counts on the actual input and its five translates. For {1,7} the cost
counts non-2 digits; for {7,9} it counts changes between adjacent digits. -/
theorem transferred_count (nine : Bool) (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    (∑ n ∈ Finset.range N, cost nine (decimalDigit x n) (decimalDigit x (n+1))) ≤
      3 + ∑ n ∈ Finset.range N, (if ∃ j : Fin 5,
        isHit nine (decimalDigit (x+(secondOffset nine j : ℝ)/9) n) = true then 4 else 0) := by
  classical
  let mark := fun n => if ∃ j : Fin 5,
    isHit nine (decimalDigit (x+(secondOffset nine j : ℝ)/9) n) = true then 4 else 0
  let measure := fun n => cost nine (decimalDigit x n) (decimalDigit x (n+1))
  have base (n : ℕ) : decimalDigit x n = (cell x n).val/9 := by
    simpa [Nat.mod_eq_of_lt (cell x n).isLt] using grid_digit x hx n 0
  have each (n : ℕ) : measure n + potential nine (cell x (n+1)) ≤
      potential nine (cell x n) + mark n := by
    obtain ⟨b, hb⟩ := cell_step x n
    have he := two_certificates nine (cell x n) b
    rw [← hb] at he
    simpa only [measure, mark, grid_digit x hx, base] using he
  have sums (k : ℕ) : (∑ n ∈ Finset.range k, measure n) + potential nine (cell x k) ≤
      potential nine (cell x 0) + ∑ n ∈ Finset.range k, mark n := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      have h := each k
      omega
  have h := sums N
  have b := potential_bound nine (cell x 0)
  change (∑ n ∈ Finset.range N, measure n) ≤ 3 + ∑ n ∈ Finset.range N, mark n
  omega

/-- Near a periodic point annihilated by the multiplier, the common
translation moves the unshifted output strictly inside the digit 8. -/
theorem periodic_output_eight (z : ℝ) (a : ℤ) (h : |z - (a-1/9 : ℝ)| < 1/100) :
    ⌊10*z⌋ % 10 = 8 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp h
  have hf : ⌊10*z⌋ = 10*a-2 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [hf]
  omega

/-- Three copies of the same digit determine the first digit after this affine map. -/
theorem three_equal_output (t : ℝ) (a d : ℤ) (hd : 0 ≤ d ∧ d ≤ 9)
    (word : ⌊1000*t⌋ = 1000*a+111*d) :
    ⌊10*(9*t-1/9)⌋ % 10 = 8 := by
  apply periodic_output_eight _ (9*a+d)
  have hw := Int.floor_eq_iff.mp word
  have hlo : (0 : ℝ) ≤ d := by exact_mod_cast hd.1
  have hhi : (d : ℝ) ≤ 9 := by exact_mod_cast hd.2
  push_cast at hw ⊢
  apply abs_lt.mpr
  constructor <;> linarith [hw.1,hw.2]

end DecimalBlocks.WeakDigitTranslates
