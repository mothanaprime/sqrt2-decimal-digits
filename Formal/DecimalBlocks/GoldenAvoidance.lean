import Mathlib.Tactic

namespace DecimalBlocks.GoldenAvoidance

/-- A decimal word over 0,2 without adjacent twos. Every initial 2 is either
    the last letter or is followed by a forced zero. -/
inductive Word : ℕ → Type
  | nil : Word 0
  | singleTwo : Word 1
  | zero {n : ℕ} : Word n → Word (n+1)
  | twoZero {n : ℕ} : Word n → Word (n+2)

def twos : {n : ℕ} → Word n → ℕ
  | _, .nil => 0
  | _, .singleTwo => 1
  | _, .zero w => twos w
  | _, .twoZero w => twos w + 1

def words : (n : ℕ) → List (Word n)
  | 0 => [.nil]
  | 1 => [.zero .nil, .singleTwo]
  | n+2 => ((words (n+1)).map .zero) ++ ((words n).map .twoZero)

theorem mem_words {n : ℕ} (w : Word n) : w ∈ words n := by
  induction w with
  | nil => simp [words]
  | singleTwo => simp [words]
  | @zero n w ih =>
    cases n with
    | zero => cases w; simp [words]
    | succ n => exact List.mem_append_left _ (List.mem_map.mpr ⟨w, ih, rfl⟩)
  | twoZero w ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨w, ih, rfl⟩)

theorem nodup_words (n : ℕ) : (words n).Nodup := by
  induction n using Nat.twoStepInduction with
  | zero => simp [words]
  | one => simp [words]
  | more n hn hn1 =>
    rw [words]
    apply List.Nodup.append
    · exact hn1.map fun _ _ he => Word.zero.inj he
    · exact hn.map fun _ _ he => Word.twoZero.inj he
    · intro w hw hz
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
      obtain ⟨v, _, h⟩ := List.mem_map.mp hz
      cases h

def totalWeight {n : ℕ} (s : ℝ) (ws : List (Word n)) : ℝ :=
  (ws.map (fun w => s ^ twos w)).sum

def F (s : ℝ) (n : ℕ) : ℝ := totalWeight s (words n)

private theorem weight_twoZero {n : ℕ} (s : ℝ) (ws : List (Word n)) :
    totalWeight s (ws.map .twoZero) = s * totalWeight s ws := by
  induction ws with
  | nil => simp [totalWeight]
  | cons w ws ih =>
    simpa [totalWeight, twos, pow_succ, mul_add, add_mul, mul_comm s] using
      congrArg (fun x => s^(twos w+1)+x) ih

theorem weight_recurrence (s : ℝ) (n : ℕ) :
    F s (n+2) = F s (n+1) + s * F s n := by
  change totalWeight s (((words (n+1)).map .zero) ++ ((words n).map .twoZero)) = _
  rw [show ∀ (k : ℕ) (xs ys : List (Word k)),
      totalWeight s (xs++ys) = totalWeight s xs + totalWeight s ys by
    intro k xs ys; simp [totalWeight]]
  rw [weight_twoZero]
  simp [totalWeight, F, List.map_map, Function.comp_def, twos]

theorem tilted_bound (n : ℕ) : F (3/4) n ≤ 2 * (3/2 : ℝ)^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [F, totalWeight, words, twos]
  | one => norm_num [F, totalWeight, words, twos]
  | more n hn hn1 =>
    rw [weight_recurrence]
    calc
      _ ≤ 2*(3/2 : ℝ)^(n+1)+(3/4)*(2*(3/2 : ℝ)^n) :=
        add_le_add hn1 (mul_le_mul_of_nonneg_left hn (by norm_num))
      _ = _ := by rw [pow_succ, pow_add]; ring

def sparseCount {n : ℕ} (ws : List (Word n)) : ℕ :=
  (ws.filter (fun w => decide (4 * twos w ≤ n))).length

/-- Each word with at most a quarter of its digits equal to 2 carries
    weight at least (3/4)^(n/4). -/
theorem sparse_weight_bound {n : ℕ} (ws : List (Word n)) :
    (sparseCount ws : ℝ) * (3/4 : ℝ)^(n/4) ≤ totalWeight (3/4) ws := by
  induction ws with
  | nil => simp [sparseCount, totalWeight]
  | cons w ws ih =>
    by_cases h : 4*twos w ≤ n
    · have hp : (3/4 : ℝ)^(n/4) ≤ (3/4 : ℝ)^twos w :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      simpa [sparseCount, totalWeight, h, add_mul, add_comm] using add_le_add hp ih
    · have hp : 0 ≤ (3/4 : ℝ)^twos w := by positivity
      simpa [sparseCount, totalWeight, h] using add_le_add hp ih

theorem sparse_count_bound (n : ℕ) :
    (sparseCount (words n) : ℝ) * (3/4 : ℝ)^(n/4) ≤ 2 * (3/2 : ℝ)^n :=
  (sparse_weight_bound (words n)).trans (tilted_bound n)

theorem word_count_lower (n : ℕ) :
    ((1 + Real.sqrt 5)/2)^n ≤ ((words n).length : ℝ) := by
  let g : ℝ := (1 + Real.sqrt 5)/2
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hg : g^2 = g+1 := by dsimp [g]; nlinarith
  change g^n ≤ _
  induction n using Nat.twoStepInduction with
  | zero => norm_num [words]
  | one =>
    simp [words, g]
    nlinarith [Real.sqrt_nonneg 5]
  | more n hn hn1 =>
    rw [words, List.length_append, List.length_map, List.length_map, Nat.cast_add]
    calc
      g^(n+2) = g^(n+1) + g^n := by rw [pow_add, hg, pow_succ]; ring
      _ ≤ _ := add_le_add hn1 hn

theorem growth_gap : (27/4 : ℝ) < ((1 + Real.sqrt 5)/2)^4 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h : (13/6 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  have heq : ((1+Real.sqrt 5)/2)^4 = (7+3*Real.sqrt 5)/2 := by
    linear_combination ((Real.sqrt 5)^2 + 4*Real.sqrt 5 + 11)/16 * hs
  rw [heq]
  linarith

end DecimalBlocks.GoldenAvoidance
