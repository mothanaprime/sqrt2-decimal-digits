import Std.Tactic

namespace DecimalBlocks.LowerWitness

/-- Read a little-endian list of binary choices as digits in base 100000. -/
def chunkChoices : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 100000 * chunkChoices bs

/-- No pair of adjacent decimal digits of n reads 99, including beyond its top digit. -/
def Avoids99 (n : Nat) : Prop := ∀ j : Nat, (n / 10^j) % 100 ≠ 99

private theorem low_windows (m q j : Nat) (hm : m ≤ 791)
    (hq : q % 10 = 0 ∨ q % 10 = 5) (hj : j < 5) :
    ((100000*q + 125*m) / 10^j) % 100 ≠ 99 := by
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hj' with h | h | h | h | h <;> subst j <;>
    simp only [Nat.reducePow, Nat.div_one] <;> omega

private theorem join_chunks (m q : Nat) (hm : m ≤ 791)
    (hq : q % 10 = 0 ∨ q % 10 = 5) (prev : Avoids99 q) :
    Avoids99 (100000 * q + 125 * m) := by
  intro j
  by_cases hj : j < 5
  · exact low_windows m q j hm hq hj
  · obtain ⟨k, hk⟩ : ∃ k, j = 5 + k := ⟨j-5, by omega⟩
    subst j
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have hq' : (100000*q + 125*m)/10^5 = q := by
      simp only [Nat.reducePow]
      omega
    rw [hq']
    exact prev k

/-- For every m ≤ 791, multiplying any finite concatenation of 00000/00125
blocks by m avoids 99, both inside the blocks and across all boundaries. -/
theorem multiples_below_792_avoid99 (m : Nat) (hm : m ≤ 791)
    (bits : List Bool) : Avoids99 ((125*m) * chunkChoices bits) := by
  induction bits with
  | nil => simp [chunkChoices, Avoids99]
  | cons bit bits ih =>
    let q := (125*m) * chunkChoices bits
    have hq : q % 10 = 0 ∨ q % 10 = 5 := by
      dsimp [q]
      rw [Nat.mul_assoc]
      omega
    cases bit with
    | false =>
      simpa [chunkChoices, q, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
        using join_chunks 0 q (by decide) hq ih
    | true =>
      simpa [chunkChoices, q, Nat.mul_add, Nat.add_comm, Nat.mul_left_comm, Nat.mul_comm,
        Nat.mul_assoc] using join_chunks m q hm hq ih

/-- The next multiplier has the target as its two highest decimal digits. -/
theorem multiplier_792_hits : (125 * 792 / 10^3) % 100 = 99 := by decide

/-- Decimal digit at zero-based position n of the infinite concatenation,
after substituting the five-place block 125*m for each selected block. -/
def chunkDigit (m : Nat) (selected : Nat → Bool) (n : Nat) : Nat :=
  if selected (n/5) then (125*m / 10^(4-n%5)) % 10 else 0

theorem infinite_multiple_blocks_avoid99 (m : Nat) (hm : m ≤ 791)
    (selected : Nat → Bool) (n : Nat) :
    ¬ (chunkDigit m selected n = 9 ∧ chunkDigit m selected (n+1) = 9) := by
  rintro ⟨h₁,h₂⟩
  simp only [chunkDigit] at h₁ h₂
  split at h₁ <;> try contradiction
  split at h₂ <;> try contradiction
  have hn : n%5=0 ∨ n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
  rcases hn with h | h | h | h | h
  all_goals have h' : (n+1)%5=(n%5+1)%5 := by omega
  all_goals simp only [h', h, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub,
    Nat.reducePow, Nat.div_one] at h₁ h₂
  all_goals omega

def squareMarker (k : Nat) : Bool :=
  (List.range (k+1)).any (fun a => a*a == k)

private theorem squareMarker_iff (k : Nat) :
    squareMarker k = true ↔ ∃ a : Nat, a*a=k := by
  simp only [squareMarker, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨a,_,ha⟩
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    have hbound : a ≤ a*a := by
      cases a with
      | zero => decide
      | succ a =>
        have le := Nat.mul_le_mul_left (a+1) (Nat.succ_le_succ (Nat.zero_le a))
        simpa using le
    exact ⟨a,by omega,ha⟩

/-- In the infinite concatenation, place 00125 at square-numbered block
indices and 00000 at all other indices. This is the set of positions of digit 1,
starting at position zero after the decimal point. -/
def witnessOne (j : Nat) : Prop :=
  j % 5 = 2 ∧ ∃ a : Nat, a*a = j/5

theorem witnessOne_iff_digit (n : Nat) :
    witnessOne n ↔ chunkDigit 1 squareMarker n = 1 := by
  have hn : n%5=0 ∨ n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
  by_cases hs : squareMarker (n/5) = true
  · have hs' := (squareMarker_iff (n/5)).mp hs
    rcases hn with h | h | h | h | h <;>
      simp [chunkDigit, witnessOne, hs, hs', h]
  · have hs' : ¬ ∃ a : Nat, a*a=n/5 := by
      intro ha
      exact hs ((squareMarker_iff (n/5)).mpr ha)
    simp [chunkDigit, witnessOne, hs, hs']

/-- The digit-1 indicator of this explicit decimal is not eventually periodic. -/
theorem witnessOne_aperiodic :
    ¬ ∃ N p : Nat, 0 < p ∧ ∀ j ≥ N, witnessOne j ↔ witnessOne (j+p) := by
  rintro ⟨N,p,hp,h⟩
  have iter (n : Nat) (hn : N ≤ n) (k : Nat) :
      witnessOne n ↔ witnessOne (n + k*p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simpa [Nat.succ_mul, Nat.add_assoc] using
        ih.trans (h (n+k*p) (by omega))
  let a := N+p+1
  have ha : 1 ≤ a := by dsimp [a]; omega
  have haN : N ≤ a := by dsimp [a]; omega
  have hap : p ≤ a := by dsimp [a]; omega
  have hasq : a ≤ a*a := by
    have z := Nat.mul_le_mul_left a ha
    simpa using z
  let n := 5*(a*a)+2
  have hn : N ≤ n := by dsimp [n]; omega
  have first : witnessOne n := by
    constructor
    · dsimp [n]; omega
    · exact ⟨a, by dsimp [n]; omega⟩
  obtain ⟨b, hb⟩ := ((iter n hn 5).mp first).2
  have heq : b*b = a*a+p := by dsimp [n] at hb; omega
  by_cases hba : b ≤ a
  · have le := Nat.mul_le_mul hba hba
    omega
  · have hab : a+1 ≤ b := by omega
    have le := Nat.mul_le_mul hab hab
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at le
    omega

/-- The explicit digit stream representing the witness has no eventual period. -/
theorem witness_digits_aperiodic :
    ¬ ∃ N p : Nat, 0 < p ∧
      ∀ j ≥ N, chunkDigit 1 squareMarker j = chunkDigit 1 squareMarker (j+p) := by
  rintro ⟨N,p,hp,h⟩
  apply witnessOne_aperiodic
  refine ⟨N,p,hp,?_⟩
  intro j hj
  rw [witnessOne_iff_digit, witnessOne_iff_digit, h j hj]

end DecimalBlocks.LowerWitness
