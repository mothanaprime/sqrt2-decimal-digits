import Mathlib

namespace DecimalBlocks.PellReturnDigits

/-- A list of binary decimal digits, most significant first. -/
def binaryWord : List ℕ → ℕ
  | [] => 0
  | a :: w => a * 10 ^ w.length + binaryWord w

/-- The four decimal digits used in the constructed irrational. -/
def allowed (a : ℕ) : Prop := a = 0 ∨ a = 1 ∨ a = 8 ∨ a = 9

/-- Column subtraction of two bits with an incoming borrow. -/
theorem subtract_column {a b c : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    ∃ v k : ℕ, allowed v ∧ k ≤ 1 ∧ a + 10*k = v + b + c := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first
    | exact ⟨0, 0, Or.inl rfl, by decide, by decide⟩
    | exact ⟨1, 0, Or.inr (Or.inl rfl), by decide, by decide⟩
    | exact ⟨8, 1, Or.inr (Or.inr (Or.inl rfl)), by decide, by decide⟩
    | exact ⟨9, 1, Or.inr (Or.inr (Or.inr rfl)), by decide, by decide⟩

/-- The borrow out of an arbitrary binary block is at most one. The result
has the original width, including possible leading zeroes. -/
theorem subtract_block (a b : List ℕ) (len : a.length = b.length)
    (ha : ∀ v ∈ a, v ≤ 1) (hb : ∀ v ∈ b, v ≤ 1) :
    ∃ (w : List ℕ) (k : ℕ), w.length = a.length ∧ (∀ v ∈ w, allowed v) ∧
      k ≤ 1 ∧ binaryWord a + k*10^a.length = binaryWord w + binaryWord b := by
  induction a generalizing b with
  | nil =>
    have : b = [] := List.length_eq_zero_iff.mp len.symm
    subst b
    exact ⟨[], 0, rfl, by simp, by decide, rfl⟩
  | cons a as ih =>
    cases b with
    | nil => simp at len
    | cons b bs =>
      have eqLen : as.length = bs.length := by simpa using len
      obtain ⟨w,c,hw,hv,hc,he⟩ := ih bs eqLen
        (fun v hm => ha v (by simp [hm])) (fun v hm => hb v (by simp [hm]))
      obtain ⟨v,k,hv',hk,he'⟩ := subtract_column
        (ha a (by simp)) (hb b (by simp)) hc
      refine ⟨v :: w, k, by simp [hw], ?_, hk, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | h
        · exact hv'
        · exact hv i h
      · simp only [binaryWord, List.length_cons, pow_succ, hw, ← eqLen]
        nlinarith [congrArg (fun s : ℕ => s * 10^as.length) he']

/-- A guard column 1-0 stops the borrow, preserving the entire old prefix. -/
theorem protected_prefix (P A B W c L : ℕ) (hc : c ≤ 1)
    (he : A+c*10^L = W+B) :
    (10*P+1)*10^L + A = (10*P+(1-c))*10^L + W + B := by
  interval_cases c <;> simp_all <;> nlinarith

/-- Three ordinary digit truncations certify a true return when their
integer labels cancel. The error lies strictly between -1 and 2 units. -/
theorem truncation_return (a b c : ℝ) :
    |a + b - c - (⌊a⌋ + ⌊b⌋ - ⌊c⌋ : ℤ)| < 2 := by
  push_cast
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le a, Int.floor_le b, Int.floor_le c,
    Int.lt_floor_add_one a, Int.lt_floor_add_one b, Int.lt_floor_add_one c]

end DecimalBlocks.PellReturnDigits
