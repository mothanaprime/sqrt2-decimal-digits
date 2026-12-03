import DecimalBlocks.PellRadixDigits

namespace DecimalBlocks.BinaryPrefixBridge

open scoped BigOperators

/-- One lower-endpoint count suffices on an entire closed length interval. -/
theorem from_anchor (count : ℕ → ℕ) (hmono : Monotone count)
    {p q left right n : ℕ} (hl : left ≤ n) (hr : n ≤ right)
    (hanchor : p * right ≤ q * count left ^ 2) :
    p * n ≤ q * count n ^ 2 := by
  calc
    p * n ≤ p * right := Nat.mul_le_mul_left p hr
    _ ≤ q * count left ^ 2 := hanchor
    _ ≤ q * count n ^ 2 := Nat.mul_le_mul_left q (Nat.pow_le_pow_left (hmono hl) 2)

/-- An exact rational certificate absorbs a subtraction of ten beyond 2^38. -/
theorem binary_absorb (n : ℝ) (hn : (2 : ℝ)^38 ≤ n) :
    Real.sqrt (21821 / 10000 * n) ≤
      Real.sqrt (43966056087446806 / 20147838920734525 * n) - 10 := by
  have lo : (1477215 / 1000000 : ℝ) ≤
      Real.sqrt (43966056087446806 / 20147838920734525) := by
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hi : Real.sqrt (21821 / 10000 : ℝ) ≤ 1477195 / 1000000 :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have scale : (524288 : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    norm_num at hn ⊢
    exact hn
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 21821 / 10000),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 43966056087446806 / 20147838920734525)]
  have upper := mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg n)
  have lower := mul_le_mul_of_nonneg_right lo (Real.sqrt_nonneg n)
  linarith

/-- Multiplying both radical arguments by nine scales the subtraction to thirty. -/
theorem decimal_absorb (n : ℝ) (hn : (2 : ℝ)^38 ≤ n) :
    Real.sqrt (196389 / 10000 * n) ≤
      Real.sqrt (9 * (43966056087446806 / 20147838920734525) * n) - 30 := by
  have h := binary_absorb n hn
  rw [show (196389 / 10000 : ℝ) * n = 9 * (21821 / 10000 * n) by ring,
      mul_assoc (9 : ℝ),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
  rw [show Real.sqrt (9 : ℝ) = 3 by norm_num]
  linarith

/-- The integer calculation of the radix digit at zero-based position i. -/
def prefixSum (b n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, Nat.sqrt (2 * (b ^ (i+1))^2) % b

theorem prefixSum_eq_actual (b n : ℕ) (hb : 2 ≤ b) :
    (prefixSum b n : ℤ) = ∑ i ∈ Finset.range n, radixBlock b i 1 (Real.sqrt 2) := by
  simp [prefixSum, PellRadix.actual_digit b _ hb]

theorem prefixSum_monotone (b : ℕ) : Monotone (prefixSum b) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [prefixSum, Finset.sum_range_succ]

private def shortRoot (b z i : ℕ) : ℕ := z / b ^ (31-i)

private def shortSum (b z n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, shortRoot b z i % b

private def rootBounds (b z : ℕ) : Prop := ∀ i : Fin 32,
  shortRoot b z i ^ 2 ≤ 2 * (b ^ (i.val+1))^2 ∧
    2 * (b ^ (i.val+1))^2 < (shortRoot b z i + 1)^2

private theorem shortFilter (b z c : ℕ) (h : rootBounds b z) :
    (List.range 33).filter (fun n => 10000 * prefixSum b n ^ 2 < c * n) =
    (List.range 33).filter (fun n => 10000 * shortSum b z n ^ 2 < c * n) := by
  apply List.filter_congr
  intro n hn
  have hn' := List.mem_range.mp hn
  have he : prefixSum b n = shortSum b z n := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← Nat.eq_sqrt'.mpr (h ⟨i, by omega⟩)]
  rw [he]

/-- Exhaustive exceptions through the first anchor, for both actual expansions. -/
theorem early_exceptions :
    (List.range 33).filter (fun n => 10000 * prefixSum 2 n ^ 2 < 21821 * n) =
      [1,2,3,4,5,6,8,9,10,11,12,13,14,15] ∧
    (List.range 33).filter (fun n => 10000 * prefixSum 10 n ^ 2 < 196389 * n) =
      [1,2] := by
  rw [shortFilter 2 6074000999 21821 (by unfold rootBounds; decide +kernel),
      shortFilter 10 141421356237309504880168872420969 196389
        (by unfold rootBounds; decide +kernel)]
  decide +kernel

/-- The five measured binary counts suffice between 32 and the analytic threshold. -/
theorem binary_chain (f : ℕ → ℕ) (hf : Monotone f)
    (h32 : f 32 = 16) (h118 : f 118 = 64) (h1878 : f 1878 = 950)
    (h413593 : f 413593 = 206818) (hlast : f 1650000 = 824652)
    {n : ℕ} (hlo : 32 ≤ n) (hhi : n ≤ 2^38) : 21821*n ≤ 10000*f n^2 := by
  by_cases h₁ : n ≤ 117
  · exact from_anchor f hf hlo h₁ (by rw [h32]; decide)
  by_cases h₂ : n ≤ 1877
  · exact from_anchor f hf (show 118 ≤ n by omega) h₂ (by rw [h118]; decide)
  by_cases h₃ : n ≤ 413592
  · exact from_anchor f hf (show 1878 ≤ n by omega) h₃ (by rw [h1878]; decide)
  by_cases h₄ : n ≤ 1649999
  · exact from_anchor f hf (show 413593 ≤ n by omega) h₄ (by rw [h413593]; decide)
  exact from_anchor f hf (show 1650000 ≤ n by omega) hhi (by rw [hlast]; decide)

/-- The three measured decimal counts cover the same interval. -/
theorem decimal_chain (f : ℕ → ℕ) (hf : Monotone f)
    (h32 : f 32 = 137) (h956 : f 956 = 4259) (hlast : f 550000 = 2477791)
    {n : ℕ} (hlo : 32 ≤ n) (hhi : n ≤ 2^38) : 196389*n ≤ 10000*f n^2 := by
  by_cases h₁ : n ≤ 955
  · exact from_anchor f hf hlo h₁ (by rw [h32]; decide)
  by_cases h₂ : n ≤ 549999
  · exact from_anchor f hf (show 956 ≤ n by omega) h₂ (by rw [h956]; decide)
  exact from_anchor f hf (show 550000 ≤ n by omega) hhi (by rw [hlast]; decide)

end DecimalBlocks.BinaryPrefixBridge
