import Mathlib.Tactic

namespace DecimalBlocks.LowOddCarry

/-- Two successive square carries of 2 fix the intervening coefficient. -/
theorem coefficient_of_two_low_carries {c t u : ℤ}
    (hrec : 10 * t = c + u) (ht : t = 2) (hu : u = 2) : c = 18 := by
  omega

/-- A carry of 4 immediately before a carry of 2 fixes the coefficient at 38. -/
theorem coefficient_of_four_to_two {c t u : ℤ}
    (hrec : 10 * t = c + u) (ht : t = 4) (hu : u = 2) : c = 38 := by
  omega

/-- An odd sum of products below 25 must use an odd product with a
factor equal to 1 or 3. The factors may be arbitrary natural numbers. -/
private theorem low_odd_factor {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (hoddSum : ¬ 2 ∣ ∑ i ∈ s, a i * b i) (hbound : ∑ i ∈ s, a i * b i < 25) :
    ∃ i ∈ s, ¬ 2 ∣ a i * b i ∧ (a i = 1 ∨ a i = 3 ∨ b i = 1 ∨ b i = 3) := by
  classical
  obtain ⟨i, hi, hodd⟩ : ∃ i ∈ s, ¬ 2 ∣ a i * b i := by
    by_contra! h
    have hdiv : 2 ∣ ∑ i ∈ s, a i * b i := Finset.dvd_sum h
    exact hoddSum hdiv
  refine ⟨i, hi, hodd, ?_⟩
  have hsmall := (Finset.single_le_sum (f := fun j => a j * b j)
    (fun j _ => Nat.zero_le _) hi).trans_lt hbound
  have ha : ¬ 2 ∣ a i := fun h => hodd (dvd_mul_of_dvd_left h _)
  have hb : ¬ 2 ∣ b i := fun h => hodd (dvd_mul_of_dvd_right h _)
  by_contra! h
  have ha₅ : 5 ≤ a i := by omega
  have hb₅ : 5 ≤ b i := by omega
  have hlarge := Nat.mul_le_mul ha₅ hb₅
  omega

/-- A sum of unordered nonnegative products equal to 9 uses a low odd factor. -/
theorem low_odd_factor_of_sum_nine {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (hs : ∑ i ∈ s, a i * b i = 9) :
    ∃ i ∈ s, ¬ 2 ∣ a i * b i ∧ (a i = 1 ∨ a i = 3 ∨ b i = 1 ∨ b i = 3) := by
  apply low_odd_factor <;> rw [hs] <;> decide

/-- The same conclusion holds for the unordered coefficient 19. -/
theorem low_odd_factor_of_sum_nineteen {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (hs : ∑ i ∈ s, a i * b i = 19) :
    ∃ i ∈ s, ¬ 2 ∣ a i * b i ∧ (a i = 1 ∨ a i = 3 ∨ b i = 1 ∨ b i = 3) := by
  apply low_odd_factor <;> rw [hs] <;> decide

/-- Sorting the two factors leaves six possible digit pairs. -/
theorem ordered_odd_pairs {a b : ℕ} (hab : a ≤ b) (hodd : ¬ 2 ∣ a * b)
    (hsmall : a * b ≤ 9) :
    (a = 1 ∧ b ∈ ({1, 3, 5, 7, 9} : Finset ℕ)) ∨ (a = 3 ∧ b = 3) := by
  have ha : ¬ 2 ∣ a := fun h => hodd (dvd_mul_of_dvd_left h _)
  have hb : ¬ 2 ∣ b := fun h => hodd (dvd_mul_of_dvd_right h _)
  have h₁ : 1 ≤ a := by omega
  have h₉ : b ≤ 9 := calc
    b = 1 * b := (one_mul b).symm
    _ ≤ a * b := Nat.mul_le_mul_right b h₁
    _ ≤ 9 := hsmall
  simp only [Finset.mem_insert, Finset.mem_singleton]
  interval_cases b <;> omega

/-- Increasing the product ceiling to 19 adds exactly the sorted decimal
pair (3,5) to the six possibilities for ceiling 9. -/
theorem ordered_odd_digit_pairs_nineteen {a b : ℕ} (hab : a ≤ b) (hb₉ : b ≤ 9)
    (hodd : ¬ 2 ∣ a * b) (hsmall : a * b ≤ 19) :
    (a = 1 ∧ b ∈ ({1, 3, 5, 7, 9} : Finset ℕ)) ∨
      (a = 3 ∧ b ∈ ({3, 5} : Finset ℕ)) := by
  have ha : ¬ 2 ∣ a := fun h => hodd (dvd_mul_of_dvd_left h _)
  have hb : ¬ 2 ∣ b := fun h => hodd (dvd_mul_of_dvd_right h _)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  interval_cases b <;> omega

/-- For an arbitrary product ceiling, its smaller factor has square at most
the ceiling. An odd product in particular supplies a small odd factor. -/
theorem odd_factor_square_le {u v bound : ℕ} (hodd : ¬ 2 ∣ u * v)
    (hbound : u * v ≤ bound) :
    (¬ 2 ∣ u ∧ u ^ 2 ≤ bound) ∨ (¬ 2 ∣ v ∧ v ^ 2 ≤ bound) := by
  rcases le_total u v with huv | hvu
  · exact Or.inl ⟨fun h => hodd (dvd_mul_of_dvd_left h _),
      (by simpa only [pow_two] using (Nat.mul_le_mul_left u huv).trans hbound)⟩
  · exact Or.inr ⟨fun h => hodd (dvd_mul_of_dvd_right h _),
      (by simpa only [pow_two] using (Nat.mul_le_mul_right v hvu).trans hbound)⟩

/-- A low-low edge contributes two units to the doubled budget.
Each incidence with an odd carry contributes at most three units. -/
def edgeAllowance (a b : ℤ) : ℤ :=
  2 * (if a = 2 ∧ b = 2 then 1 else 0) +
    3 * ((if a % 2 = 1 then 1 else 0) + (if b % 2 = 1 then 1 else 0))

/-- An edge whose endpoints are even and are not both 2 has at least
six units of capped carry between its endpoints. -/
theorem edge_cover {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    6 ≤ min a 4 + min b 4 + edgeAllowance a b := by
  unfold edgeAllowance
  split_ifs <;> omega

/-- Summed edge coverage counts each interior vertex twice. Capping the
endpoint carries at 4 makes the right boundary cost at most three units. -/
theorem window_cover (T : ℕ → ℤ) (hpos : ∀ j, 1 ≤ T j) (n : ℕ) :
    6 * (n : ℤ) ≤ 2 * (∑ j ∈ Finset.range n, T j) + 3 +
      ∑ j ∈ Finset.range n, edgeAllowance (T j) (T (j+1)) := by
  have hcap (k : ℕ) :
      6 * (k : ℤ) ≤ 2 * (∑ j ∈ Finset.range k, min (T j) 4) +
        min (T k) 4 - min (T 0) 4 +
          ∑ j ∈ Finset.range k, edgeAllowance (T j) (T (j+1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ, Nat.cast_succ]
      linarith [edge_cover (hpos k) (hpos (k+1))]
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun j _ => min_le_left (T j) 4)
  have hlast : min (T n) 4 ≤ 4 := min_le_right _ _
  have hfirst : 1 ≤ min (T 0) 4 := le_min (hpos 0) (by norm_num)
  linarith [hcap n]

/-- Transfer the two-unit deficiency of a carry of 2 to the preceding edge. -/
def lowCarryCredit (a : ℤ) : ℤ := if a = 2 then 2 else 0

/-- Only odd source carries and transitions 2→2 or 4→2 need a correction. -/
def predecessorAllowance (a b : ℤ) : ℤ :=
  (if b = 2 ∧ (a = 2 ∨ a = 4) then 2 else 0) + (if a % 2 = 1 then 5 else 0)

theorem predecessor_cover {a b : ℤ} (ha : 1 ≤ a) :
    4 ≤ a + lowCarryCredit a - lowCarryCredit b + predecessorAllowance a b := by
  unfold lowCarryCredit predecessorAllowance
  split_ifs <;> omega

/-- The credits cancel at every internal vertex; the two endpoint credits
in total can cost at most two. Translate T to start at any desired index. -/
theorem predecessor_window_cover (T : ℕ → ℤ) (hpos : ∀ j, 1 ≤ T j) (n : ℕ) :
    4 * (n : ℤ) ≤ (∑ j ∈ Finset.range n, T j) +
      lowCarryCredit (T 0) - lowCarryCredit (T n) +
      ∑ j ∈ Finset.range n, predecessorAllowance (T j) (T (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ]
    linarith [predecessor_cover (b := T (n+1)) (hpos n)]

/-- When all positive factors are at least 4, the only product below 20
is 16. With zero, one, or several positive products, these are the three
relevant ranges for the unordered sum. -/
theorem large_factor_product {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) :
    a * b = 16 ∨ 20 ≤ a * b := by
  by_cases h₁ : a = 4
  · by_cases h₂ : b = 4
    · simp [h₁, h₂]
    · rw [h₁]
      omega
  · right
    exact (by decide : 20 ≤ 5 * 4).trans (Nat.mul_le_mul (by omega : 5 ≤ a) hb)

/-- A low predecessor with a positive successor must form a pair
of total carry at least 12 if the unordered sum has these ranges. -/
theorem successor_after_large_factors {T U q : ℤ} (hT : T = 2 ∨ T = 4)
    (hU : 0 < U) (hrec : 10 * T = 2 * q + U) (hq : q = 0 ∨ q = 16 ∨ 20 ≤ q) :
    12 ≤ T + U := by omega

/-- Twice the digit weight after adding 9/2 to each of the digits 1,2,3. -/
def twiceSmallDigitWeight (a : ℕ) : ℕ :=
  2 * a + if 1 ≤ a ∧ a ≤ 3 then 9 else 0

/-- The gain for both orderings is at least 36 in the original weights.
The product of the doubled weights is four times the one-ordering product. -/
theorem small_factor_weight_gain {a b : ℕ} (ha : 1 ≤ a ∧ a ≤ 3) (hb : 1 ≤ b) :
    4 * a * b + 72 ≤ twiceSmallDigitWeight a * twiceSmallDigitWeight b := by
  simp only [twiceSmallDigitWeight, if_pos ha]
  split_ifs with h
  · nlinarith [ha.1]
  · have : 4 ≤ b := by omega
    nlinarith

/-- The potential for the one-step inequality on positive half-carries. -/
def halfCarryPotential (s : ℕ) : ℤ :=
  if s = 3 then -2 else if s = 4 then 5 else if s = 5 then 4
  else if 1 ≤ s ∧ s ≤ 6 then 0 else 8

/-- The three edges of the cycle 2→4→5→2 and the six transient equality edges. -/
def equalityEdges : List (ℕ × ℕ) :=
  [(2,4), (4,5), (5,2), (1,10), (3,2), (3,6), (5,1), (5,6), (7,3)]

/-- A finite table closed under adding an allowed product whenever the result
is below 60. This cutoff suffices at source half-carries 1 through 6. -/
private def smallProductSums : List ℕ :=
  [0,16,20,24,25,28,30,32,35,36,40,41,42,44,45,46,48,49,50,51,52,53,54,55,56,57,58,59]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem productSumTableClosed :
    ∀ q : Fin 60, ∀ a b : Fin 6, q.val ∈ smallProductSums →
      q.val + (a.val+4)*(b.val+4) < 60 →
      q.val + (a.val+4)*(b.val+4) ∈ smallProductSums := by decide

private theorem smallProductSum_mem (ps : List (ℕ × ℕ))
    (hp : ∀ p ∈ ps, 4 ≤ p.1 ∧ p.1 ≤ 9 ∧ 4 ≤ p.2 ∧ p.2 ≤ 9)
    (hs : (ps.map (fun p => p.1 * p.2)).sum < 60) :
    (ps.map (fun p => p.1 * p.2)).sum ∈ smallProductSums := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    obtain ⟨ha, ha', hb, hb'⟩ := hp p (by simp)
    let q := (ps.map (fun v => v.1 * v.2)).sum
    change p.1 * p.2 + q < 60 at hs
    have hq : q < 60 := by omega
    have hold : q ∈ smallProductSums := ih (fun v hv => hp v (by simp [hv])) hq
    have hnext := productSumTableClosed ⟨q,hq⟩
      ⟨p.1 - 4, by omega⟩ ⟨p.2 - 4, by omega⟩ hold
    simp only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at hnext
    change p.1 * p.2 + q ∈ smallProductSums
    rw [Nat.add_comm]
    exact hnext (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem smallHalfCarryTable :
    ∀ s : Fin 7, ∀ t : Fin 61, 0 < s.val → 0 < t.val → t.val ≤ 10*s.val →
      10*s.val - t.val ∈ smallProductSums →
      (0 ≤ 3*(s.val : ℤ)-11 + halfCarryPotential t.val-halfCarryPotential s.val ∧
       (3*(s.val : ℤ)-11 + halfCarryPotential t.val-halfCarryPotential s.val = 0 ↔
        (s.val,t.val) ∈ equalityEdges)) := by decide

/-- For any number of allowed products, the scaled carry has nonnegative
one-step excess. Equality is classified, including the large-source edge 7→3. -/
theorem large_digit_half_carry_step {s t : ℕ} (ps : List (ℕ × ℕ))
    (hs : 0 < s) (ht : 0 < t) (hrec : (ps.map (fun p => p.1 * p.2)).sum + t = 10*s)
    (hp : ∀ p ∈ ps, 4 ≤ p.1 ∧ p.1 ≤ 9 ∧ 4 ≤ p.2 ∧ p.2 ≤ 9) :
    0 ≤ 3*(s : ℤ)-11 + halfCarryPotential t-halfCarryPotential s ∧
    (3*(s : ℤ)-11 + halfCarryPotential t-halfCarryPotential s = 0 ↔
      (s,t) ∈ equalityEdges) := by
  by_cases hsmall : s ≤ 6
  · have hq := smallProductSum_mem ps hp (by omega)
    have heq : 10*s - t = (ps.map (fun p => p.1 * p.2)).sum := by omega
    have hle : t ≤ 10*s := by omega
    exact smallHalfCarryTable ⟨s,by omega⟩ ⟨t,by omega⟩ hs ht hle (heq ▸ hq)
  · have hs₈ : halfCarryPotential s = 8 := by
      unfold halfCarryPotential
      split_ifs <;> omega
    have hmin : -2 ≤ halfCarryPotential t ∧ (halfCarryPotential t = -2 ↔ t = 3) := by
      by_cases ht₃ : t = 3
      · simp [halfCarryPotential, ht₃]
      · simp only [halfCarryPotential, if_neg ht₃, ht₃, iff_false]
        split_ifs <;> first | contradiction | decide
    have hedge : (s,t) ∈ equalityEdges ↔ s = 7 ∧ t = 3 := by
      simp [equalityEdges]
      omega
    rw [hs₈, hedge]
    omega

end DecimalBlocks.LowOddCarry
