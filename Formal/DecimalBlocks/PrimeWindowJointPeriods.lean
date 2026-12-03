import DecimalBlocks.PrimeWindowShortLabels

namespace DecimalBlocks.PrimeWindowJointPeriods

open Finset

/-- A new modulus producing a short lcm occurs in the list of periods
dividing some positive multiple of the previously attained period. -/
theorem bad_periods_subset {ι : Type*} [DecidableEq ι]
    (pool : Finset ι) (R : ι → ℕ) {L U : ℕ} (hL : 0 < L) (hpos : ∀ q ∈ pool, 0 < R q) :
    pool.filter (fun q => Nat.lcm L (R q) ≤ U) ⊆
      (range (U / L + 1)).biUnion (fun j =>
        pool.filter (fun q => 0 < j ∧ R q ∣ j * L)) := by
  intro q hq
  obtain ⟨hp, hcap⟩ := mem_filter.mp hq
  obtain ⟨j, hj⟩ := Nat.dvd_lcm_left L (R q)
  have ht : 0 < Nat.lcm L (R q) := Nat.lcm_pos hL (hpos q hp)
  have jpos : 0 < j := by
    by_contra! h
    have : j = 0 := by omega
    simp [this] at hj
    omega
  have bound : j ≤ U / L := (Nat.le_div_iff_mul_le hL).2 (by simpa [Nat.mul_comm, hj] using hcap)
  apply mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), ?_⟩
  exact mem_filter.mpr ⟨hp, jpos, by simpa [Nat.mul_comm, ← hj] using Nat.dvd_lcm_right L (R q)⟩

/-- Counting possible orders along the multiples of L costs only U/L
terms. The j=0 fiber is explicitly empty. -/
theorem bad_period_budget {ι : Type*} [DecidableEq ι]
    (pool : Finset ι) (R : ι → ℕ) {L U Y Bmax : ℕ} (hL : 0 < L)
    (hpos : ∀ q ∈ pool, 0 < R q)
    (per : ∀ m, 0 < m → m ≤ U →
      Y * (pool.filter (fun q => R q ∣ m)).card ≤ Bmax) :
    Y * (pool.filter (fun q => Nat.lcm L (R q) ≤ U)).card ≤
      (U / L) * Bmax := by
  classical
  let B (j : ℕ) := pool.filter (fun q => 0 < j ∧ R q ∣ j * L)
  have cover := card_le_card (bad_periods_subset pool R hL hpos (U := U))
  have total := cover.trans (card_biUnion_le : ((range (U / L + 1)).biUnion B).card ≤ _)
  calc
    _ ≤ Y * ∑ j ∈ range (U / L + 1), (B j).card := Nat.mul_le_mul_left _ total
    _ = ∑ j ∈ range (U / L + 1), Y * (B j).card := mul_sum ..
    _ = ∑ j ∈ range (U / L), Y * (B (j + 1)).card := by
      rw [sum_range_succ', show B 0 = ∅ by simp [B], card_empty, Nat.mul_zero, add_zero]
    _ ≤ (range (U / L)).card * Bmax := by
      apply sum_le_card_nsmul
      intro j hj
      have lim : j + 1 ≤ U / L := mem_range.mp hj
      have cap := (Nat.le_div_iff_mul_le hL).1 lim
      simpa [B] using per ((j+1)*L) (Nat.mul_pos (by omega) hL) cap
    _ = _ := by rw [card_range]

/-- For orders no larger than L, summing over the divisors of one
multiple costs at most a divisor count times the cost of an order L. -/
theorem one_multiple {ι : Type*} [DecidableEq ι] (pool : Finset ι)
    (R : ι → ℕ) {L m Y C : ℕ} (hm : m ≠ 0)
    (small : ∀ q ∈ pool, R q ≤ L)
    (fiber : ∀ a, a ≤ L → Y * (pool.filter (fun q => R q = a)).card ≤ C * L) :
    Y * (pool.filter (fun q => R q ∣ m)).card ≤ m.divisors.card * (C * L) := by
  classical
  let parts (a : ℕ) := pool.filter (fun q => R q = a)
  have cover : pool.filter (fun q => R q ∣ m) ⊆ m.divisors.biUnion parts := by
    intro q hq
    obtain ⟨hp, hd⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨R q, Nat.mem_divisors.mpr ⟨hd, hm⟩, mem_filter.mpr ⟨hp, rfl⟩⟩
  calc
    _ ≤ Y * ∑ a ∈ m.divisors, (parts a).card :=
      Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ a ∈ m.divisors, Y * (parts a).card := mul_sum ..
    _ ≤ _ := by
      apply sum_le_card_nsmul
      intro a ha
      by_cases h : a ≤ L
      · exact fiber a h
      · have em : parts a = ∅ := by
          apply Finset.eq_empty_of_forall_not_mem
          intro q hq
          obtain ⟨hp, eq⟩ := mem_filter.mp hq
          exact h (eq ▸ small q hp)
        simp [em]

/-- Orient a pair by its larger order L. If divisors up to U are bounded
by V and an order up to L has at most C*L/Y conductors, the factor L
cancels from the total budget. -/
theorem oriented_lcm_budget {ι : Type*} [DecidableEq ι] (pool : Finset ι)
    (R : ι → ℕ) {L U Y C V : ℕ} (hp : 0 < L)
    (positive : ∀ q ∈ pool, 0 < R q) (small : ∀ q ∈ pool, R q ≤ L)
    (divisors : ∀ m, 0 < m → m ≤ U → m.divisors.card ≤ V)
    (fiber : ∀ a, a ≤ L → Y * (pool.filter (fun q => R q = a)).card ≤ C * L) :
    Y * (pool.filter (fun q => Nat.lcm L (R q) ≤ U)).card ≤ U * (V * C) := by
  have per (m : ℕ) (h : 0 < m) (hu : m ≤ U) :
      Y * (pool.filter (fun q => R q ∣ m)).card ≤ V * (C * L) :=
    (one_multiple pool R h.ne' small fiber).trans
      (Nat.mul_le_mul_right _ (divisors m h hu))
  calc
    _ ≤ U / L * (V * (C * L)) := bad_period_budget pool R hp positive per
    _ = (U / L * L) * (V * C) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self U L)

/-- Selecting both endpoints within one of at most B buckets and then
fixing their physical lag. S counts all edges; A bounds lifts per lag. -/
theorem fixed_gap_budget {ι : Type*} (bins : Finset ι) (w : ι → ℕ)
    {N H D A : ℕ} (dense : 2 * bins.card ≤ ∑ c ∈ bins, w c)
    (blocks : bins.card * D ≤ 6 * N * H)
    (fixedGap : ∑ c ∈ bins, (w c).choose 2 ≤ D * A) :
    (∑ c ∈ bins, w c)^2 ≤ 24 * N * H * A := by
  calc
    _ ≤ 4 * bins.card * ∑ c ∈ bins, (w c).choose 2 :=
      PrimeWindowShortLabels.bucket_pairs _ _ dense
    _ ≤ 4 * bins.card * (D * A) := Nat.mul_le_mul_left _ fixedGap
    _ = (4 * A) * (bins.card * D) := by ring
    _ ≤ (4 * A) * (6 * N * H) := Nat.mul_le_mul_left _ blocks
    _ = _ := by ring

/-- Distinct common exponents in a range shorter than the joint period
cannot give the same residues in both projections. -/
theorem short_diagonal_injective {a b n m : ℕ}
    (small : n - m < Nat.lcm a b) (ordered : m ≤ n)
    (ha : a ∣ n - m) (hb : b ∣ n - m) : n = m := by
  have dv := Nat.lcm_dvd ha hb
  by_contra h
  have pos : 0 < n - m := by omega
  have := Nat.le_of_dvd pos dv
  omega

/-- Only the rare shapes and the weakly supported edges can account for
the rectangles left after the short-period exclusions. The sum of the
fiber sizes supplies the two independent error allowances. -/
theorem rare_and_weak_budget {α β τ : Type*}
    (rare : Finset α) (weak : Finset β) (bad all : Finset τ)
    (byShape : α → Finset τ) (byEdge : β → Finset τ) {K W : ℕ}
    (lowShape : ∀ a ∈ rare, (byShape a).card ≤ K)
    (lowEdge : ∀ b ∈ weak, (byEdge b).card ≤ W)
    (cover : ∀ z ∈ all, z ∈ bad ∨ (∃ a ∈ rare, z ∈ byShape a) ∨
      (∃ b ∈ weak, z ∈ byEdge b)) :
    all.card ≤ bad.card + rare.card * K + weak.card * W := by
  classical
  have sub : all ⊆ (bad ∪ rare.biUnion byShape) ∪ weak.biUnion byEdge := by
    intro z hz
    rcases cover z hz with h | h | h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr h))
    · exact mem_union_right _ (mem_biUnion.mpr h)
  have hs : (rare.biUnion byShape).card ≤ rare.card * K :=
    card_biUnion_le.trans (sum_le_card_nsmul _ _ _ lowShape)
  have he : (weak.biUnion byEdge).card ≤ weak.card * W :=
    card_biUnion_le.trans (sum_le_card_nsmul _ _ _ lowEdge)
  calc
    all.card ≤ _ := card_le_card sub
    _ ≤ (bad ∪ rare.biUnion byShape).card + (weak.biUnion byEdge).card :=
      card_union_le _ _
    _ ≤ _ := Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hs _)) he

/-- The two terms after normalizing the rectangle count yield the same
one-eighth saving when the support and recurrence cutoffs are balanced. -/
theorem quartic_cutoff {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (budget : x^4 ≤ a^4 + x*a^3) : x ≤ 2*a := by
  by_contra! large
  have pos : 0 < x := lt_of_le_of_lt (by positivity) large
  have h₁ : a^4 ≤ (x/2)^4 := by gcongr; linarith
  have h₂ : a^3 ≤ (x/2)^3 := by gcongr; linarith
  have product := mul_le_mul_of_nonneg_left h₂ hx
  nlinarith [pow_pos pos 4]

/-- Large common decimal divisibility at both short sides forces equal
rational slopes. A and B are the two short denominators after removing
the same power of ten; x already includes that power. -/
theorem common_divisor_parallel {p q A B K : ℤ} {x ε : ℝ}
    (hp : K ∣ p) (hq : K ∣ q)
    (ep : |(p : ℝ) - x*A| ≤ ε) (eq : |(q : ℝ) - x*B| ≤ ε)
    (budget : (|(B : ℝ)| + |(A : ℝ)|)*ε < (K : ℝ)) : p*B = q*A := by
  have dv : K ∣ p*B-q*A := dvd_sub (dvd_mul_of_dvd_left hp B) (dvd_mul_of_dvd_left hq A)
  by_contra h
  have pos : 0 < |p*B-q*A| := abs_pos.mpr (sub_ne_zero.mpr h)
  have low : K ≤ |p*B-q*A| := Int.le_of_dvd pos ((dvd_abs _ _).mpr dv)
  have lowR : (K : ℝ) ≤ |(p : ℝ)*B-q*A| := by exact_mod_cast low
  have upper : |(p : ℝ)*B-q*A| ≤ (|(B : ℝ)|+|(A : ℝ)|)*ε := by
    calc
      _ = |(B : ℝ)*(p-x*A)-A*(q-x*B)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ep (abs_nonneg _))
          (mul_le_mul_of_nonneg_left eq (abs_nonneg _))
  linarith

end DecimalBlocks.PrimeWindowJointPeriods
