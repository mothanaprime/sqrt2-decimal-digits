import DecimalBlocks.PrimeWindowShortLabels

namespace DecimalBlocks.PrimeWindowCrossStride

open Finset

/-- Distinct strides at a common start are counted by ordered pairs. The
largest intersection is thus witnessed by two fixed, distinct strides. -/
theorem fixed_pair {ι κ : Type*} [DecidableEq ι] (Q : Finset ι)
    (starts : Finset κ) (rows : κ → Finset ι)
    (subset : ∀ i ∈ starts, rows i ⊆ Q) (many : 1 < Q.card)
    (dense : 2 * starts.card ≤ ∑ i ∈ starts, (rows i).card) :
    ∃ q ∈ Q, ∃ q' ∈ Q, q ≠ q' ∧
      (∑ i ∈ starts, (rows i).card) ^ 2 ≤
        2 * starts.card * Q.card ^ 2 *
          (starts.filter (fun i => q ∈ rows i ∧ q' ∈ rows i)).card := by
  classical
  let overlap (p : ι × ι) :=
    (starts.filter fun i => p.1 ∈ rows i ∧ p.2 ∈ rows i).card
  have count : ∑ p ∈ Q.offDiag, overlap p =
      ∑ i ∈ starts, (rows i).offDiag.card := by
    unfold overlap
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← card_filter]
    congr 1
    ext p
    constructor
    · intro hp
      obtain ⟨hQ, hA, hB⟩ := mem_filter.mp hp
      exact mem_offDiag.mpr ⟨hA, hB, (mem_offDiag.mp hQ).2.2⟩
    · intro hp
      obtain ⟨hA, hB, hne⟩ := mem_offDiag.mp hp
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨subset i hi hA, subset i hi hB, hne⟩, hA, hB⟩
  have card_sq (s : Finset ι) : s.card ^ 2 = s.card + s.offDiag.card := by
    rw [offDiag_card, pow_two]
    have := Nat.le_mul_self s.card
    omega
  have squares : ∑ i ∈ starts, (rows i).card ^ 2 =
      (∑ i ∈ starts, (rows i).card) + ∑ p ∈ Q.offDiag, overlap p := by
    rw [count, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => card_sq (rows i)
  have cs := sq_sum_le_card_mul_sum_sq (s := starts) (f := fun i => (rows i).card)
  rw [squares] at cs
  have total : (∑ i ∈ starts, (rows i).card) ^ 2 ≤
      2 * starts.card * ∑ p ∈ Q.offDiag, overlap p := by
    nlinarith [Nat.mul_le_mul_right (∑ i ∈ starts, (rows i).card) dense]
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp many
  obtain ⟨p, hp, hmax⟩ := exists_max_image Q.offDiag overlap
    ⟨(a,b), mem_offDiag.mpr ⟨ha,hb,hab⟩⟩
  have bound : ∑ z ∈ Q.offDiag, overlap z ≤ Q.card ^ 2 * overlap p := by
    calc
      _ ≤ Q.offDiag.card * overlap p := sum_le_card_nsmul _ _ _ hmax
      _ ≤ _ := Nat.mul_le_mul_right _ (by rw [offDiag_card, pow_two]; omega)
  obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp hp
  refine ⟨p.1, h₁, p.2, h₂, hne, ?_⟩
  simpa [overlap, mul_assoc] using total.trans (Nat.mul_le_mul_left _ bound)

/-- Choose a single common label (in the application, a lag multiplier
and error sign) before selecting the two strides. -/
theorem fixed_label_and_pair {ι κ Λ : Type*} [DecidableEq ι]
    (labels : Finset Λ) (Q : Finset ι) (starts : Finset κ)
    (rows : Λ → κ → Finset ι) (nonempty : labels.Nonempty) (many : 1 < Q.card)
    (subset : ∀ l ∈ labels, ∀ i ∈ starts, rows l i ⊆ Q)
    (dense : labels.card * (2 * starts.card) ≤
      ∑ l ∈ labels, ∑ i ∈ starts, (rows l i).card) :
    ∃ l ∈ labels, ∃ q ∈ Q, ∃ q' ∈ Q, q ≠ q' ∧
      (∑ j ∈ labels, ∑ i ∈ starts, (rows j i).card) ^ 2 ≤
        labels.card ^ 2 * (2 * starts.card * Q.card ^ 2 *
          (starts.filter fun i => q ∈ rows l i ∧ q' ∈ rows l i).card) := by
  classical
  let weight (l : Λ) := ∑ i ∈ starts, (rows l i).card
  obtain ⟨l, hl, hmax⟩ := exists_max_image labels weight nonempty
  have peak : ∑ j ∈ labels, weight j ≤ labels.card * weight l :=
    sum_le_card_nsmul _ _ _ hmax
  have good : 2 * starts.card ≤ weight l :=
    Nat.le_of_mul_le_mul_left (dense.trans peak) (card_pos.mpr nonempty)
  obtain ⟨q, hq, q', hq', hne, shared⟩ := fixed_pair Q starts (rows l) (subset l hl) many good
  refine ⟨l,hl,q,hq,q',hq',hne,?_⟩
  calc
    _ ≤ (labels.card * weight l) ^ 2 := Nat.pow_le_pow_left peak _
    _ = labels.card ^ 2 * weight l ^ 2 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ shared

/-- Once the label and strides are fixed, the resulting time lag is
fixed and translating the common start loses no multiplicity. -/
theorem translated_starts {q q' t : ℕ} (h : q ≤ q') :
    Function.Injective (fun i : ℕ => i + q * t) ∧
      ∀ i : ℕ, i + q * t + (q' - q) * t = i + q' * t := by
  refine ⟨fun a b hEq => Nat.add_right_cancel hEq, ?_⟩
  intro i
  rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le h]

/-- Two derived rows at the same start have even numerators. Their
second difference retains the error width and has norm divisible by four. -/
theorem second_difference {x a width : ℝ} (p₀ p₁ B₀ B₁ base : ℤ)
    (lo₀ : a ≤ p₀ - x * ((B₀ - base : ℤ) : ℝ))
    (hi₀ : p₀ - x * ((B₀ - base : ℤ) : ℝ) < a + width)
    (lo₁ : a ≤ p₁ - x * ((B₁ - base : ℤ) : ℝ))
    (hi₁ : p₁ - x * ((B₁ - base : ℤ) : ℝ) < a + width)
    (hp₀ : Even p₀) (hp₁ : Even p₁) (hB : Even (B₁ - B₀)) :
    |((p₁ - p₀ : ℤ) : ℝ) - x * ((B₁ - B₀ : ℤ) : ℝ)| < width ∧
      4 ∣ (p₁ - p₀) ^ 2 - 2 * (B₁ - B₀) ^ 2 := by
  have near := PrimeWindowShortLabels.difference_hit p₀ p₁ (B₀ - base) (B₁ - base)
    lo₀ hi₀ lo₁ hi₁
  have cancel : B₁ - base - (B₀ - base) = B₁ - B₀ := by ring
  refine ⟨by rwa [cancel] at near, ?_⟩
  obtain ⟨u, hu⟩ := hp₁.sub hp₀
  obtain ⟨v, hv⟩ := hB
  refine ⟨u ^ 2 - 2 * v ^ 2, ?_⟩
  rw [hu,hv]
  ring

end DecimalBlocks.PrimeWindowCrossStride
