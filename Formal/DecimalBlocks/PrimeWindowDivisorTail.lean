import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowDivisorTail

open Finset

/-- Rankin's truncation of a reciprocal sum for every real nonnegative exponent. -/
theorem rankin_reciprocal_tail (S : Finset ℕ) {D : ℕ} (hD : 0 < D)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    ∑ u ∈ S.filter (D ≤ ·), 1 / (u : ℝ) ≤
      (D : ℝ) ^ (-σ) * ∑ u ∈ S, (u : ℝ) ^ (σ-1) := by
  have dr : 0 < (D : ℝ) := by exact_mod_cast hD
  have dp : 0 < (D : ℝ)^σ := Real.rpow_pos_of_pos dr _
  calc
    _ ≤ ∑ u ∈ S.filter (D ≤ ·), (D : ℝ)^(-σ) * (u : ℝ)^(σ-1) := by
      apply sum_le_sum
      intro u hu
      have hdu : (D : ℝ) ≤ u := by exact_mod_cast (mem_filter.mp hu).2
      have ur : 0 < (u : ℝ) := dr.trans_le hdu
      have le := Real.rpow_le_rpow dr.le hdu hσ
      rw [Real.rpow_sub_one ur.ne', Real.rpow_neg dr.le, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ ur.le
      calc
        (1 : ℝ) = ((D : ℝ)^σ)⁻¹ * (D : ℝ)^σ := (inv_mul_cancel₀ dp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left le (inv_nonneg.mpr dp.le)
    _ ≤ ∑ u ∈ S, (D : ℝ)^(-σ) * (u : ℝ)^(σ-1) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
    _ = _ := (mul_sum ..).symm

/-- A selected divisor family may be enlarged only on the weighted side. -/
theorem divisor_tail (S : Finset ℕ) {J D : ℕ} (sub : S ⊆ J.divisors)
    (hD : 0 < D) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∑ u ∈ S.filter (D ≤ ·), 1 / (u : ℝ) ≤
      (D : ℝ)^(-σ) * ∑ u ∈ J.divisors, (u : ℝ)^(σ-1) := by
  apply (rankin_reciprocal_tail S hD hσ).trans
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)) (by positivity)

/-- In a dyadic interval the quotient of the translated index is injective
on one residue class. The estimate also applies to any subset of that class. -/
theorem dyadic_class_card (S : Finset ℕ) {Z m a : ℕ}
    (span : ∀ n ∈ S, Z ≤ n ∧ n < 2*Z) (res : ∀ n ∈ S, n ≡ a [MOD m]) :
    S.card ≤ Z/m+1 := by
  let code (n : ℕ) := (n-Z)/m
  have h : S.card ≤ (range (Z/m+1)).card := by
    apply card_le_card_of_injOn code
    · intro n hn
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by have := span n hn; omega))
    · intro n hn l hl eq
      have qual : (n-Z)/m = (l-Z)/m := eq
      have dn := (span n hn).1
      have dl := (span l hl).1
      have modEq : n-Z ≡ l-Z [MOD m] := by
        apply Nat.ModEq.add_left_cancel' Z
        simpa [Nat.add_sub_of_le dn, Nat.add_sub_of_le dl] using (res n hn).trans (res l hl).symm
      have rem : (n-Z)%m = (l-Z)%m := modEq
      have sum₁ := Nat.mod_add_div (n-Z) m
      have sum₂ := Nat.mod_add_div (l-Z) m
      rw [qual, rem] at sum₁
      omega
  simpa using h

/-- The reciprocal weight costs one inverse modulus and one endpoint
term per occupied dyadic interval, uniformly in the residue. -/
theorem dyadic_class_reciprocal (S : Finset ℕ) {Z m a : ℕ} (hZ : 0 < Z) (hm : 0 < m)
    (span : ∀ n ∈ S, Z ≤ n ∧ n < 2*Z) (res : ∀ n ∈ S, n ≡ a [MOD m]) :
    ∑ n ∈ S, 1/(n : ℝ) ≤ 1/(m : ℝ) + 1/(Z : ℝ) := by
  have zr : 0 < (Z : ℝ) := by exact_mod_cast hZ
  have mr : 0 < (m : ℝ) := by exact_mod_cast hm
  have card := dyadic_class_card S span res
  have cr : (S.card : ℝ) ≤ ((Z/m : ℕ) : ℝ) + 1 := by exact_mod_cast card
  have dq : ((Z/m : ℕ) : ℝ) * (m : ℝ) ≤ Z := by exact_mod_cast Nat.div_mul_le_self Z m
  calc
    _ ≤ ∑ _n ∈ S, 1/(Z : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact one_div_le_one_div_of_le zr (by exact_mod_cast (span n hn).1)
    _ = (S.card : ℝ) / Z := by simp [div_eq_mul_inv]
    _ ≤ (((Z/m : ℕ) : ℝ)+1)/Z := by gcongr
    _ ≤ _ := by
      apply (div_le_iff₀ zr).2
      have bound := (le_div_iff₀ mr).2 dq
      calc
        _ ≤ (Z : ℝ)/m+1 := by linarith
        _ = _ := by field_simp; ring

open scoped ArithmeticFunction.vonMangoldt

/-- The logarithmic gcd threshold charges its reciprocal mass to the entire
weighted logarithmic moment. No prime hypothesis on the sample is required. -/
theorem log_gcd_threshold (S : Finset ℕ) (J : ℕ) (hJ : 0 < J) (D : ℝ) :
    D * ∑ p ∈ S.filter (fun p => D ≤ Real.log (Nat.gcd J (p-1) : ℝ)), 1/(p : ℝ) ≤
      ∑ p ∈ S, Real.log (Nat.gcd J (p-1) : ℝ) / p := by
  classical
  rw [mul_sum]
  apply le_trans (sum_le_sum (g := fun p => Real.log (Nat.gcd J (p-1) : ℝ)/(p : ℝ)) ?_)
  · apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    intro p _ _
    apply div_nonneg _ (by positivity)
    exact Real.log_nonneg (by exact_mod_cast Nat.gcd_pos_of_pos_left (p-1) hJ)
  · intro p hp
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right (mem_filter.mp hp).2 (inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p))

/-- Expand the logarithm by the prime powers dividing both J and p-1, and
reverse the sums. Von Mangoldt already vanishes at every other divisor. -/
theorem log_gcd_divisor_exchange (S : Finset ℕ) {J : ℕ} (hJ : 0 < J) :
    ∑ p ∈ S, Real.log (Nat.gcd J (p-1) : ℝ)/p =
      ∑ d ∈ J.divisors, Λ d * ∑ p ∈ S.filter (fun p => d ∣ p-1), 1/(p : ℝ) := by
  classical
  have divs (p : ℕ) :
      (Nat.gcd J (p-1)).divisors = J.divisors.filter (fun d => d ∣ p-1) := by
    ext d
    simp [Nat.mem_divisors, hJ.ne', (Nat.gcd_pos_of_pos_left (p-1) hJ).ne', Nat.dvd_gcd_iff]
  simp_rw [← ArithmeticFunction.vonMangoldt_sum, divs, sum_filter, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  by_cases h : d ∣ p-1 <;> simp [h, div_eq_mul_inv]

/-- The large prime powers cost the full logarithm of J, times just one
uniform reciprocal weight. Choose M near sqrt(Z) in a dyadic application. -/
theorem large_divisor_weight {J M Z : ℕ} (hM : 0<M) (hZ : 0<Z) :
    ∑ d ∈ J.divisors.filter (M ≤ ·), Λ d * (1/(d : ℝ)+1/(Z : ℝ)) ≤
      (1/(M : ℝ)+1/(Z : ℝ))*Real.log (J : ℝ) := by
  have mr : 0 < (M : ℝ) := by exact_mod_cast hM
  rw [← ArithmeticFunction.vonMangoldt_sum, mul_comm, sum_mul]
  apply le_trans (sum_le_sum (g := fun d => Λ d * (1/(M : ℝ)+1/(Z : ℝ))) ?_)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun _ _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
  · intro d hd
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    exact add_le_add_right (one_div_le_one_div_of_le mr (by exact_mod_cast (mem_filter.mp hd).2)) _

/-- The complete large-modulus contribution after the divisor exchange.
Both truncation and sample may be chosen separately in every dyadic block. -/
theorem large_gcd_class_mass (S : Finset ℕ) {J M Z : ℕ} (hM : 0<M) (hZ : 0<Z)
    (span : ∀ p ∈ S, Z ≤ p ∧ p < 2*Z) :
    ∑ d ∈ J.divisors.filter (M ≤ ·), Λ d *
      ∑ p ∈ S.filter (fun p => d ∣ p-1), 1/(p : ℝ) ≤
        (1/(M : ℝ)+1/(Z : ℝ))*Real.log (J : ℝ) := by
  apply le_trans _ (large_divisor_weight (J := J) hM hZ)
  apply sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
  apply dyadic_class_reciprocal _ (a := 1) hZ (hM.trans_le (mem_filter.mp hd).2)
  · intro p hp
    exact span p (mem_filter.mp hp).1
  · intro p hp
    obtain ⟨hs, dvd⟩ := mem_filter.mp hp
    have pos := hZ.trans_le (span p hs).1
    have congr := (Nat.modEq_zero_iff_dvd.mpr dvd).add_right 1
    simpa [Nat.sub_add_cancel (show 1 ≤ p from pos)] using congr

end DecimalBlocks.PrimeWindowDivisorTail
