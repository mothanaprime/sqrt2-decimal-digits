import DecimalBlocks.PrimeWindowEndpointTrim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowSubgroupArcs

open Finset

/-- A lag in the pooled interval identifies both its prime stride and its label. -/
theorem pooled_lag_injective {q q' t t' : ℕ}
    (hq : q.Prime) (hq' : q'.Prime) (ht' : 0<t') (short : t'<q)
    (same : q*t=q'*t') : q=q' ∧ t=t' := by
  have dvd : q ∣ q'*t' := same ▸ Nat.dvd_mul_right q t
  rcases hq.dvd_mul.mp dvd with stride | label
  · have eq := (Nat.dvd_prime hq').mp stride
    rcases eq with h | h
    · exact (hq.ne_one h).elim
    · exact ⟨h, Nat.eq_of_mul_eq_mul_left hq.pos (h ▸ same)⟩
  · exact (Nat.not_dvd_of_pos_of_lt ht' short label).elim

/-- A fully cancelled rational intercept gives a common factor of the true
numerator and denominator. The long lag makes that factor larger than one. -/
theorem nonzero_intercept {a b P U M : ℕ} (bpos : 0<b) (reduced : a.Coprime b)
    (primitive : P.Coprime (M*U)) (large : b<U) : b*P ≠ a*U := by
  intro eq
  have div : b ∣ U := reduced.symm.dvd_of_dvd_mul_left (eq ▸ Nat.dvd_mul_right b P)
  obtain ⟨v, hv⟩ := div
  have id : P = a*v := by
    apply Nat.eq_of_mul_eq_mul_left bpos
    rw [eq,hv]; ring
  have h1 : v ∣ P := id ▸ Nat.dvd_mul_left v a
  have h2 : v ∣ M*U := dvd_mul_of_dvd_right (hv ▸ Nat.dvd_mul_left v b) M
  have vone := Nat.eq_one_of_dvd_coprimes primitive h1 h2
  simp [vone] at hv
  omega

/-- Pairwise cosine correlations follow from the two nonzero frequency sums. -/
theorem cosine_pair {ι : Type*} (S : Finset ι) (x y : ι → ℝ) (E : ℝ)
    (plus : ∑ i ∈ S, Real.cos (x i + y i) ≤ E)
    (minus : ∑ i ∈ S, Real.cos (x i - y i) ≤ E) :
    ∑ i ∈ S, Real.cos (x i)*Real.cos (y i) ≤ E := by
  have eq : 2*(∑ i ∈ S, Real.cos (x i)*Real.cos (y i)) =
      (∑ i ∈ S, Real.cos (x i+y i)) + ∑ i ∈ S, Real.cos (x i-y i) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [Real.cos_add,Real.cos_sub]
    ring
  linarith

/-- Correlation bounds control a short arc via the squared sum of real scores.
The frequencies, orbit, and tested subset are all finite. -/
theorem arc_second_moment {ι κ : Type*} [DecidableEq κ]
    (S T : Finset ι) (F : Finset κ) (score : ι → κ → ℝ) (e : ℝ)
    (sub : T ⊆ S) (he : 0≤e)
    (large : ∀ x ∈ T, ∀ j ∈ F, 1/2 ≤ score x j)
    (diag : ∀ j ∈ F, ∑ x ∈ S, score x j*score x j ≤ S.card)
    (off : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
          ∑ x ∈ S, score x i*score x j ≤ e) :
    (T.card:ℝ)*((F.card:ℝ)/2)^2 ≤
      (F.card:ℝ)*((S.card:ℝ)+(F.card:ℝ)*e) := by
  classical
  have low (x : ι) (hx : x ∈ T) : (F.card:ℝ)/2 ≤ ∑ j ∈ F, score x j := by
    calc
      (F.card:ℝ)/2 = ∑ _j ∈ F, (1/2:ℝ) := by simp; ring
      _ ≤ _ := sum_le_sum (large x hx)
  have row (i : κ) (h : i ∈ F) :
      ∑ j ∈ F, (∑ x ∈ S, score x i*score x j) ≤ (S.card:ℝ)+(F.card:ℝ)*e := by
    calc
      _ ≤ ∑ j ∈ F, ((if i=j then (S.card:ℝ) else 0)+e) := by
        apply sum_le_sum
        intro j hj
        by_cases eq : i=j
        · subst j; simpa using (diag i h).trans (le_add_of_nonneg_right he)
        · simpa [eq] using off i h j hj eq
      _ = _ := by simp [sum_add_distrib,h]
  calc
    _ = ∑ _x ∈ T, ((F.card:ℝ)/2)^2 := by simp
    _ ≤ ∑ x ∈ T, (∑ j ∈ F, score x j)^2 := by
      apply sum_le_sum
      intro x hx
      exact pow_le_pow_left₀ (by positivity) (low x hx) _
    _ ≤ ∑ x ∈ S, (∑ j ∈ F, score x j)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ = ∑ i ∈ F, ∑ j ∈ F, (∑ x ∈ S, score x i*score x j) := by
      simp_rw [pow_two,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _ ≤ ∑ _i ∈ F, ((S.card:ℝ)+(F.card:ℝ)*e) := sum_le_sum row
    _ = _ := by simp [mul_add]

end DecimalBlocks.PrimeWindowSubgroupArcs
