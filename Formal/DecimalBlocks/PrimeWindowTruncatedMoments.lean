import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev

namespace DecimalBlocks.PrimeWindowTruncatedMoments

/-- The two Pell embeddings turn a small norm sum into one linear form
with explicit remainders after rounding the denominators. -/
theorem truncated_sum {ι : Type*} (s : Finset ι) (c e F M R Q : ι → ℝ)
    (root K : ℝ) (row : ∀ j ∈ s, F j = 2*root*Q j*e j+(e j)^2)
    (cut : ∀ j ∈ s, Q j = K*M j-R j) :
    (2*root*K)*(∑ j ∈ s, c j*M j*e j) =
      (∑ j ∈ s, c j*F j) + ∑ j ∈ s, c j*(2*root*R j*e j-(e j)^2) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [row j hj, cut j hj]
  ring

/-- Two nonzero weights giving exact dependence in both coordinates
imply equality of the two rational slopes. -/
theorem proportional_rows (a b P P' Q Q' : ℤ) (ha : a ≠ 0)
    (hp : a*P=b*P') (hq : a*Q=b*Q') : P*Q'=P'*Q := by
  apply mul_left_cancel₀ ha
  linear_combination Q'*hp - P'*hq

/-- The common repunit factor contributes a second-order congruence:
after one cancellation, rows whose coefficient also contains it vanish. -/
theorem quotient_congruence {ι : Type*} (s : Finset ι) (c Q M qpart main : ι → ℤ)
    (G : ℤ) (hG : G ≠ 0) (quot : ∀ j ∈ s, Q j=G*qpart j)
    (congr : ∀ j ∈ s, G ∣ M j*qpart j-main j)
    (vanishes : (∑ j ∈ s, c j*M j*Q j)=0) : G ∣ ∑ j ∈ s, c j*main j := by
  have canceled : (∑ j ∈ s, c j*(M j*qpart j)) = 0 := by
    apply (mul_eq_zero.mp (show G*(∑ j ∈ s, c j*(M j*qpart j))=0 from ?_)).resolve_left hG
    rw [Finset.mul_sum, ← vanishes]
    apply Finset.sum_congr rfl
    intro j hj
    rw [quot j hj]
    ring
  have same : G ∣ ∑ j ∈ s, c j*(M j*qpart j-main j) := by
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_right (congr j hj) _
  simp_rw [mul_sub] at same
  rwa [Finset.sum_sub_distrib, canceled, zero_sub, dvd_neg] at same

/-- Two rows sharing their terminal denominator term produce a genuine
shorter-lag return between their respective sources. -/
theorem source_difference (root scale earlier later target p p' : ℝ)
    (near : |(p-root*(target-earlier))-(p'-root*(target-later))| ≤ scale) :
    |(p-p')-root*(later-earlier)| ≤ scale := by
  convert near using 2
  ring

/-- Removing one row per occupied cell and the large consecutive gaps,
then charging each source pair to at most r terminal labels. -/
theorem deep_pair_count {M cells large r pairs : ℝ}
    (loss : cells+large ≤ M/2) (charge : M-cells-large ≤ r*pairs) :
    M/2 ≤ r*pairs := by linarith

/-- If h-tuples are assigned to progression-sum cells, a near-energy
upper bound controls the total number of tuples by the number of cells. -/
theorem progression_capacity {ι : Type*} (cells : Finset ι) (count : ι → ℕ)
    (tuples C : ℕ) (positive : 0 < tuples)
    (total : ∑ j ∈ cells, count j = tuples)
    (energy : ∑ j ∈ cells, (count j)^2 ≤ C*tuples) :
    tuples ≤ cells.card*C := by
  have cs : (∑ j ∈ cells, count j)^2 ≤ cells.card * ∑ j ∈ cells, (count j)^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [total, pow_two] at cs
  have bound := cs.trans (Nat.mul_le_mul_left cells.card energy)
  rw [← Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_right bound positive

end DecimalBlocks.PrimeWindowTruncatedMoments
