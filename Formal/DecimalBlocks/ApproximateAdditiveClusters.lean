import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace DecimalBlocks.ApproximateAdditiveClusters

open Finset

/-- At a position where the shift has digit 1 through 8, exactly eight
input digits avoid a 7 both before and after addition, for either carry. -/
theorem eight_digits (d c : ℕ) (hd : 1 ≤ d) (hD : d ≤ 8) (hc : c ≤ 1) :
    ((range 10).filter fun j => j ≠ 7 ∧ (j + d + c) % 10 ≠ 7).card = 8 := by
  interval_cases d <;> interval_cases c <;> decide

/-- Closed interval digit cylinders allow both endpoint expansions. The
integer correction relating the two length-r prefixes is still bounded. -/
theorem prefix_correction {U V D H k : ℤ} {s t θ E : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hE : E ∈ Set.Icc (-1 : ℝ) 1)
    (heq : (V : ℝ) + t = U + s + D + θ + E + H*k) :
    ∃ c : ℤ, -2 ≤ c ∧ c ≤ 3 ∧ V = U+D+c+H*k := by
  let c := V-U-D-H*k
  have hcast : (c : ℝ) = s+θ+E-t := by dsimp [c]; push_cast; linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have bound : (-2 : ℝ) ≤ (c : ℝ) := by rw [hcast]; linarith [hs.1, ht.2, hθ.1, hE.1]
    exact_mod_cast bound
  · have bound : (c : ℝ) ≤ 3 := by rw [hcast]; linarith [hs.2, ht.1, hθ.2, hE.2]
    exact_mod_cast bound
  · dsimp [c]; ring

/-- Count digits from the eight-element set {1,...,8}. -/
def activeCount {L : ℕ} (w : Fin L → Fin 10) : ℕ :=
  (univ.filter fun i => 1 ≤ (w i).val ∧ (w i).val ≤ 8).card

def digitWeight (d : Fin 10) : ℕ := if 1 ≤ d.val ∧ d.val ≤ 8 then 1 else 16

theorem digit_weight_sum : ∑ d : Fin 10, digitWeight d = 40 := by decide

theorem word_weight_sum (L : ℕ) :
    ∑ w : Fin L → Fin 10, ∏ i, digitWeight (w i) = 40^L := by
  rw [← Fintype.sum_pow, digit_weight_sum]

theorem low_word_weight {L : ℕ} (w : Fin L → Fin 10) (hlow : 4*activeCount w ≤ L) :
    8^L ≤ ∏ i, digitWeight (w i) := by
  let boundary := (univ.filter fun i => ¬ (1 ≤ (w i).val ∧ (w i).val ≤ 8)).card
  have split : activeCount w + boundary = L := by
    simpa [activeCount, boundary] using
      (filter_card_add_filter_neg_card_eq_card (s := univ) fun i => 1 ≤ (w i).val ∧ (w i).val ≤ 8)
  have product : (∏ i, digitWeight (w i)) = 16^boundary := by
    simp [digitWeight, prod_ite, boundary]
  rw [product, show (8:ℕ) = 2^3 by decide, show (16:ℕ) = 2^4 by decide, ← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- At most 5^L decimal words of length L have at most L/4 active
digits. Each of them has weight at least 8^L, and all words weigh 40^L. -/
theorem low_word_count (L : ℕ) :
    (univ.filter fun w : Fin L → Fin 10 => 4*activeCount w ≤ L).card ≤ 5^L := by
  classical
  let s := univ.filter fun w : Fin L → Fin 10 => 4*activeCount w ≤ L
  have total :
      s.card * 8^L ≤ (5^L)*8^L := calc
    s.card * 8^L = ∑ _w ∈ s, 8^L := by simp
    _ ≤ ∑ w ∈ s, ∏ i, digitWeight (w i) := by
      apply sum_le_sum
      intro w hw
      exact low_word_weight w (mem_filter.mp hw).2
    _ ≤ ∑ w : Fin L → Fin 10, ∏ i, digitWeight (w i) :=
      sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 40^L := word_weight_sum L
    _ = 5^L*8^L := by rw [← mul_pow]; norm_num
  exact Nat.le_of_mul_le_mul_right total (by positivity)

theorem exponent_comparisons :
    (10:ℕ)*8^20 < 9^20 ∧ (10:ℕ)*5^4 < 9^4 := by norm_num

end DecimalBlocks.ApproximateAdditiveClusters
