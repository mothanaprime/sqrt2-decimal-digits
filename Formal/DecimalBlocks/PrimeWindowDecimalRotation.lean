import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowDecimalRotation

open Finset

/-- Pairwise minima agree after translation. Apart from a point of maximal
first coordinate and at most one other point, the coordinates themselves agree. -/
theorem recover_coordinates {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u v : ι → ℤ) (ν : ℤ) {p : ι} (hp : p ∈ s)
    (top : ∀ i ∈ s, u i ≤ u p)
    (distinct : ∀ i ∈ s, ∀ j ∈ s, u i = u j → i = j)
    (pairwise_min : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      min (u i) (u j) = ν + min (v i) (v j)) :
    s.card ≤ (s.filter fun i => u i = ν + v i).card + 2 := by
  let good := s.filter fun i => u i = ν + v i
  let bad := (s.erase p).filter fun i => v p < v i
  have rel (i : ι) (hi : i ∈ s) (hne : i ≠ p) :
      u i = ν + min (v i) (v p) := by
    simpa [min_eq_left (top i hi)] using pairwise_min i hi p hp hne
  have bad_card : bad.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha', hpa⟩ := mem_filter.mp ha
    obtain ⟨hb', hpb⟩ := mem_filter.mp hb
    obtain ⟨hap, has⟩ := mem_erase.mp ha'
    obtain ⟨hbp, hbs⟩ := mem_erase.mp hb'
    apply distinct a has b hbs
    rw [rel a has hap, rel b hbs hbp, min_eq_right hpa.le, min_eq_right hpb.le]
  have cover : s ⊆ (good ∪ bad) ∪ {p} := by
    intro i hi
    by_cases hne : i = p
    · simp [hne]
    · rcases le_or_gt (v i) (v p) with h | h
      · have ok : i ∈ good := mem_filter.mpr ⟨hi, by
          simpa [min_eq_left h] using rel i hi hne⟩
        exact mem_union_left _ (mem_union_left _ ok)
      · have ok : i ∈ bad := mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hi⟩, h⟩
        exact mem_union_left _ (mem_union_right _ ok)
  have hc := (card_le_card cover).trans (card_union_le (good ∪ bad) {p})
  have hg := card_union_le good bad
  have hp_card : ({p} : Finset ι).card = 1 := card_singleton p
  change s.card ≤ good.card + 2
  omega

/-- The intercept of an exact line in the fixed-lag time coordinates. -/
theorem intercept_from_pair {d x y c t : ℝ} (hd : d ≠ 1)
    (hx : x = t + c) (hy : y = d*t + c) : (d*x-y)/(d-1) = c := by
  apply (div_eq_iff (sub_ne_zero.mpr hd)).mpr
  rw [hx, hy]
  ring

/-- For one power of ten, two successive short differences impose
incompatible lower and upper bounds on the middle exponent. -/
theorem no_middle_exponent {q i j k v : ℤ}
    (span : k-i ≤ q) (low : v < j-i) (high : q-(k-j) ≤ v) : False := by omega

/-- Two time indices assigned to the same lift of a predicted Pell phase
are confined to a real interval of this width. -/
theorem fixed_lift_span {m x y c w : ℝ} (hm : 0 < m)
    (hx : |m*x-c| ≤ w) (hy : |m*y-c| ≤ w) :
    |x-y| ≤ (2*w)/m := by
  apply (le_div_iff₀ hm).mpr
  calc
    |x-y| * m = |(m*x-c)-(m*y-c)| := by
      rw [show (m*x-c)-(m*y-c) = (x-y)*m by ring, abs_mul, abs_of_pos hm]
    _ ≤ |m*x-c| + |m*y-c| := abs_sub _ _
    _ ≤ 2*w := by linarith

/-- Subtract two true rows of the same intercept and the same numerator
class. Exact divisibility improves the return precision by the whole modulus. -/
theorem peeled_pair_bound {p₁ p₂ x y m g z c ε : ℝ} (hg : 0 < g)
    (hp : p₂ - p₁ = g * m) (hx : y - x = g * z)
    (h₁ : |p₁ - x - c| ≤ ε) (h₂ : |p₂ - y - c| ≤ ε) :
    |m - z| ≤ (2 * ε) / g := by
  apply (le_div_iff₀ hg).mpr
  have h : (p₂ - y - c) - (p₁ - x - c) = (m - z) * g := by
    linear_combination hp - hx
  calc
    |m - z| * g = |(p₂ - y - c) - (p₁ - x - c)| := by
      rw [h, abs_mul, abs_of_pos hg]
    _ ≤ |p₂ - y - c| + |p₁ - x - c| := abs_sub _ _
    _ ≤ 2 * ε := by linarith

/-- On an affine branch the earlier error is exponentially close to the
intercept when one later label on the same branch survives. -/
theorem branch_tail_bound {early late c scale bound : ℝ}
    (hscale : 0 ≤ scale) (h : early - c = scale * (late - c))
    (hlate : |late| ≤ bound) (hc : |c| ≤ (11/9 : ℝ) * bound) :
    |early - c| ≤ scale * ((20/9 : ℝ) * bound) := by
  rw [h, abs_mul, abs_of_nonneg hscale]
  apply mul_le_mul_of_nonneg_left _ hscale
  have htri := abs_sub late c
  linarith

end DecimalBlocks.PrimeWindowDecimalRotation
