import Mathlib

namespace DecimalBlocks.CarryAnnular
open Finset

/-- Every ordered pair below the diagonal has at least one early coordinate. -/
theorem half_cover (n : ℕ) (p : Finset (ℕ × ℕ)) (a : Finset ℕ)
    (hp : ∀ x ∈ p, x.1 ∈ a ∧ x.2 ∈ a ∧ x.1 + x.2 < n) :
    p.card ≤ 2 * (a.filter (fun i => i < (n+1)/2)).card * a.card := by
  let b := a.filter (fun i => i < (n+1)/2)
  have hs : p ⊆ (b ×ˢ a) ∪ (a ×ˢ b) := by
    intro x hx
    obtain ⟨ha,hb,hl⟩ := hp x hx
    rcases lt_or_ge x.1 ((n+1)/2) with h|h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨ha,h⟩,hb⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨ha,mem_filter.mpr ⟨hb,by omega⟩⟩)
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ _ := card_union_le _ _
    _ = _ := by rw [card_product,card_product]; unfold b; ring

/-- Normalized pair mass, old contribution, and late error. -/
theorem absorb (k p a e old : ℝ)
    (hp : p ≤ k/100) (ha : k/4 ≤ a)
    (ho : old ≤ k/100) (h : a/5 ≤ p + old + e) :
    3*k ≤ 100*e := by linarith

theorem seed (k p a e : ℝ) (hp : p ≤ k/20)
    (ha : k/2 ≤ a) (h : a/5 ≤ p+e) : k ≤ 20*e := by linarith

/-- The pointwise truncation used before averaging an arbitrary superlinear cost. -/
theorem truncation (d t a m y : ℝ) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hy : 0 ≤ y) (ha : 0 < a) (hcap : d ≤ m)
    (ht : t < d → a*d ≤ y) : d^2 ≤ t^2 + m*y/a := by
  rcases le_or_gt d t with h|h
  · have h0 := div_nonneg (mul_nonneg hm hy) ha.le
    nlinarith
  · have h1 : d ≤ y/a := (le_div_iff₀ ha).mpr (by linarith [ht h])
    have h2 := mul_le_mul_of_nonneg_left h1 hm
    rw [← mul_div_assoc] at h2
    nlinarith [mul_le_mul_of_nonneg_right hcap hd]

end DecimalBlocks.CarryAnnular

namespace DecimalBlocks.CarryAnnular

/-- The omitted upper-right square and the density cap improve the transport bound. -/
theorem positive_peak_density (b d r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hm : (1/2+d)/5 ≤ b*(1-r^2))
    (hu : 1-r^2 ≤ 1/2+4*d)
    (ht : r ≤ 1/2 → (4/7)*(1/2-r)^2 ≤ d) :
    5003/40000 < b := by
  have hpos : 0 < 1-r^2 := by nlinarith
  apply lt_of_mul_lt_mul_right _ (le_of_lt hpos)
  rcases le_total r (4/125) with h|h
  · have h1 := ht (by linarith)
    have h2 : 0 ≤ 4/7 - (4/7+5*(5003/40000))*(4/125+r) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h) h2]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r + 4/125 by linarith)]

end DecimalBlocks.CarryAnnular

namespace DecimalBlocks.CarryAnnular

/-- On the small late-mass branch the integrated surplus is still large. -/
theorem late_area (b l : ℝ) (hb : 0.13591 ≤ b)
    (hl : l ≤ 0.01) : 0.0017 < (b-l)/40 - b*l := by
  nlinarith [mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr hl)]

/-- The loss from allowing one positive peak per hundred million positions
is smaller than the spare budget in either branch. -/
theorem laplace_slack (b total loss : ℝ) (hb : b ≤ 0.136)
    (ht : total < 8/1000000)
    (hl : 1/100000 < loss)
    (h : loss ≤ total + 30000*b/(1800*100000000)) : False := by
  linarith

end DecimalBlocks.CarryAnnular
