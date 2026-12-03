import DecimalBlocks.WeakTenfoldFourier
import DecimalBlocks.WeakSumsetEndpoints
import Mathlib.MeasureTheory.Integral.MeanInequalities

namespace DecimalBlocks.AlgebraicDigitSums

open Finset
open MeasureTheory
open scoped ENNReal

/-- Apply to the circle measure weighted by |1-z^p|² and to Y = |F|².
It transfers the Dth moment of Y to the generating polynomial's boundary. -/
theorem weighted_moment_root {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Y : α → ℝ≥0∞) (meas : AEMeasurable Y μ) (D : ℕ) (hD : 2 ≤ D) :
    (∫⁻ a, Y a ∂μ) ≤ (∫⁻ a, Y a ^ (D : ℝ) ∂μ) ^ (1/(D:ℝ)) *
      (μ Set.univ) ^ (1-1/(D:ℝ)) := by
  have h1 : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hd : (0:ℝ) < D := by linarith
  have invle : 1/(D:ℝ) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have one : (D:ℝ)*(1/(D:ℝ))=1 := by field_simp
  have h := ENNReal.lintegral_mul_norm_pow_le (μ:=μ)
    (f:=fun a => Y a ^ (D:ℝ)) (g:=fun _ => (1:ℝ≥0∞))
    (meas.pow_const _) aemeasurable_const (show 0≤1/(D:ℝ) by positivity)
    (sub_nonneg.mpr invle) (by ring)
  simpa only [← ENNReal.rpow_mul, one, ENNReal.rpow_one, ENNReal.one_rpow, mul_one,
    lintegral_const, one_mul] using h

/-- The base, rather than the degree of the polynomial, sets the threshold. -/
theorem positive_carry_falls {B u d l : ℕ} (positive : 0 < l)
    (step : u = d+B*l) : B ≤ u := by
  have h := Nat.mul_le_mul_left B positive
  change B*1 ≤ B*l at h
  rw [Nat.mul_one] at h
  omega

/-- Split the Dth power into tuples having D distinct positions and collisions. -/
theorem distinct_and_repeated {R : Type*} [CommSemiring R] (A : Finset ℕ)
    (w : ℕ → R) (D : ℕ) :
    (∑ a ∈ A, w a)^D =
      (∑ f ∈ (Fintype.piFinset fun _ : Fin D => A) with Function.Injective f, ∏ i, w (f i)) +
      (∑ f ∈ (Fintype.piFinset fun _ : Fin D => A) with ¬ Function.Injective f, ∏ i, w (f i)) := by
  classical
  rw [Finset.sum_pow', Finset.sum_filter_add_sum_filter_not]

/-- Each collision term uses strictly fewer than D freely chosen positions. -/
theorem fewer_positions (D : ℕ) (f : Fin D → ℕ) (h : ¬Function.Injective f) :
    (univ.image f).card < D := by
  have le : (univ.image f).card ≤ D := by simpa using (card_image_le (s := univ) (f := f))
  by_contra! ge
  have eq : (univ.image f).card = (univ : Finset (Fin D)).card := by simpa using le.antisymm ge
  have inj := (card_image_iff.mp eq)
  exact h (fun _ _ he => inj (by simp) (by simp) he)

/-- Algebraic absorption used to control the smaller products in Newton's identities. -/
theorem absorb_diagonals (t C X : ℝ) (n : ℕ) (hx : 0 ≤ X)
    (bound : X^(n+1) ≤ t + C*X^n) : X ≤ 2*C ∨ X^(n+1) ≤ 2*t := by
  by_cases small : X ≤ 2*C
  · exact Or.inl small
  · right
    have h := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge small)) (pow_nonneg hx n)
    rw [pow_succ] at bound ⊢
    nlinarith only [h,bound]

/-- The middle positions can be kept fixed in every representation while
moving the outer pair in opposite directions. The fixed range is disjoint
from the moving ranges, so the witnesses are distinct even as unordered sets. -/
theorem extend_shifted_pair (A middle : Finset ℕ) (i j p g : ℕ) (hp : 0<p)
    (sep : i+g*p < j-g*p) (inside : middle ⊆ A)
    (central : ∀ a ∈ middle, i+g*p<a ∧ a<j-g*p)
    (left : ∀ t ≤ g, i+t*p ∈ A) (right : ∀ t ≤ g, j-t*p ∈ A) :
    g+1 ≤ ((A.powersetCard (middle.card+2)).filter
      fun S => (∑ a ∈ S, a) = (∑ a ∈ middle, a)+i+j).card := by
  classical
  let f := fun t : ℕ => insert (i+t*p) (insert (j-t*p) middle)
  have order (t : ℕ) (ht : t ≤ g) : i+t*p < j-t*p := by
    have h := Nat.mul_le_mul_right p ht
    omega
  have excluded (t : ℕ) (ht : t ≤ g) : i+t*p ∉ middle ∧ j-t*p ∉ middle := by
    have h := Nat.mul_le_mul_right p ht
    exact ⟨fun hm => by have := (central _ hm).1; omega,
           fun hm => by have := (central _ hm).2; omega⟩
  have member (t : ℕ) (ht : t ≤ g) : f t ∈ (A.powersetCard (middle.card+2)).filter
      (fun S => (∑ a ∈ S, a) = (∑ a ∈ middle, a)+i+j) := by
    obtain ⟨hl,hr⟩ := excluded t ht
    have ne := (order t ht).ne
    have hmul := Nat.mul_le_mul_right p ht
    simp only [f, mem_filter, mem_powersetCard, insert_subset_iff, card_insert_of_not_mem,
      ne, hl, hr, mem_insert, or_self, not_false_eq_true, sum_insert, true_or, true_and]
    refine ⟨⟨⟨left t ht,right t ht,inside⟩,True.intro⟩,?_⟩
    omega
  have inject : Set.InjOn f (range (g+1) : Finset ℕ) := by
    intro a ha b hb eq
    have hag : a ≤ g := by have := mem_range.mp ha; omega
    have hbg : b ≤ g := by have := mem_range.mp hb; omega
    have hmem : i+a*p ∈ f b := eq ▸ mem_insert_self _ _
    have hm := Nat.mul_le_mul_right p hag
    have hn := Nat.mul_le_mul_right p hbg
    have ex := (excluded a hag).1
    simp only [f, mem_insert, ex, or_false] at hmem
    have he : i+a*p = i+b*p := by omega
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel he)
  simpa only [card_range] using card_le_card_of_injOn f (fun t ht => member t (by have := mem_range.mp ht; omega)) inject

end DecimalBlocks.AlgebraicDigitSums
