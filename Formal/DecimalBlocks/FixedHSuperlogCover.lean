import Mathlib

namespace DecimalBlocks.FixedHSuperlogCover

open Finset

/-- Reciprocal rounding gives the required denominator without a
Diophantine assumption on the Taylor coefficient. -/
theorem reciprocal_approximation {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ q : ℕ, 0 < q ∧ 1/t-1 < q ∧ (q:ℝ) ≤ 1/t ∧
      |t-1/(q:ℝ)| ≤ 1/(q:ℝ)^2 := by
  let q := ⌊1/t⌋₊
  have qle : (q:ℝ) ≤ 1/t := Nat.floor_le (by positivity)
  have qlt : 1/t < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have htwo : 2 ≤ 1/t := (le_div_iff₀ ht).mpr (by linarith)
  have qp : 0 < (q:ℝ) := by linarith
  have tq : (q:ℝ)*t ≤ 1 := (le_div_iff₀ ht).mp qle
  have tq' : 1 < ((q:ℝ)+1)*t := (div_lt_iff₀ ht).mp qlt
  have ord : t ≤ 1/(q:ℝ) :=
    (le_div_iff₀ qp).mpr (by linarith [mul_comm (q:ℝ) t])
  refine ⟨q, by exact_mod_cast qp, by linarith, qle, ?_⟩
  rw [abs_of_nonpos (by linarith : t-1/(q:ℝ) ≤ 0)]
  apply (le_div_iff₀ (sq_pos_of_pos qp)).mpr
  have cancel : 1/(q:ℝ)*(q:ℝ)^2=(q:ℝ) := by field_simp; ring
  nlinarith [mul_nonneg qp.le (le_of_lt (sub_pos.mpr tq')), cancel]

/-- A constant fraction of the Taylor orders has nontrivial denominator
bounds in the Vinogradov estimate, even with the rounding of both ends. -/
theorem many_orders (u : ℝ) (hu : 10 ≤ u) :
    (⌈3*u⌉₊ : ℝ)/25 ≤ ((Icc ⌈6*u/5⌉₊ ⌊3*u/2⌋₊).card : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have lo := Nat.ceil_lt_add_one (show 0 ≤ 6*u/5 by positivity)
  have hi := Nat.lt_floor_add_one (3*u/2)
  have up := Nat.ceil_lt_add_one (show 0 ≤ 3*u by positivity)
  have order : (⌈6*u/5⌉₊ : ℝ) ≤ ⌊3*u/2⌋₊ + 1 := by linarith
  have hn : ⌈6*u/5⌉₊ ≤ ⌊3*u/2⌋₊ + 1 := by exact_mod_cast order
  rw [Nat.card_Icc, Nat.cast_sub hn]
  push_cast
  linarith

theorem denominator_exponents {u j : ℝ} (hu : 10 ≤ u)
    (low : 6*u/5 ≤ j) (high : j ≤ 3*u/2) :
    (15:ℝ)/100*j ≤ (99:ℝ)/100*j-u ∧
      (101:ℝ)/100*j-u ≤ (35:ℝ)/100*j := by
  constructor <;> linarith

theorem remainder_exponent {u k : ℝ} (h : 3*u ≤ k) (hk : 0 ≤ k) :
    u-99/100*(k+1) ≤ -2*26/100*(k+1)-1/16 := by linarith

/-- Positive support from a first moment and an upper second moment.
No independence assumptions are needed. -/
theorem support_second_moment {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i)^2 ≤ ((s.filter fun i => 0 < f i).card:ℝ) *
      (∑ i ∈ s, (f i)^2) := by
  let t := s.filter fun i => 0 < f i
  have sub : t ⊆ s := filter_subset _ _
  have all : (∑ i ∈ t, f i) = ∑ i ∈ s, f i := by
    apply sum_subset sub
    intro i hs ht
    have hh : ¬ 0 < f i := fun h => ht (mem_filter.mpr ⟨hs,h⟩)
    exact le_antisymm (le_of_not_gt hh) (hf i hs)
  have squares : (∑ i ∈ t, (f i)^2) ≤ ∑ i ∈ s, (f i)^2 :=
    sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg (f i))
  have cs := sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  rw [← all]
  exact cs.trans (mul_le_mul_of_nonneg_left squares (by positivity))

end DecimalBlocks.FixedHSuperlogCover
