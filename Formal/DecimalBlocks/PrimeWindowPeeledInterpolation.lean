import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowPeeledInterpolation

open Finset Polynomial

/-- The distance and side of a second exponent relative to a fixed node. -/
def gapSide (a b : ℕ) : Bool × ℕ :=
  if b < a then (false, a-b) else (true, b-a)

/-- A product working simultaneously for every subset of [0,D]. -/
def clearingProduct (D : ℕ) : ℤ := ∏ d ∈ Icc 1 D, ((10 : ℤ)^d-1)

theorem clearingProduct_succ (a : ℕ) :
    clearingProduct (a+1) = clearingProduct a * ((10 : ℤ)^(a+1)-1) := by
  exact prod_Icc_succ_top (by omega) _

/-- The Gaussian binomial quotient is integral, by the q-Pascal recursion. -/
theorem split_product_dvd (a b : ℕ) :
    clearingProduct a * clearingProduct b ∣ clearingProduct (a+b) := by
  induction a generalizing b with
  | zero => simp [clearingProduct]
  | succ a ih =>
    induction b with
    | zero => simp [clearingProduct]
    | succ b jb =>
      obtain ⟨u,hu⟩ := ih (b+1)
      obtain ⟨v,hv⟩ := jb
      let c := (10 : ℤ)^(a+1)
      let d := (10 : ℤ)^(b+1)
      have hp : (10 : ℤ)^(a+1+(b+1)) = c*d := pow_add ..
      have he : clearingProduct (a+(b+1)) = clearingProduct (a+1)*clearingProduct b*v := by
        rw [show a+(b+1) = (a+1)+b by omega]
        exact hv
      refine ⟨u+c*v, ?_⟩
      calc
        clearingProduct (a+1+(b+1)) = clearingProduct (a+(b+1)) * (c*d-1) := by
          rw [show a+1+(b+1) = a+(b+1)+1 by omega, clearingProduct_succ]
          rw [← hp, show a+(b+1)+1 = a+1+(b+1) by omega]
        _ = clearingProduct (a+(b+1)) * (c-1) +
              clearingProduct (a+(b+1)) * c*(d-1) := by ring
        _ = clearingProduct (a+1) * clearingProduct (b+1) * (u+c*v) := by
          nth_rw 1 [hu]
          nth_rw 1 [he]
          rw [clearingProduct_succ a, clearingProduct_succ b]
          dsimp [c,d]
          ring

theorem gap_denominator_dvd (s : Finset ℕ) {a D : ℕ} (ha : a ≤ D)
    (hs : ∀ b ∈ s, b ≤ D) :
    (∏ b ∈ s.erase a, ((10 : ℤ)^(gapSide a b).2-1)) ∣ clearingProduct D := by
  let e := gapSide a
  let S := (s.erase a).image e
  have inj : Set.InjOn e ↑(s.erase a) := by
    intro b hb c hc he
    by_cases hb' : b < a <;> by_cases hc' : c < a <;>
      simp [e, gapSide, hb', hc'] at he <;> omega
  let lo : Finset (Bool × ℕ) := {false} ×ˢ Icc 1 a
  let hi : Finset (Bool × ℕ) := {true} ×ˢ Icc 1 (D-a)
  have disj : Disjoint lo hi := by
    apply Finset.disjoint_left.mpr
    rintro ⟨b,k⟩ h1 h2
    simp [lo,hi] at h1 h2
    cases b <;> simp_all
  have sub : S ⊆ lo ∪ hi := by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    obtain ⟨hne,hbs⟩ := mem_erase.mp hb
    have hbound := hs b hbs
    by_cases h : b < a <;> simp [lo,hi,e, gapSide, h] <;> omega
  let f : Bool × ℕ → ℤ := fun v => 10^v.2-1
  have result := prod_dvd_prod_of_subset _ _ f sub
  rw [show (∏ v ∈ S, f v) = ∏ b ∈ s.erase a, f (e b) from prod_image inj] at result
  rw [prod_union disj] at result
  have part : (∏ b ∈ s.erase a, ((10 : ℤ)^(gapSide a b).2-1)) ∣
      clearingProduct a * clearingProduct (D-a) := by
    simpa [f, e, lo, hi, clearingProduct, prod_product] using result
  exact part.trans (by simpa [Nat.add_sub_of_le ha] using split_product_dvd a (D-a))

/-- Each denominator contributes a single repunit, independent of the node origin. -/
theorem single_factor_integral {a b : ℕ} (hne : a ≠ b) :
    ∃ m : ℤ, (((10 : ℤ)^(gapSide a b).2-1 : ℤ) : ℝ) *
      (Lagrange.basisDivisor ((10 : ℝ)^a) (10^b)).eval 0 = m := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨(10 : ℤ)^(b-a), ?_⟩
    have hpow : (10 : ℝ)^b = 10^a*10^(b-a) := by rw [← pow_add]; congr 1; omega
    have hh : (10 : ℝ)^a < 10^b := pow_lt_pow_right₀ (by norm_num) h
    simp [gapSide, Nat.not_lt_of_ge h.le, Lagrange.basisDivisor]
    field_simp [ne_of_lt hh, sub_ne_zero.mpr (ne_of_lt hh)]
    rw [hpow]
    ring
  · refine ⟨-1, ?_⟩
    have hpow : (10 : ℝ)^a = 10^b*10^(a-b) := by rw [← pow_add]; congr 1; omega
    have hh : (10 : ℝ)^b < 10^a := pow_lt_pow_right₀ (by norm_num) h
    simp [gapSide, h, Lagrange.basisDivisor]
    field_simp [sub_ne_zero.mpr (ne_of_gt hh)]
    rw [hpow]
    ring

/-- The same integer clears the evaluated basis for every node set. -/
theorem cleared_basis_integral (s : Finset ℕ) {a D : ℕ} (ha : a ∈ s)
    (hs : ∀ b ∈ s, b ≤ D) : ∃ w : ℤ,
    (clearingProduct D : ℝ) * (Lagrange.basis s (fun b => (10 : ℝ)^b) a).eval 0 = w := by
  classical
  let f := fun b => (Lagrange.basisDivisor ((10 : ℝ)^a) (10^b)).eval 0
  let d := fun b => (10 : ℤ)^(gapSide a b).2-1
  have single (b : ℕ) : b ∈ s.erase a → ∃ m : ℤ, (d b : ℝ) * f b = m :=
    fun hb => single_factor_integral (mem_erase.mp hb).1.symm
  let m (b : ℕ) : ℤ := if hb : b ∈ s.erase a then (single b hb).choose else 0
  obtain ⟨z,hz⟩ := gap_denominator_dvd s (hs a ha) hs
  refine ⟨z * ∏ b ∈ s.erase a, m b, ?_⟩
  rw [hz, Lagrange.basis, Polynomial.eval_prod]
  push_cast
  change ((∏ b ∈ s.erase a, ((10 : ℝ)^(gapSide a b).2-1)) * z) * (∏ b ∈ s.erase a, f b) = _
  rw [mul_comm _ (z : ℝ), mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro b hb
  rw [show m b = (single b hb).choose from dif_pos hb]
  simpa [d] using (single b hb).choose_spec

/-- Evaluation of the interpolant at zero on genuine geometric nodes. -/
theorem interpolate_zero (s : Finset ℕ) (p : ℝ[X]) (hp : p.degree < s.card) :
    p.eval 0 = ∑ a ∈ s, p.eval ((10 : ℝ)^a) *
      (Lagrange.basis s (fun b => (10 : ℝ)^b) a).eval 0 := by
  have hinj : Set.InjOn (fun b : ℕ => (10 : ℝ)^b) (↑s : Set ℕ) :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 10)).injective.injOn
  have h := congrArg (Polynomial.eval (0 : ℝ)) (Lagrange.eq_interpolate hinj hp)
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finset_sum] using h

/-- Integral weights turn simultaneous returns into one integer approximation. -/
theorem weighted_integer_return (s : Finset ℕ) (w n : ℕ → ℤ) (v : ℕ → ℝ)
    (x y ε : ℝ) (hy : y = ∑ a ∈ s, (w a : ℝ)*v a)
    (h : ∀ a ∈ s, |x * v a - n a| ≤ ε) :
    ∃ z : ℤ, |x*y-z| ≤ (∑ a ∈ s, |(w a : ℝ)|)*ε := by
  refine ⟨∑ a ∈ s, w a * n a, ?_⟩
  push_cast
  rw [hy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ s, |x*((w a : ℝ)*v a) - w a*n a| := abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ s, |(w a : ℝ)| * |x*v a - n a| := by
      apply sum_congr rfl
      intro a _
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ ∑ a ∈ s, |(w a : ℝ)| * ε :=
      sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

/-- Transfer a polynomial return at all selected geometric nodes to a single
integer return for its constant coefficient, with the actual interpolation cost. -/
theorem cleared_polynomial_return (s : Finset ℕ) {D : ℕ} (hs : ∀ a ∈ s, a ≤ D)
    (p : ℝ[X]) (hp : p.degree < s.card) (n : ℕ → ℤ) (x ε : ℝ)
    (h : ∀ a ∈ s, |x*p.eval ((10 : ℝ)^a) - n a| ≤ ε) :
    ∃ z : ℤ, |x*((clearingProduct D : ℝ)*p.eval 0)-z| ≤
      (∑ a ∈ s, |(clearingProduct D : ℝ) *
        (Lagrange.basis s (fun b => (10 : ℝ)^b) a).eval 0|) * ε := by
  classical
  let w (a : ℕ) : ℤ := if ha : a ∈ s then (cleared_basis_integral s ha hs).choose else 0
  have hw (a : ℕ) (ha : a ∈ s) : (w a : ℝ) = (clearingProduct D : ℝ) *
      (Lagrange.basis s (fun b => (10 : ℝ)^b) a).eval 0 := by
    rw [show w a = (cleared_basis_integral s ha hs).choose from dif_pos ha]
    exact (cleared_basis_integral s ha hs).choose_spec.symm
  have hy : (clearingProduct D : ℝ) * p.eval 0 =
      ∑ a ∈ s, (w a : ℝ)*p.eval ((10 : ℝ)^a) := by
    rw [interpolate_zero s p hp, Finset.mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [hw a ha]
    ring
  obtain ⟨z,hz⟩ := weighted_integer_return s w n (fun a => p.eval ((10 : ℝ)^a))
    x _ ε hy h
  refine ⟨z, ?_⟩
  convert hz using 2
  apply sum_congr rfl
  intro a ha
  rw [hw a ha]

/-- At the rightmost node, all repunit factors have numerator -1. -/
theorem full_right_weight (D : ℕ) : (clearingProduct D : ℝ) *
    (Lagrange.basis (range (D+1)) (fun b => (10 : ℝ)^b) D).eval 0 = (-1 : ℝ)^D := by
  have img : (range D).image (fun b => D-b) = Icc 1 D := by
    ext v
    constructor
    · intro hv
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
      have hb' := mem_range.mp hb
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hv
      obtain ⟨h1,h2⟩ := mem_Icc.mp hv
      exact mem_image.mpr ⟨D-v, mem_range.mpr (by omega), by omega⟩
  have inj : Set.InjOn (fun b => D-b) ↑(range D) := by
    intro b hb c hc he
    have hb' := mem_range.mp hb
    have hc' := mem_range.mp hc
    dsimp at he
    omega
  have heq : (clearingProduct D : ℝ) = ∏ b ∈ range D, ((10 : ℝ)^(D-b)-1) := by
    unfold clearingProduct
    push_cast
    rw [← img, prod_image inj]
  rw [heq, Lagrange.basis, range_succ, erase_insert (show D ∉ range D by simp),
    Polynomial.eval_prod, ← prod_mul_distrib]
  calc
    _ = ∏ _b ∈ range D, (-1 : ℝ) := by
      apply prod_congr rfl
      intro b hb
      have h := mem_range.mp hb
      have hp : (10 : ℝ)^D = 10^b*10^(D-b) := by rw [← pow_add]; congr 1; omega
      have hh : (10 : ℝ)^b < 10^D := pow_lt_pow_right₀ (by norm_num) h
      simp [Lagrange.basisDivisor]
      field_simp [sub_ne_zero.mpr (ne_of_gt hh)]
      rw [hp]
      ring
    _ = _ := by simp

/-- Every integer clearing all the weights must be divisible by our multiplier:
the full rightmost node alone already attains its exact denominator. -/
theorem minimal_clearing_product {D : ℕ} {W : ℤ}
    (h : ∃ z : ℤ, (W : ℝ) *
      (Lagrange.basis (range (D+1)) (fun b => (10 : ℝ)^b) D).eval 0 = z) :
    clearingProduct D ∣ W := by
  obtain ⟨z,hz⟩ := h
  refine ⟨(-1 : ℤ)^D * z, ?_⟩
  have ht := full_right_weight D
  have hp : (-1 : ℝ)^D * (-1)^D = 1 := by rw [← mul_pow]; norm_num
  have hw : (W : ℝ) = (clearingProduct D : ℝ) * ((-1 : ℝ)^D * z) := by
    rw [← hz]
    calc
      _ = (W : ℝ) * ((-1 : ℝ)^D * (-1)^D) := by rw [hp, mul_one]
      _ = _ := by nth_rw 2 [← ht]; ring
  exact_mod_cast hw

/-- Overlapping decimal return intervals have the same transported integer. -/
theorem overlapping_return_integers {x ε ε' : ℝ} {a b : ℤ} (s : ℕ)
    (h₁ : |(10 : ℝ)^s*x-a| ≤ ε') (h₂ : |x-b| ≤ ε)
    (hshort : ε' + (10 : ℝ)^s*ε < 1) : a = (10 : ℤ)^s*b := by
  have heq : (a : ℝ) - (10 : ℝ)^s*b =
      (10 : ℝ)^s*(x-b) - ((10 : ℝ)^s*x-a) := by ring
  have habs : |(a : ℝ) - (10 : ℝ)^s*b| < 1 := by
    rw [heq]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 10^s by positivity)]
    have hm := mul_le_mul_of_nonneg_left h₂ (show (0 : ℝ) ≤ 10^s by positivity)
    linarith
  have hi : |a - (10 : ℤ)^s*b| < 1 := by exact_mod_cast habs
  obtain ⟨hl,hu⟩ := abs_lt.mp hi
  omega

/-- Restoring the q-repunit recovers the physical two-term denominator. -/
theorem restore_repunit (q h : ℕ) :
    ((10 : ℤ)^q-1) * (∑ i ∈ range h, ((10 : ℤ)^q)^i) = 10^(h*q)-1 := by
  rw [mul_geom_sum, ← pow_mul, Nat.mul_comm]

/-- A combination of the two restored denominators leaves only the stride gap. -/
theorem two_stride_elimination {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) (h : ℕ) :
    (10 : ℤ)^(h*(q₂-q₁))*(10^(h*q₁)-1)-(10^(h*q₂)-1) = 1-10^(h*(q₂-q₁)) := by
  have hp : (10 : ℤ)^(h*(q₂-q₁))*10^(h*q₁) = 10^(h*q₂) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hq]
  linear_combination hp

/-- The combined integer is the difference of the actual witnesses.
The approximation cost depends on the stride gap. -/
theorem two_stride_return {q₁ q₂ h : ℕ} (hq : q₁ ≤ q₂)
    {x ε₁ ε₂ : ℝ} {n₁ n₂ : ℤ}
    (h₁ : |((10 : ℝ)^(h*q₁)-1)*x-n₁| ≤ ε₁)
    (h₂ : |((10 : ℝ)^(h*q₂)-1)*x-n₂| ≤ ε₂) :
    |((10 : ℝ)^(h*(q₂-q₁))-1)*x-((n₂-(10 : ℤ)^(h*(q₂-q₁))*n₁ : ℤ) : ℝ)| ≤
      (10 : ℝ)^(h*(q₂-q₁))*ε₁+ε₂ := by
  let A : ℝ := 10^(h*(q₂-q₁))
  let D₁ : ℝ := 10^(h*q₁)-1
  let D₂ : ℝ := 10^(h*q₂)-1
  have heq : A*D₁-D₂ = 1-A := by
    dsimp [A,D₁,D₂]
    exact_mod_cast two_stride_elimination hq h
  push_cast
  change |(A-1)*x-((n₂ : ℝ)-A*n₁)| ≤ A*ε₁+ε₂
  have hid : (A-1)*x-((n₂ : ℝ)-A*n₁) = (D₂*x-n₂)-A*(D₁*x-n₁) := by
    linear_combination x * heq
  rw [hid]
  apply le_trans (abs_sub _ _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  rw [abs_mul, abs_of_nonneg hA]
  have bound := mul_le_mul_of_nonneg_left h₁ hA
  change A*|D₁*x-n₁| ≤ _ at bound
  change |D₂*x-n₂| ≤ ε₂ at h₂
  linarith

end DecimalBlocks.PrimeWindowPeeledInterpolation
