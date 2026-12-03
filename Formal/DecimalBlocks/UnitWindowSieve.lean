import DecimalBlocks.PrivatePrimeGraphs
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.Polynomial.Roots

namespace DecimalBlocks.UnitWindowSieve

open Finset

/-- Two exponents producing one given scalar class on a prime-power layer
coincide modulo the order in the projective quotient. -/
theorem same_layer_residue {G : Type*} [Group G] (u c : G) {m n : ℕ}
    (hm : u^m = c) (hn : u^n = c) : Nat.ModEq (orderOf u) m n :=
  pow_eq_pow_iff_modEq.mp (hm.trans hn.symm)

/-- All distinct positive prime-power layers of a fixed rank fit inside the
factorization of one nonzero Pell coefficient. -/
theorem coefficient_log_budget (n : ℕ) (hn : n ≠ 0) (levels : ℕ → Finset ℕ)
    (dvd : ∀ p ∈ n.primeFactors, ∀ j ∈ levels p, 0 < j ∧ p^j ∣ n) :
    ∑ p ∈ n.primeFactors, ((levels p).card : ℝ)*Real.log p ≤ Real.log n := by
  rw [Real.log_nat_eq_sum_factorization]
  change _ ≤ ∑ p ∈ n.primeFactors, (n.factorization p : ℝ)*Real.log p
  apply sum_le_sum
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have subs : levels p ⊆ Icc 1 (n.factorization p) := by
    intro j hj
    obtain ⟨pos,fac⟩ := dvd p hp j hj
    exact mem_Icc.mpr ⟨pos,(prime.pow_dvd_iff_le_factorization hn).mp fac⟩
  have card : (levels p).card ≤ n.factorization p := by simpa using card_le_card subs
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card)
    (Real.log_nonneg (by exact_mod_cast prime.one_le))

/-- Low ranks share one Pell coefficient per rank, even when the layers come
from different relatively prime repunits. High ranks cost total weight / R. -/
theorem rank_weight_bound {I : Type*} (s : Finset I) (h : I → ℕ) (w : I → ℝ)
    (R : ℕ) (C : ℝ) (hr : 0 < R) (hh : ∀ j ∈ s, 0 < h j)
    (hw : ∀ j ∈ s, 0 ≤ w j)
    (budget : ∀ t ∈ Icc 1 R, (∑ j ∈ s.filter (fun j => h j=t), w j) ≤ C*t) :
    ∑ j ∈ s, w j/h j ≤ R*C + (∑ j ∈ s, w j)/R := by
  classical
  let small := fun j => h j ∈ Icc 1 R
  have hlow (t : ℕ) (ht : t ∈ Icc 1 R) :
      (∑ j ∈ s.filter (fun j => h j=t), w j/h j) ≤ C := by
    have pos : 0 < (t:ℝ) := by exact_mod_cast (mem_Icc.mp ht).1
    calc
      _ = ∑ j ∈ s.filter (fun j => h j=t), w j/t := by
        apply sum_congr rfl
        intro j hj
        rw [(mem_filter.mp hj).2]
      _ ≤ C := by rw [←sum_div,div_le_iff₀ pos]; exact budget t ht
  have low : (∑ j ∈ s.filter small, w j/h j) ≤ R*C := by
    calc
      _ = ∑ t ∈ Icc 1 R, ∑ j ∈ s.filter (fun j => h j=t), w j/h j := by
        symm
        exact sum_fiberwise_eq_sum_filter s (Icc 1 R) h _
      _ ≤ ∑ _t ∈ Icc 1 R, C := sum_le_sum hlow
      _ = _ := by simp
  have r : (0:ℝ) < R := by exact_mod_cast hr
  have high : (∑ j ∈ s.filter (fun j => ¬small j), w j/h j) ≤ (∑ j ∈ s, w j)/R := by
    calc
      _ ≤ ∑ j ∈ s.filter (fun j => ¬small j), w j/R := by
        apply sum_le_sum
        intro j hj
        obtain ⟨js, hj⟩ := mem_filter.mp hj
        have hyp : ¬(1 ≤ h j ∧ h j ≤ R) := by simpa [small] using hj
        have ord : R ≤ h j := by have := hh j js; omega
        exact div_le_div_of_nonneg_left (hw j js) r (by exact_mod_cast ord)
      _ ≤ ∑ j ∈ s, w j/R := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun j js _ => div_nonneg (hw j js) r.le)
      _ = _ := (sum_div _ _ _).symm
  rw [←sum_filter_add_sum_filter_not s small]
  exact add_le_add low high

/-- The weighted intersection estimate permits an unrelated list of local
targets for each layer. A separate list may be used on every time block. -/
theorem layer_incidence {I J : Type*} (layers : Finset I) (rows : Finset J)
    (wt : I → ℝ) (rank : I → ℕ) (hit : I → J → Prop)
    [DecidableRel hit] (b C L thresh : ℝ) (hw : ∀ j ∈ layers, 0 ≤ wt j)
    (each : ∀ x ∈ rows, thresh ≤ ∑ j ∈ layers, if hit j x then wt j else 0)
    (per : ∀ j ∈ layers, ((rows.filter (hit j)).card : ℝ) ≤ C*L*(1+b/rank j)) :
    rows.card*thresh ≤ C*L*((∑ j ∈ layers, wt j) + b*∑ j ∈ layers, wt j/rank j) := by
  classical
  calc
    _ = ∑ _x ∈ rows, thresh := by simp
    _ ≤ ∑ x ∈ rows, ∑ j ∈ layers, if hit j x then wt j else 0 := sum_le_sum each
    _ = ∑ j ∈ layers, ((rows.filter (hit j)).card : ℝ)*wt j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [←sum_boole (α:=ℝ),sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases h : hit j x <;> simp [h]
    _ ≤ ∑ j ∈ layers, C*L*(1+b/rank j)*wt j :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (per j hj) (hw j hj)
    _ = _ := by
      rw [mul_add]
      simp only [mul_sum]
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring

/-- A common full conductor divides the cross determinant. Its expression in
the two archimedean embeddings retains only the *difference* of unit exponents. -/
theorem conductor_cross {f p q y z : ℤ} :
    f ∣ p*(f*z)-q*(f*y) := ⟨p*z-q*y, by ring⟩

theorem embedding_cross (s p q y z : ℝ) :
    (p-s*y)*(q+s*z) - (p+s*y)*(q-s*z) = 2*s*(p*z-q*y) := by ring

/-- Distinct rational prime norms force a nonzero determinant for the full
conductor points. This includes both signs of the norms. -/
theorem prime_determinant_bound (f p q y z : ℤ) {P Q : ℕ} (hP : P.Prime)
    (hQ : Q.Prime) (hne : P ≠ Q)
    (hp : (p^2-2*(f*y)^2).natAbs = P) (hq : (q^2-2*(f*z)^2).natAbs = Q) :
    f.natAbs ≤ (p*(f*z)-q*(f*y)).natAbs := by
  apply Nat.le_of_dvd _ (Int.natAbs_dvd_natAbs.mpr conductor_cross)
  apply Nat.pos_of_ne_zero
  rw [Int.natAbs_ne_zero]
  intro zero
  have eq : (p^2-2*(f*y)^2)*(q^2-2*(f*z)^2) = (p*q-2*(f*y)*(f*z))^2 := by
    linear_combination -2*(p*(f*z)-q*(f*y))*zero
  have absEq := congrArg Int.natAbs eq
  rw [Int.natAbs_mul,Int.natAbs_pow,hp,hq] at absEq
  have dvd : P ∣ (p*q-2*(f*y)*(f*z)).natAbs^2 := absEq ▸ dvd_mul_right P Q
  obtain ⟨v,hv⟩ := hP.dvd_of_dvd_pow dvd
  rw [hv] at absEq
  have eq' : Q = P*(v^2) := Nat.eq_of_mul_eq_mul_left hP.pos
    (by calc P*Q = (P*v)^2 := absEq
             _ = P*(P*(v^2)) := by ring)
  exact hne ((Nat.prime_dvd_prime_iff_eq hP hQ).mp ⟨v^2,eq'⟩)

/-- One collection of strides, selected by the first reciprocal-rank moment,
controls all determinant-method moments simultaneously. -/
theorem reciprocal_moment {I : Type*} (s : Finset I) (w x : I → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hw : ∀ j ∈ s, 0 ≤ w j)
    (sumw : ∑ j ∈ s, w j = 1) (hx : ∀ j ∈ s, 0 ≤ x j) :
    (∑ j ∈ s, w j*(x j)^u) ≤ (∑ j ∈ s, w j*x j)^u := by
  simpa only [smul_eq_mul] using (Real.concaveOn_rpow hu hu').le_map_sum hw sumw hx

/-- A nonconstant rational projection of the polynomial graph has at most
its degree many points over each admissible integer ordinate. -/
theorem polynomial_fibers (f : Polynomial ℚ) (s vals : Finset ℚ)
    (nonconst : ∀ z ∈ vals, f ≠ Polynomial.C z)
    (covers : ∀ i ∈ s, f.eval i ∈ vals) : s.card ≤ vals.card * f.natDegree := by
  classical
  rw [card_eq_sum_card_fiberwise covers]
  calc
    _ ≤ ∑ _z ∈ vals, f.natDegree := by
      apply sum_le_sum
      intro z hz
      let t := s.filter (fun i => f.eval i=z)
      change t.card ≤ _
      have small : t.card ≤ (f-Polynomial.C z).natDegree := by
        by_contra! many
        apply nonconst z hz
        apply sub_eq_zero.mp
        apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ t _ many
        intro i hi
        simp [Polynomial.eval_sub, (mem_filter.mp hi).2]
      exact small.trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))
    _ = _ := by simp

end DecimalBlocks.UnitWindowSieve
