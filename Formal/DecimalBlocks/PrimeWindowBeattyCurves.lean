import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Integer layers and intersections with an implicit curve after an invertible
affine change of coordinates.  In the new coordinates the outer polynomial
variable is the time and the coefficient variable is the layer. -/
namespace DecimalBlocks.PrimeWindowBeattyCurves

open Polynomial Finset
open scoped BigOperators

/-- A rational approximation to the slope controls the offset of the integer
layer from its block centre; the intercept can be arbitrarily large. -/
theorem layer_radius {slope C A D T n m b L : ℝ} (hD : 0 ≤ D) (hn : 0 ≤ n) (hnL : n ≤ L)
    (hC : |m - (slope*n+b)| ≤ C) (hA : |D*slope-T| ≤ A) :
    |D*m-T*n-D*b| ≤ D*C+A*L := by
  have hA0 := le_trans (abs_nonneg _) hA
  calc
    |D*m-T*n-D*b| = |D*(m-(slope*n+b))+(D*slope-T)*n| := by ring_nf
    _ ≤ |D*(m-(slope*n+b))|+|(D*slope-T)*n| := abs_add_le _ _
    _ ≤ D*C + A*L := by
      rw [abs_mul, abs_mul, abs_of_nonneg hD, abs_of_nonneg hn]
      exact add_le_add (mul_le_mul_of_nonneg_left hC hD)
        ((mul_le_mul_of_nonneg_right hA hn).trans (mul_le_mul_of_nonneg_left hnL hA0))

/-- Two consecutive convergents give unimodular coordinates. The displayed
identities also hold after reduction in the prime field. -/
theorem pair_projection {R : Type*} [CommRing R] (D T E V n m : R) :
    E*(D*m-T*n)-D*(E*m-V*n)=(D*V-E*T)*n ∧
    V*(D*m-T*n)-T*(E*m-V*n)=(D*V-E*T)*m := by
  constructor <;> ring

theorem pair_projection_injective {R : Type*} [CommRing R] [IsDomain R]
    (D T E V : R) (hd : D*V-E*T ≠ 0) :
    Function.Injective (fun z : R × R => (D*z.2-T*z.1, E*z.2-V*z.1)) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change D*x.2-T*x.1 = D*y.2-T*y.1 at h₁
  change E*x.2-V*x.1 = E*y.2-V*y.1 at h₂
  have hx := pair_projection D T E V x.1 x.2
  have hy := pair_projection D T E V y.1 y.2
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    rw [← hx.1, ← hy.1, h₁, h₂]
  · apply mul_left_cancel₀ hd
    rw [← hx.2, ← hy.2, h₁, h₂]

/-- A sufficiently short range of integer levels has no modular collisions. -/
theorem unique_lift {a b : ℤ} {q : ℕ} (h : |b-a| < (q:ℤ))
    (equiv : (a : ZMod q) = (b : ZMod q)) : a=b := by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b q).mp equiv
  by_contra ne
  have nz : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have bound := Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs _ _).mpr dvd)
  omega

/-- Times on one exact integer level agree modulo the approximant denominator. -/
theorem same_time_residue {D T n n' m m' : ℤ} (hc : IsCoprime D T)
    (h : D*m-T*n = D*m'-T*n') : D ∣ n-n' := by
  apply hc.dvd_of_dvd_mul_left
  exact ⟨m-m', by linear_combination -h⟩

/-- Traversing u lattice steps on a parallel component necessarily spends this
amount of the real strip width, even if the time block is very long. -/
theorem same_level_drift {slope C b n n' m m' u T D : ℝ}
    (h₁ : |m-(slope*n+b)| ≤ C) (h₂ : |m'-(slope*n'+b)| ≤ C)
    (dn : n'-n=u*D) (dm : m'-m=u*T) : |u| * |T-D*slope| ≤ 2*C := by
  have he : u*(T-D*slope) = (m'-(slope*n'+b))-(m-(slope*n+b)) := by
    linear_combination slope*dn-dm
  rw [← abs_mul, he]
  exact (abs_sub _ _).trans ((add_le_add h₂ h₁).trans (by linarith))

/-- An exact level therefore carries at most one time per block of length D. -/
theorem exact_level_card (S : Finset ℕ) (Q D R : ℕ)
    (times : ∀ n ∈ S, n < Q) (same : ∀ n ∈ S, n % D = R) :
    S.card ≤ Q/D+1 := by
  classical
  apply (card_le_card_of_injOn (s := S) (t := range (Q/D+1)) (fun n => n/D) ?_ ?_).trans
    (by simp)
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (times n hn))))
  · intro n hn v hv h
    change n/D = v/D at h
    rw [← Nat.mod_add_div n D, ← Nat.mod_add_div v D, same n hn, same v hv, h]

variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def slice (P : Polynomial (Polynomial K)) (z : K) : Polynomial K :=
  P.map (evalRingHom z)

/-- A whole line in the zero set forces a root of the same nonzero coefficient
across all parallel lines. -/
theorem exceptional_card (P : Polynomial (Polynomial K)) (hP : P ≠ 0) (levels : Finset K) :
    (levels.filter (fun z => slice P z = 0)).card ≤ P.leadingCoeff.natDegree := by
  apply card_le_degree_of_subset_roots
  intro z hz
  have hz' := (mem_filter.mp hz).2
  have h := congrArg (fun f : Polynomial K => f.coeff P.natDegree) hz'
  apply (mem_roots (leadingCoeff_ne_zero.mpr hP)).mpr
  change (P.map (evalRingHom z)).coeff P.natDegree = (0 : Polynomial K).coeff P.natDegree at h
  rw [coeff_map, coeff_zero] at h
  exact h

omit [DecidableEq K] in
/-- Without a line component the distinct time coordinates are ordinary
univariate roots. -/
theorem ordinary_card (P : Polynomial (Polynomial K)) (z : K) (hz : slice P z ≠ 0)
    (S : Finset K) (hit : ∀ x ∈ S, (slice P z).eval x = 0) : S.card ≤ P.natDegree := by
  apply le_trans ?_ (natDegree_map_le (p := P) (f := evalRingHom z))
  apply card_le_degree_of_subset_roots
  intro x hx
  exact (mem_roots hz).mpr (hit x hx)

/-- The curve can depend on this block of times. Rows are unique at each time.
The exceptional-layer bound is charged only to the vanishing specializations. -/
theorem incidence_by_components (P : Polynomial (Polynomial K)) (levels S : Finset K)
    (tag : K → K) (tags : ∀ x ∈ S, tag x ∈ levels)
    (hit : ∀ x ∈ S, (slice P (tag x)).eval x = 0) (B : ℕ)
    (per : ∀ z ∈ levels, slice P z = 0 → (S.filter (fun x => tag x = z)).card ≤ B) :
    S.card ≤ levels.card*P.natDegree + (levels.filter (fun z => slice P z = 0)).card*B := by
  classical
  let exc := levels.filter (fun z => slice P z = 0)
  calc
    S.card = ∑ z ∈ levels, (S.filter (fun x => tag x = z)).card := card_eq_sum_card_fiberwise tags
    _ ≤ ∑ z ∈ levels, (P.natDegree + if slice P z = 0 then B else 0) := by
      apply sum_le_sum
      intro z hz
      by_cases h : slice P z = 0
      · simpa [h] using (Nat.le_add_left B P.natDegree).trans' (per z hz h)
      · simp only [h, if_false, add_zero]
        apply ordinary_card P z h
        intro x hx
        obtain ⟨hx, hxz⟩ := mem_filter.mp hx
        simpa [← hxz] using hit x hx
    _ = levels.card*P.natDegree + exc.card*B := by
      simp [sum_add_distrib, ← sum_filter, exc]


/-- Coefficient specialization bounds the number of parallel line components. -/
theorem incidence (P : Polynomial (Polynomial K)) (hP : P ≠ 0) (levels S : Finset K)
    (tag : K → K) (tags : ∀ x ∈ S, tag x ∈ levels)
    (hit : ∀ x ∈ S, (slice P (tag x)).eval x = 0) (B : ℕ)
    (per : ∀ z ∈ levels, slice P z = 0 → (S.filter (fun x => tag x = z)).card ≤ B) :
    S.card ≤ levels.card*P.natDegree + P.leadingCoeff.natDegree*B := by
  exact (incidence_by_components P levels S tag tags hit B per).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (exceptional_card P hP levels)) _)

end DecimalBlocks.PrimeWindowBeattyCurves
