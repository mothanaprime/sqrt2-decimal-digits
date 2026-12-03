import Mathlib.Data.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowEndpointSymbols

/-- Product identity used to rule out both private rational primes as factors. -/
theorem signed_cross_product {R : Type*} [CommRing R] (p q u v : R) :
    (u*q-p*v)*(u*q+p*v) = (u^2-2*v^2)*q^2-(p^2-2*q^2)*v^2 := by ring

/-- Evaluate both generators at the chosen split root. -/
theorem cross_at_private_root {R : Type*} [CommRing R] {p q root : R}
    (hr : p+q*root=0) (u v : R) :
    q*(u+v*root)=u*q-p*v ∧ q*(u-v*root)=u*q+p*v := by
  constructor
  · linear_combination v * hr
  · linear_combination -(v * hr)

/-- Signed discriminants congruent to 1 modulo 4 take the sign out of
quadratic reciprocity, including odd composite test denominators. -/
theorem signed_jacobi_reciprocity {l h : ℕ} {F : ℤ} (hh : Odd h)
    (hF : (F = (l:ℤ) ∧ l%4=1) ∨ (F = -(l:ℤ) ∧ l%4=3)) :
    jacobiSym (h:ℤ) l = jacobiSym F h := by
  rcases hF with ⟨rfl,hl⟩ | ⟨rfl,hl⟩
  · exact jacobiSym.quadratic_reciprocity_one_mod_four' hh hl
  · rw [jacobiSym.neg _ hh]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hh) with h1 | h3
    · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul]
      exact jacobiSym.quadratic_reciprocity_one_mod_four h1 (Nat.odd_iff.mpr (by omega))
    · rw [ZMod.χ₄_nat_three_mod_four h3, neg_one_mul]
      exact jacobiSym.quadratic_reciprocity_three_mod_four h3 hl

/-- Equality of the two private characters at an odd positive determinant
divisor, after removing the common denominator. -/
theorem private_jacobi_agreement {a b h : ℕ} {F G u v : ℤ} (hh : Odd h)
    (ha : (F=(a:ℤ) ∧ a%4=1) ∨ (F=-(a:ℤ) ∧ a%4=3))
    (hb : (G=(b:ℤ) ∧ b%4=1) ∨ (G=-(b:ℤ) ∧ b%4=3))
    (hu : u.gcd h=1) (hv : v.gcd h=1)
    (hs : (F*v^2) % h = (G*u^2) % h) : jacobiSym (h:ℤ) a = jacobiSym (h:ℤ) b := by
  rw [signed_jacobi_reciprocity hh ha, signed_jacobi_reciprocity hh hb]
  have he := jacobiSym.mod_left' hs
  simpa only [jacobiSym.mul_left, jacobiSym.sq_one' hu, jacobiSym.sq_one' hv, mul_one] using he

/-- The antisymmetric sign comes only from reversing the determinant. -/
theorem oriented_jacobi_product {a b h : ℕ} (hb : (h:ℤ).gcd b=1)
    (he : jacobiSym (h:ℤ) a = jacobiSym (h:ℤ) b) :
    jacobiSym (h:ℤ) a * jacobiSym (-(h:ℤ)) b = jacobiSym (-1) b := by
  rw [he, neg_eq_neg_one_mul, jacobiSym.mul_left]
  calc
    _ = jacobiSym (-1) b * (jacobiSym (h:ℤ) b)^2 := by ring
    _ = _ := by rw [jacobiSym.sq_one hb, mul_one]

/-- A tournament on vertices with at most T outward witnesses has size at most 2T+1. -/
theorem low_witness_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℤ) (T : ℤ) (hT : 0 ≤ T)
    (hp : ∀ i j, A i j + A j i = 1 - (if i = j then 1 else 0))
    (hr : ∀ i, ∑ j, A i j ≤ T) : (Fintype.card ι : ℤ) ≤ 2*T+1 := by
  have hw : (∑ i, ∑ j, A j i) = ∑ i, ∑ j, A i j := Finset.sum_comm
  have hsum : 2*(∑ i, ∑ j, A i j) =
      (Fintype.card ι : ℤ)*((Fintype.card ι : ℤ)-1) := by
    calc
      _ = (∑ i, ∑ j, A i j) + (∑ i, ∑ j, A j i) := by rw [hw, two_mul]
      _ = ∑ i, ∑ j, (A i j + A j i) := by simp only [Finset.sum_add_distrib]
      _ = _ := by simp_rw [hp, Finset.sum_sub_distrib]; simp; ring
  have hbound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  simp at hbound
  by_cases h : Fintype.card ι = 0
  · simp [h]; omega
  · have hpos : (0:ℤ) < Fintype.card ι := by exact_mod_cast Nat.pos_of_ne_zero h
    rcases le_or_gt (Fintype.card ι : ℤ) (2*T+1) with hx | hx
    · exact hx
    · have hm := mul_lt_mul_of_pos_left hx hpos
      nlinarith

private theorem matrix_rank_sum_le {ι K : Type*} [Fintype ι] [Field K]
    (A B : Matrix ι ι K) : (A+B).rank ≤ A.rank+B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_sup.mpr ⟨_, ⟨x,rfl⟩, _, ⟨x,rfl⟩, rfl⟩

/-- Any binary filling of the tournament diagonal has rank at least (v-1)/2. -/
theorem binary_tournament_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι (ZMod 2)) (hp : ∀ i j, i ≠ j → B i j + B j i = 1) :
    Fintype.card ι ≤ 2 * B.rank + 1 := by
  let J : Matrix ι ι (ZMod 2) := fun _ _ => 1
  let U : Matrix ι Unit (ZMod 2) := fun _ _ => 1
  let V : Matrix Unit ι (ZMod 2) := fun _ _ => 1
  have hj : U*V = J := by ext i j; simp [Matrix.mul_apply, U, V, J]
  have hrj : J.rank ≤ 1 := by
    rw [← hj]
    exact (Matrix.rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)
  have hb : B + B.transpose + J = 1 := by
    ext i j
    by_cases hij : i=j
    · subst j
      have hzero : B i i + B i i = 0 := by
        rw [← two_mul, (show (2 : ZMod 2) = 0 by decide), zero_mul]
      simp [Matrix.add_apply, Matrix.transpose_apply, J, hzero]
    · simp [Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply, J, hij, hp i j hij]
      decide
  have ha := matrix_rank_sum_le (B+B.transpose) J
  have hc := matrix_rank_sum_le B B.transpose
  rw [hb, Matrix.rank_one] at ha
  rw [Matrix.rank_transpose] at hc
  omega

/-- Common square-class templates on all other private fields.  The matrix
of evaluations times the matrix of exponent choices fills its own diagonal. -/
theorem template_card {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (values : Matrix ι (Fin s) (ZMod 2)) (choices : Matrix (Fin s) ι (ZMod 2))
    (hp : ∀ i j, i ≠ j →
      (values * choices) i j + (values * choices) j i = 1) :
    Fintype.card ι ≤ 2*s+1 := by
  have hb := binary_tournament_rank (values*choices) hp
  have hr := Matrix.rank_mul_le_left values choices
  have hs : values.rank ≤ s := by simpa using values.rank_le_card_width
  omega

/-- Inside a wide exponent cell, every observed error is close to a
full subinterval which survives movement of both boundaries by C*v. -/
theorem subwindow_near_observed_error (a b h C v : ℝ) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hab : (2*C+1)*v ≤ b-a) (hh : a ≤ h ∧ h ≤ b) :
    ∃ x, a+C*v ≤ x ∧ x+v ≤ b-C*v ∧ |x-h| ≤ (C+1)*v := by
  have hCv : 0 ≤ C*v := mul_nonneg hC hv
  rcases le_or_gt h (a+C*v) with hleft | hleft
  · refine ⟨a+C*v, le_rfl, by linarith, abs_le.mpr ⟨by linarith, by linarith [hh.1]⟩⟩
  · rcases le_or_gt h (b-(C+1)*v) with hmid | hright
    · refine ⟨h, hleft.le, by linarith, ?_⟩
      rw [sub_self, abs_zero]
      linarith
    · refine ⟨b-(C+1)*v, by linarith, by linarith, ?_⟩
      exact abs_le.mpr ⟨by linarith [hh.2], by linarith⟩

end DecimalBlocks.PrimeWindowEndpointSymbols
