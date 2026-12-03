import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowPrivateUnitOrder

/-- If a nonzero relation is too large to fit in the difference box, all
monomials in the original exponent box are distinct after reduction. -/
theorem independent_box {K : Type*} [CommGroup K] (g u : K) (A B : ℕ)
    (short : ∀ a b : ℤ, |a| ≤ (A:ℤ) → |b| ≤ (B:ℤ) →
      g^a * u^b = 1 → a = 0 ∧ b = 0) :
    Function.Injective (fun v : Fin (A+1) × Fin (B+1) =>
      g^(v.1.val:ℤ) * u^(v.2.val:ℤ)) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ eq
  have h₁ := i.isLt
  have h₂ := i'.isLt
  have h₃ := j.isLt
  have h₄ := j'.isLt
  have ha : |(i.val:ℤ)-i'.val| ≤ A := abs_le.mpr ⟨by omega,by omega⟩
  have hb : |(j.val:ℤ)-j'.val| ≤ B := abs_le.mpr ⟨by omega,by omega⟩
  have rel : g^((i.val:ℤ)-i'.val)*u^((j.val:ℤ)-j'.val)=1 := by
    calc
      _ = (g^(i.val:ℤ)*u^(j.val:ℤ))/(g^(i'.val:ℤ)*u^(j'.val:ℤ)) := by
        simp only [zpow_sub, div_eq_mul_inv, mul_inv_rev]
        ac_rfl
      _ = 1 := div_eq_one.mpr eq
  obtain ⟨ea,eb⟩ := short _ _ ha hb rel
  have fa : i=i' := Fin.ext (by omega)
  have fb : j=j' := Fin.ext (by omega)
  simp [fa,fb]

theorem cardinal_of_box {K : Type*} [CommGroup K] [Fintype K] (g u : K) (A B : ℕ)
    (short : ∀ a b : ℤ, |a| ≤ (A:ℤ) → |b| ≤ (B:ℤ) →
      g^a * u^b = 1 → a = 0 ∧ b = 0) : (A+1)*(B+1) ≤ Fintype.card K := by
  simpa using Fintype.card_le_of_injective _ (independent_box g u A B short)

/-- The coefficient identities hold in the original ring, before any reduction. -/
theorem private_coordinates {K : Type*} [CommRing K] {s : K} (hs : s^2=2)
    (p Q u v : K) :
    Q*(u+v*s)-(Q*u-p*v)=v*(p+Q*s) ∧
    p*(u+v*s)-(p*u-2*Q*v)=v*s*(p+Q*s) := by
  constructor
  · ring
  · linear_combination -v*Q*hs

/-- The signed norm of a cleared rational relation. The conjugate of the
unit power has product one with the original unit power. -/
theorem rational_norm {K : Type*} [CommRing K] {t t' : K} (ht : t*t'=1)
    (x y : K) : (y*t-x)*(y*t'-x) = x^2+y^2-x*y*(t+t') := by
  linear_combination y^2*ht

/-- Either the product squared, or the product times the larger embedding,
accounts for a definite fraction of the prime norm. -/
theorem product_alternative {L W T : ℝ} (hW : 1 ≤ W)
    (norm : L ≤ W^2+1+2*W*T) : L ≤ 4*W^2 ∨ L ≤ 4*W*T := by
  by_contra! h
  nlinarith [mul_nonneg (by linarith : 0 ≤ W-1) (by linarith : 0 ≤ W+1)]

/-- Over an odd private residue field a square comparison at twice the
balanced exponent reduces to two comparisons at the original exponent. -/
theorem doubled_square {K : Type*} [Field K] (t x y : K) :
    t^2*y^2=x^2 ↔ t*y=x ∨ t*y= -x := by
  rw [←mul_pow, sq_eq_sq_iff_eq_or_eq_neg]

/-- A norm-one element taking a self-inverse rational value at one root
takes that same value at the other root. -/
theorem conjugate_self_inverse {K : Type*} [Field K] {a b r s : K}
    (hr : r^2=2) (hn : a^2-2*b^2=1) (hs : s^2=1) (h : a+b*r=s) : a-b*r=s := by
  have prod : (a+b*r)*(a-b*r)=1 := by linear_combination hn-b^2*hr
  rw [h] at prod
  have nz : s ≠ 0 := by intro h₀; simp [h₀] at hs
  apply mul_left_cancel₀ nz
  exact prod.trans (by simpa [pow_two] using hs.symm)

theorem norm_square_dvd {ℓ a b : ℤ} (ha : ℓ ∣ a) (hb : ℓ ∣ b) :
    ℓ^2 ∣ a^2-2*b^2 := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x^2-2*y^2, by ring⟩

/-- A nonzero integer of bounded height can pay for only finitely many
distinct private prime factors, each of prescribed minimum logarithmic size. -/
theorem private_prime_budget (D : ℕ) (hD : D ≠ 0) (S : Finset ℕ) (h : ℝ)
    (sub : S ⊆ D.primeFactors) (large : ∀ p ∈ S, h ≤ Real.log p) :
    (S.card : ℝ)*h ≤ Real.log D := by
  rw [Real.log_nat_eq_sum_factorization]
  change (S.card : ℝ)*h ≤ ∑ p ∈ D.primeFactors, (D.factorization p : ℝ)*Real.log p
  calc
    _ = ∑ _p ∈ S, h := by simp
    _ ≤ ∑ p ∈ S, Real.log p := Finset.sum_le_sum large
    _ ≤ ∑ p ∈ D.primeFactors, Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      have exp : 1 ≤ (D.factorization p : ℝ) := by
        exact_mod_cast prime.factorization_pos_of_dvd hD (Nat.dvd_of_mem_primeFactors hp)
      exact le_mul_of_one_le_left (Real.log_nonneg (by exact_mod_cast prime.one_le)) exp

/-- Bucket actual rows by their positive balanced exponent and their private
order. A budget of C*b distinct rows at each (m,b) gives C*U*K² overall. -/
theorem balanced_order_row_count {ι : Type*} (rows : Finset ι) (tag : ι → ℕ × ℕ)
    (U K C : ℕ)
    (range_m : ∀ x ∈ rows, (tag x).1 ∈ Finset.Icc 1 U)
    (range_b : ∀ x ∈ rows, (tag x).2 ∈ Finset.Icc 1 K)
    (budget : ∀ m ∈ Finset.Icc 1 U, ∀ b ∈ Finset.Icc 1 K,
       (rows.filter (fun x => tag x = (m,b))).card ≤ C*b) :
    rows.card ≤ C*U*K^2 := by
  let cells := (Finset.Icc 1 U) ×ˢ (Finset.Icc 1 K)
  have covers : rows.toSet.MapsTo tag cells :=
    fun x hx => Finset.mem_product.mpr ⟨range_m x hx, range_b x hx⟩
  calc
    rows.card = ∑ v ∈ cells, (rows.filter (fun x => tag x = v)).card :=
      Finset.card_eq_sum_card_fiberwise covers
    _ ≤ ∑ _v ∈ cells, C*K := by
      apply Finset.sum_le_sum
      rintro ⟨m,b⟩ hv
      obtain ⟨hm,hb⟩ := Finset.mem_product.mp hv
      exact (budget m hm b hb).trans (Nat.mul_le_mul_left C (Finset.mem_Icc.mp hb).2)
    _ = C*U*K^2 := by simp [cells, Nat.card_Icc]; ring

end DecimalBlocks.PrimeWindowPrivateUnitOrder
