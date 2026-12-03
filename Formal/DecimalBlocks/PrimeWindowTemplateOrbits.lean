import Mathlib.Tactic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Multiplicity
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace DecimalBlocks.PrimeWindowTemplateOrbits

/-- A small reduced order forces a large gcd of the label and radical order. -/
theorem order_divides_gcd_times {s t a : ℕ} (h : s ∣ Nat.lcm t a) :
    s ∣ s.gcd t * a :=
  dvd_gcd_mul_of_dvd_mul (h.trans (Nat.lcm_dvd_mul t a))

/-- Odd-prime lifting for the base-ten kernel behind the equally spaced grid. -/
theorem repunit_lifting {p s n : ℕ} [Fact p.Prime] (hp : Odd p) (hs : 0 < s)
    (hn : n ≠ 0) (h₁ : p ∣ 10^s - 1) (h₂ : ¬ p ∣ 10^s) :
    padicValNat p (10^(s*n) - 1) = padicValNat p (10^s - 1) + padicValNat p n := by
  have hx : (1:ℕ) < 10 ^ s := one_lt_pow₀ (by decide) hs.ne'
  simpa [pow_mul] using padicValNat.pow_sub_pow hp hx h₁ h₂ hn

/-- Taking every h-th label still sees the full radical kernel when h divides
its defining exponent and q is coprime to the original multiplicative order. -/
theorem kernel_in_label_orbit {G : Type*} [Group G] [Finite G] (x : G)
    {h s₀ q : ℕ} (hd : h ∣ s₀) (hq : (orderOf x).Coprime q) :
    Subgroup.zpowers (x ^ s₀) ≤ Subgroup.zpowers (x ^ (h*q)) := by
  classical
  have hpow : (orderOf (x^h)).Coprime q := hq.coprime_dvd_left (orderOf_pow_dvd h)
  have eql : Subgroup.zpowers ((x^h)^q) = Subgroup.zpowers (x^h) := by
    apply Subgroup.eq_of_le_of_card_ge
    · exact Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers _ _)
    · simp only [Nat.card_zpowers, hpow.orderOf_pow]
      exact le_rfl
  rw [pow_mul, eql]
  obtain ⟨w,rfl⟩ := hd
  rw [pow_mul]
  exact Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers _ _)

/-- In one start-index class modulo g, the map on the two remaining
exponents is a bijection. For the application R = ZMod (s/g) and q is the
unit represented by the prime stride. -/
def pairExponentEquiv {R : Type*} [CommRing R] (q : Rˣ) : R × R ≃ R × R where
  toFun p := (p.1, p.1 + (q : R) * p.2)
  invFun p := (p.1, (↑q⁻¹ : R) * (p.2 - p.1))
  left_inv := by
    rintro ⟨a,b⟩
    simp [← mul_assoc]
  right_inv := by
    rintro ⟨a,b⟩
    simp [← mul_assoc]

/-- Thus counting close endpoints in the two-exponent rectangle is exactly
counting independent endpoints in that coset. -/
theorem pair_exponent_count {R : Type*} [CommRing R] [Fintype R]
    (q : Rˣ) (near : R × R → Prop) [DecidablePred near] :
    (Finset.univ.filter (fun p : R × R => near (p.1, p.1+(q:R)*p.2))).card =
      (Finset.univ.filter near).card := by
  classical
  apply Finset.card_bij' (fun p _ => pairExponentEquiv q p)
    (fun p _ => (pairExponentEquiv q).symm p)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  · intro p hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change near (pairExponentEquiv q ((pairExponentEquiv q).symm p))
    simpa using (Finset.mem_filter.mp hp).2
  · intro p _
    exact (pairExponentEquiv q).symm_apply_apply p
  · intro p _
    exact (pairExponentEquiv q).apply_symm_apply p

private theorem card_by_fibers {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (D : ℕ)
    (ha : Set.MapsTo f s t)
    (hb : ∀ b ∈ t, (s.filter (fun a => f a = b)).card ≤ D) :
    s.card ≤ t.card * D := by
  calc
    s.card = ∑ b ∈ t, (s.filter (fun a => f a = b)).card :=
      Finset.card_eq_sum_card_fiberwise ha
    _ ≤ ∑ _b ∈ t, D := Finset.sum_le_sum hb
    _ = t.card * D := by simp

/-- A nonzero signed integer has at most twice its divisor count many signed
ordered factorizations in any given finite set. -/
theorem factor_pair_card (A : Finset ℤ) (z : ℤ) (hz : z ≠ 0) :
    ((A ×ˢ A).filter (fun p => p.1*p.2 = z)).card ≤ 2*z.natAbs.divisors.card := by
  let tag : ℤ × ℤ → Bool × ℕ := fun p => (decide (p.1 < 0), p.1.natAbs)
  let pool : Finset (Bool × ℕ) := Finset.univ ×ˢ z.natAbs.divisors
  have h := Finset.card_le_card_of_injOn (s := (A ×ˢ A).filter (fun p => p.1*p.2=z))
    (t := pool) tag (by
      intro p hp
      have hprod := (Finset.mem_filter.mp hp).2
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ _, Nat.mem_divisors.mpr ⟨?_, by simpa using hz⟩⟩
      exact Int.natAbs_dvd_natAbs.mpr ⟨p.2, hprod.symm⟩) (by
      rintro ⟨x,y⟩ hp ⟨u,v⟩ hq hh
      have h₁ : x*y = z := (Finset.mem_filter.mp hp).2
      have h₂ : u*v = z := (Finset.mem_filter.mp hq).2
      have habs : x.natAbs = u.natAbs := congrArg Prod.snd hh
      have hsign : decide (x < 0) = decide (u < 0) := congrArg Prod.fst hh
      have hx : x = u := by
        rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
        · exact h
        · by_cases hn : x < 0 <;> by_cases hm : u < 0 <;> simp_all <;> omega
      subst u
      have hn : x ≠ 0 := by intro h; simp_all
      exact Prod.ext rfl (mul_left_cancel₀ hn (h₁.trans h₂.symm)))
  simpa [pool] using h

/-- Every residue modulo m has at most 19 lifts in the symmetric interval
[-9m,9m], by recording the Euclidean quotient. -/
theorem short_lift_card (P : Finset ℤ) {m : ℤ} (hm : 0 < m) (a : ℤ)
    (hb : ∀ z ∈ P, -9*m ≤ z ∧ z ≤ 9*m) :
    (P.filter (fun z => z % m = a)).card ≤ 19 := by
  have h := Finset.card_le_card_of_injOn (s := P.filter (fun z => z % m = a))
    (t := Finset.Icc (-9 : ℤ) 9) (fun z => z/m) (by
      intro z hz
      obtain ⟨lo,hi⟩ := hb z (Finset.mem_filter.mp hz).1
      apply Finset.mem_Icc.mpr
      refine ⟨(Int.le_ediv_iff_mul_le hm).mpr lo, ?_⟩
      have hu := Int.ediv_le_ediv hm hi
      simpa [Int.mul_ediv_cancel _ hm.ne'] using hu) (by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      change x/m = y/m at hxy
      rw [← Int.emod_add_ediv x m, ← Int.emod_add_ediv y m, hx', hy', hxy])
  simpa [Int.card_Icc] using h

/-- Product estimate for short integer representatives. The residue set R
may be the square of a unit coset. T bounds the ordinary divisor count. -/
theorem short_product_card (A R : Finset ℤ) {m : ℤ} (hm : 0 < m) (T : ℕ)
    (hn : ∀ x ∈ A, x ≠ 0)
    (hb : ∀ x ∈ A, ∀ y ∈ A, -9*m ≤ x*y ∧ x*y ≤ 9*m)
    (hr : ∀ x ∈ A, ∀ y ∈ A, (x*y) % m ∈ R)
    (ht : ∀ z : ℤ, z ≠ 0 → -9*m ≤ z → z ≤ 9*m → z.natAbs.divisors.card ≤ T) :
    A.card ^ 2 ≤ R.card * 19 * (2*T) := by
  let P := (A ×ˢ A).image (fun p => p.1*p.2)
  have unwrap : ∀ z ∈ P, ∃ x ∈ A, ∃ y ∈ A, x*y = z := by
    intro z hz
    obtain ⟨⟨x,y⟩, hxy, h⟩ := Finset.mem_image.mp hz
    exact ⟨x,(Finset.mem_product.mp hxy).1,y,(Finset.mem_product.mp hxy).2,h⟩
  have bound : ∀ z ∈ P, -9*m ≤ z ∧ z ≤ 9*m := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := unwrap z hz
    exact hb x hx y hy
  have hP := card_by_fibers P R (fun z => z % m) 19 (by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := unwrap z hz
    exact hr x hx y hy) (fun a _ => short_lift_card P hm a bound)
  have hA := card_by_fibers (A ×ˢ A) P (fun p => p.1*p.2) (2*T)
    (fun _ hp => Finset.mem_image_of_mem _ hp) (by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := unwrap z hz
      have nz := mul_ne_zero (hn x hx) (hn y hy)
      exact (factor_pair_card A _ nz).trans (Nat.mul_le_mul_left 2
        (ht _ nz (hb x hx y hy).1 (hb x hx y hy).2)))
  simpa [Finset.card_product, pow_two] using hA.trans (Nat.mul_le_mul_right (2*T) hP)

end DecimalBlocks.PrimeWindowTemplateOrbits
