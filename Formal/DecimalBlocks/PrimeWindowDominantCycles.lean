import DecimalBlocks.PrimeWindowCyclePackets
import Mathlib.Data.Nat.Factorization.Basic

namespace DecimalBlocks.PrimeWindowDominantCycles

open Finset

/-- A divisor prime beyond sqrt(D) strictly exceeds every other divisor
prime, even if D is composite. -/
theorem other_prime_smaller {D p l : ℕ} (positive : 0 < D)
    (pp : p.Prime) (pl : l.Prime) (apart : p ≠ l) (pd : p ∣ D) (ld : l ∣ D)
    (large : D < p^2) : l < p := by
  have cop := (Nat.coprime_primes pp pl).mpr apart
  have prod := Nat.le_of_dvd positive (cop.mul_dvd_of_dvd_of_dvd pd ld)
  by_contra! le
  have lower := Nat.mul_le_mul_left p le
  rw [pow_two] at large
  omega

/-- The distinguished prime occurs with multiplicity exactly one. -/
theorem dominant_valuation_one {D p : ℕ} (pos : 0 < D) (prime : p.Prime)
    (divides : p ∣ D) (large : D < p^2) : D.factorization p = 1 := by
  have yes := prime.factorization_pos_of_dvd pos.ne' divides
  have no : ¬ 2 ≤ D.factorization p := by
    intro h
    have bound := Nat.le_of_dvd pos ((prime.pow_dvd_iff_le_factorization pos.ne').mpr h)
    omega
  omega

/-- A later prime beyond sqrt(D), distinct from the earlier row's assigned
dominant prime, leaves the earlier norm invertible at this rational prime. -/
theorem late_prime_misses_early {D p l : ℕ} (pos : 0 < D) (pp : p.Prime)
    (pl : l.Prime) (apart : p ≠ l) (pd : p ∣ D) (bigp : D < p^2) (bigl : D < l^2) :
    ¬ l ∣ D := by
  intro ld
  have h₁ := other_prime_smaller pos pp pl apart pd ld bigp
  have h₂ := other_prime_smaller pos pl pp apart.symm ld pd bigl
  omega

/-- In every nonempty finite collection the maximal assigned prime is
private within that collection. Private supports of the whole family need
not have been assumed. -/
theorem private_on_support {ι : Type*} (s : Finset ι) (D p : ι → ℕ)
    (active : s.Nonempty) (distinct : (s : Set ι).InjOn p)
    (row : ∀ i ∈ s, 0 < D i ∧ (p i).Prime ∧ p i ∣ D i ∧ D i < (p i)^2) :
    ∃ j ∈ s, ∀ i ∈ s, i ≠ j → ¬ p j ∣ D i := by
  obtain ⟨j,hj,maximal⟩ := s.exists_max_image p active
  refine ⟨j,hj,?_⟩
  intro i hi apart divides
  obtain ⟨pos,prime,dvd,large⟩ := row i hi
  have neq : p i ≠ p j := fun eq => apart (distinct hi hj eq)
  have smaller := other_prime_smaller pos prime (row j hj).2.1 neq dvd divides large
  exact (not_lt_of_ge (maximal i hi)) smaller

/-- Injectivity of arbitrary exponent vectors is equivalent to multiplicative
independence after clearing the negative powers in a rational identity. -/
theorem norm_products_injective {ι : Type*} (s : Finset ι) (D p f g : ι → ℕ)
    (distinct : (s : Set ι).InjOn p)
    (row : ∀ i ∈ s, 0 < D i ∧ (p i).Prime ∧ p i ∣ D i ∧ D i < (p i)^2)
    (products : (∏ i ∈ s, (D i)^(f i)) = ∏ i ∈ s, (D i)^(g i)) :
    ∀ i ∈ s, f i = g i := by
  classical
  by_contra! differs
  obtain ⟨i,hi,ne⟩ := differs
  let t := s.filter (fun j => f j ≠ g j)
  have subset : t ⊆ s := filter_subset _ _
  have active : t.Nonempty := ⟨i,mem_filter.mpr ⟨hi,ne⟩⟩
  obtain ⟨j,hj,privateFactor⟩ := private_on_support t D p active
    (distinct.mono subset) (fun u hu => row u (subset hu))
  have js := subset hj
  let val (i : ι) := (D i).factorization (p j)
  have factor (w : ι → ℕ) :
      (∏ i ∈ s, (D i)^(w i)).factorization (p j) = ∑ i ∈ s, w i * val i := by
    rw [Nat.factorization_prod (fun i hi => pow_ne_zero _ (row i hi).1.ne'),
      Finsupp.finset_sum_apply]
    simp [val,Nat.factorization_pow]
  have total : (∑ i ∈ s, f i * val i) = ∑ i ∈ s, g i * val i := by
    rw [← factor f,products,factor g]
  have rest : (∑ i ∈ s.erase j, f i * val i) = ∑ i ∈ s.erase j, g i * val i := by
    apply sum_congr rfl
    intro a ha
    by_cases eq : f a = g a
    · rw [eq]
    · have mem : a ∈ t := mem_filter.mpr ⟨(mem_erase.mp ha).2,eq⟩
      have zero : val a = 0 := Nat.factorization_eq_zero_of_not_dvd
        (privateFactor a mem (mem_erase.mp ha).1)
      simp [zero]
  rw [← add_sum_erase s (fun i => f i * val i) js,
    ← add_sum_erase s (fun i => g i * val i) js,rest] at total
  have jpos : 0 < val j :=
    (row j js).2.1.factorization_pos_of_dvd (row j js).1.ne' (row j js).2.2.1
  exact (mem_filter.mp hj).2 (Nat.eq_of_mul_eq_mul_right jpos (Nat.add_right_cancel total))

/-- The product of the eight distinct rational primes divides the absolute
norm. A uniform lower bound only on their squares supplies the fourth
power of the endpoint height. -/
theorem eight_prime_charge (S : Finset ℕ) {z : ℤ} {W : ℝ} (eight : S.card = 8)
    (nonzero : z ≠ 0) (nonneg : 0 ≤ W)
    (primes : ∀ p ∈ S, p.Prime) (each : ∀ p ∈ S, (p:ℤ) ∣ z)
    (square : ∀ p ∈ S, W ≤ (p:ℝ)^2) : W^4 ≤ (z.natAbs:ℝ) := by
  have pos : 0 < z.natAbs := Int.natAbs_pos.mpr nonzero
  have subset : S ⊆ z.natAbs.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨primes p hp,Int.natCast_dvd.mp (each p hp),pos.ne'⟩
  have dv : (∏ p ∈ S, p) ∣ z.natAbs :=
    (Finset.prod_dvd_prod_of_subset S z.natAbs.primeFactors id subset).trans (Nat.prod_primeFactors_dvd _)
  have upper : (∏ p ∈ S, (p:ℝ)) ≤ (z.natAbs:ℝ) := by
    rw [← Nat.cast_prod (fun p : ℕ => p) S]
    exact_mod_cast Nat.le_of_dvd pos dv
  have boxes : (W^4)^2 ≤ (∏ p ∈ S, (p:ℝ))^2 := calc
    _ = ∏ _p ∈ S, W := by simp [eight,← pow_mul]
    _ ≤ ∏ p ∈ S, (p:ℝ)^2 := Finset.prod_le_prod (fun _ _ => nonneg) square
    _ = _ := Finset.prod_pow _ _ _
  exact ((sq_le_sq₀ (pow_nonneg nonneg _) (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))).mp boxes).trans upper

/-- An archimedean estimate below the fourth-power threshold excludes a
simultaneous collision at eight pairwise distinct late dominant primes. -/
theorem eight_exclude (S : Finset ℕ) {z : ℤ} {W : ℝ} (eight : S.card = 8)
    (nonzero : z ≠ 0) (nonneg : 0 ≤ W) (primes : ∀ p ∈ S, p.Prime)
    (square : ∀ p ∈ S, W ≤ (p:ℝ)^2) (small : (z.natAbs:ℝ) < W^4) :
    ∃ p ∈ S, ¬ (p:ℤ) ∣ z := by
  by_contra! all
  exact (not_le_of_gt small) (eight_prime_charge S eight nonzero nonneg primes all square)

/-- Put H=10^Y and T=10^d. The fixed archimedean constant is absorbed
by the shortest lag, leaving strict room for the eight prime moduli. -/
theorem archimedean_gap {H T N c C : ℝ} (hH : 0 < H) (hT : 0 < T)
    (hN : 0 < N) (shortLag : C < c^4*T) :
    C*H^4/(T*N^4) < (c*H/N)^4 := by
  rw [div_pow,mul_pow]
  apply (div_lt_div_iff₀ (mul_pos hT (pow_pos hN _)) (pow_pos hN _)).mpr
  have positive : 0 < H^4*N^4 := by positivity
  simpa [mul_comm,mul_assoc,mul_left_comm] using mul_lt_mul_of_pos_right shortLag positive

end DecimalBlocks.PrimeWindowDominantCycles
