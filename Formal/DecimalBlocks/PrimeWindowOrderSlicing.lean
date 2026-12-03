import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowOrderSlicing

open Finset

/-- Multiplicative order in the indicated residue ring. -/
noncomputable def ord (m x : ℕ) := orderOf (x : ZMod m)

private theorem period_iff {x m n : ℕ} (hx : 0<x) :
    ord m x ∣ n ↔ m ∣ x^n-1 := by
  rw [ord, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_zmod_eq_zero_iff_dvd,
    Nat.cast_sub (Nat.one_le_pow _ _ hx), Nat.cast_pow, Nat.cast_one]
  exact sub_eq_zero.symm

theorem order_positive {x m : ℕ} (hm : 0<m) (cop : x.Coprime m) : 0 < ord m x := by
  apply Nat.pos_of_dvd_of_pos _ (Nat.totient_pos.mpr hm)
  apply orderOf_dvd_of_pow_eq_one
  simpa using (ZMod.natCast_eq_natCast_iff _ _ m).2 (Nat.ModEq.pow_totient cop)

private theorem modulus_order_dvd {m n x : ℕ} (hx : 0<x) (dv : m ∣ n) :
    ord m x ∣ ord n x :=
  (period_iff hx).mpr (dv.trans ((period_iff hx).mp dvd_rfl))

/-- The exact ratio at the original base suffices even after an arbitrary
existing exponent Q has been applied. Neither m nor the power need be minimal. -/
theorem local_lift_order {x p M m : ℕ} (hx : 0<x) (Q : ℕ) (pm : p∣m) (pM : p∣M) :
    ord M (x^Q) ∣ ord m (x^Q) * (ord M x / ord p x) := by
  let e := ord m (x^Q)
  let c := ord M x / ord p x
  have fac : ord p x * c = ord M x := Nat.mul_div_cancel' (modulus_order_dvd hx pM)
  have base : p∣x^(Q*e)-1 := by
    rw [pow_mul]
    exact pm.trans ((period_iff (pow_pos hx Q)).mp (dvd_rfl : e∣e))
  have red := (period_iff hx).mpr base
  have all : ord M x ∣ Q*(e*c) := by
    rw [←fac, ←mul_assoc]
    exact Nat.mul_dvd_mul_right red c
  apply (period_iff (pow_pos hx Q)).mpr
  rw [←pow_mul]
  exact (period_iff hx).mp all

/-- Complete the support of m to arbitrary prime powers in the current
modulus. One common slow order multiplies the product of the *individual*
order ratios; it is paid once for the entire packet. -/
theorem packet_order_dvd (P : Finset ℕ) (a : ℕ → ℕ) {x m : ℕ} (hx : 0<x)
    (Q : ℕ) (primes : ∀ p∈P, Nat.Prime p) (pos : ∀ p∈P, 0<a p)
    (support : ∀ p∈P, p∣m) :
    ord (∏ p∈P, p^(a p)) (x^Q) ∣
      ord m (x^Q) * ∏ p∈P, (ord (p^(a p)) x / ord p x) := by
  apply (period_iff (pow_pos hx Q)).mpr
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp l hl ne
    exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes (primes p hp)
      (primes l hl)).mpr ne).pow _ _)
  · intro p hp
    apply (period_iff (pow_pos hx Q)).mp
    have lifts := local_lift_order (M := p^(a p)) hx Q (support p hp)
      (dvd_pow_self _ (pos p hp).ne')
    exact lifts.trans (Nat.mul_dvd_mul_left _ (dvd_prod_of_mem _ hp))

theorem packet_order_le (P : Finset ℕ) (a : ℕ → ℕ) {x m : ℕ} (hx : 0<x)
    (hm : 0<m) (cop : x.Coprime m) (Q : ℕ) (primes : ∀ p∈P, Nat.Prime p)
    (pos : ∀ p∈P, 0<a p) (support : ∀ p∈P, p∣m) :
    ord (∏ p∈P, p^(a p)) (x^Q) ≤
      ord m (x^Q) * ∏ p∈P, (ord (p^(a p)) x / ord p x) := by
  apply Nat.le_of_dvd _ (packet_order_dvd P a hx Q primes pos support)
  apply Nat.mul_pos (order_positive hm (cop.pow_left _))
  apply prod_pos
  intro p hp
  have base := cop.of_dvd_right (support p hp)
  have po := (primes p hp).pos
  exact Nat.div_pos (Nat.le_of_dvd (order_positive (pow_pos po _) (base.pow_right _))
    (modulus_order_dvd hx (dvd_pow_self _ (pos p hp).ne'))) (order_positive po base)

/-- The frozen factor must already be killed by L. Coprimality then
combines it with the remaining factor or with the next packet to be frozen. -/
theorem remaining_order_dvd {F B x L : ℕ} (hx : 0<x) (cop : F.Coprime B)
    (frozen : ord F x ∣ L) :
    ord (F*B) x ∣ L * ord B (x^L) := by
  apply (period_iff hx).mpr
  apply cop.mul_dvd_of_dvd_of_dvd
  · exact (period_iff hx).mp (frozen.trans (dvd_mul_right ..))
  · rw [pow_mul]
    exact (period_iff (pow_pos hx L)).mp dvd_rfl

theorem remaining_order_le {F B x L : ℕ} (hx : 0<x) (hL : 0<L) (hB : 0<B)
    (unit : x.Coprime B) (cop : F.Coprime B) (frozen : ord F x ∣ L) :
    ord (F*B) x ≤ L * ord B (x^L) :=
  Nat.le_of_dvd (Nat.mul_pos hL (order_positive hB (unit.pow_left L)))
    (remaining_order_dvd hx cop frozen)

/-- A finite list of disjoint supports charges each local ratio just once. -/
theorem disjoint_cost {ι : Type*} (rounds : Finset ι) (P : Finset ℕ)
    (parts : ι → Finset ℕ) (K : ℕ → ℕ) (h e : ι → ℕ)
    (disj : (rounds : Set ι).PairwiseDisjoint parts)
    (inside : rounds.biUnion parts ⊆ P) (one : ∀ p∈P, 1≤K p)
    (step : ∀ j∈rounds, h j ≤ e j * ∏ p∈parts j, K p) :
    ∏ j∈rounds, h j ≤ (∏ j∈rounds, e j) * ∏ p∈P, K p := by
  calc
    _ ≤ ∏ j∈rounds, (e j * ∏ p∈parts j, K p) := prod_le_prod' step
    _ = (∏ j∈rounds, e j) * ∏ p∈rounds.biUnion parts, K p := by
      rw [prod_mul_distrib, prod_biUnion disj]
    _ ≤ _ := Nat.mul_le_mul_left _ (prod_le_prod_of_subset_of_one_le' inside
      (fun p hp _ => one p hp))

/-- The product of the selected slow moduli is bounded by the ambient
modulus because each is charged to its disjoint full-support packet. -/
theorem modulus_mass {ι : Type*} (rounds : Finset ι) (P : Finset ℕ)
    (parts : ι → Finset ℕ) (M : ℕ → ℕ) (m : ι → ℕ)
    (disj : (rounds : Set ι).PairwiseDisjoint parts)
    (inside : rounds.biUnion parts ⊆ P) (one : ∀ p∈P, 1≤M p)
    (covered : ∀ j∈rounds, m j ∣ ∏ p∈parts j, M p) :
    ∏ j∈rounds, m j ≤ ∏ p∈P, M p := by
  have step (j : ι) (hj : j∈rounds) : m j ≤ 1 * ∏ p∈parts j, M p := by
    rw [one_mul]
    apply Nat.le_of_dvd _ (covered j hj)
    apply prod_pos
    exact fun p hp => one p (inside (mem_biUnion.mpr ⟨j,hj,hp⟩))
  simpa using disjoint_cost rounds P parts M m (fun _ => 1) disj inside one step

/-- In a square-lift template the full product of local ratios must
already contain λ once the radical order divides s. -/
theorem full_cost_contains_lift {s L d K : ℕ} (hs : 0<s) (radical : d∣s)
    (full : s*L∣d*K) : L∣K :=
  Nat.dvd_of_mul_dvd_mul_left hs (full.trans (Nat.mul_dvd_mul_right radical K))

/-- The threshold factors multiply to b^γ as soon as the selected moduli
have product at most b. Together with the preceding lemma this is the
bound for the final slicing exponent. -/
theorem power_budget {ι : Type*} (rounds : Finset ι) (m e h : ι → ℕ)
    {b K : ℕ} {γ : ℝ} (exponent : 0≤γ)
    (mass : ∏ j∈rounds, m j ≤ b)
    (slow : ∀ j∈rounds, (e j : ℝ) ≤ (m j : ℝ)^γ)
    (cost : ∏ j∈rounds, h j ≤ (∏ j∈rounds, e j)*K) :
    (↑(∏ j∈rounds, h j) : ℝ) ≤ (b : ℝ)^γ*K := by
  have mult : (∏ j∈rounds, (e j : ℝ)) ≤ ∏ j∈rounds, (m j : ℝ)^γ :=
    prod_le_prod (fun j _ => Nat.cast_nonneg (e j)) slow
  have lift : (∏ j∈rounds, (m j : ℝ)) ≤ b := by exact_mod_cast mass
  rw [Real.finset_prod_rpow rounds (fun j => (m j : ℝ)) (by intros; positivity)] at mult
  have bound := mult.trans (Real.rpow_le_rpow (by positivity) lift exponent)
  calc
    _ ≤ (∏ j∈rounds, (e j : ℝ))*K := by exact_mod_cast cost
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)

end DecimalBlocks.PrimeWindowOrderSlicing
