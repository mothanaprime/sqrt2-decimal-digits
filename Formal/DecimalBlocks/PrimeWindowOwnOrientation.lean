import DecimalBlocks.PrimeStrideArithmetic
import DecimalBlocks.PrimeWindowCyclePackets
import DecimalBlocks.PrimeWindowBlockPeriodHeight
import DecimalBlocks.PrimeWindowSpreadEdges
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.GroupTheory.OrderOfElement

namespace DecimalBlocks.PrimeWindowOwnOrientation

open PrimeStrideArithmetic

/-- In the actual Pell ring every odd power of 3+2√2 is nonscalar modulo 3. -/
theorem odd_pell_not_scalar (n : ℕ) : ((pellUnit^(2*n+1)).im : ZMod 3) ≠ 0 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have zi : ((pellUnit^2).im : ZMod 3) = 0 := by decide
  have zr : ((pellUnit^2).re : ZMod 3) ≠ 0 := by decide
  have last : (pellUnit.im : ZMod 3) ≠ 0 := by decide
  have zero (j : ℕ) : (((pellUnit^2)^j).im : ZMod 3) = 0 := by
    induction j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Zsqrtd.mul_im]
      push_cast
      rw [zi, ih]
      ring
  rw [pow_succ, pow_mul, Zsqrtd.mul_im]
  push_cast
  rw [zero, power_re_mod _ zi]
  simpa using mul_ne_zero (pow_ne_zero n zr) last

/-- The alternative balanced generator passes at exponent `n` only on this
exact public period. No private reduction is assumed in this statement. -/
theorem alternative_period {K : Type*} [Group K] (g : K) (m n : ℕ) :
    g^(m+1) = (g^n)⁻¹ ↔ orderOf g ∣ (m+1+n) := by
  rw [orderOf_dvd_iff_pow_eq_one, pow_add g (m+1) n]
  exact eq_inv_iff_mul_eq_one

/-- If the two-index strip accepts opposite orientations, only its two even
period candidates survive. In particular a known index has no ambiguity. -/
theorem adjacent_alternative {K : Type*} [Group K] (g : K) (m n : ℕ)
    (evenR : 2 ∣ orderOf g) (adj : n+1=m ∨ n=m ∨ n=m+1)
    (pass : g^(m+1) = (g^n)⁻¹) :
    n ≠ m ∧ (orderOf g ∣ 2*m ∨ orderOf g ∣ 2*m+2) := by
  have hd := (alternative_period g m n).mp pass
  have parity := dvd_trans evenR hd
  have ne : n ≠ m := by omega
  refine ⟨ne,?_⟩
  rcases adj with h | h | h
  · exact Or.inl (by convert hd using 1; omega)
  · exact (ne h).elim
  · exact Or.inr (by convert hd using 1; omega)

/-- The three candidates obtainable from the prime alone already suffice:
public parity removes the two outer-distance cases. -/
theorem prime_only_alternative {K : Type*} [Group K] (g : K) (m n j : ℕ)
    (evenR : 2 ∣ orderOf g) (hm : j ≤ m ∧ m ≤ j+2)
    (hn : j ≤ n ∧ n ≤ j+2) (pass : g^(m+1) = (g^n)⁻¹) :
    n ≠ m ∧ (orderOf g ∣ 2*m ∨ orderOf g ∣ 2*m+2) := by
  have parity := dvd_trans evenR ((alternative_period g m n).mp pass)
  apply adjacent_alternative g m n evenR _ pass
  omega

/-- Scalarity at the native 2-power forces an explicit period divisor. -/
theorem two_layer_spacing {u n : ℕ} (scalar : (2:ℤ)^(u+1) ∣ (pellUnit^n).im) :
    2^u ∣ n := by
  by_cases hn : n=0
  · simp [hn]
  obtain ⟨h,m,⟨j,hj⟩,hnm⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [hj] at hnm
  obtain ⟨w,⟨v,hv⟩,coeff⟩ := PrimeWindowCyclePackets.exact_two_part h j
  change (pellUnit^(2^h*(2*j+1))).im = (2:ℤ)^(h+1)*w at coeff
  by_cases le : u ≤ h
  · rw [hnm]
    exact (pow_dvd_pow (2:ℕ) le).trans (dvd_mul_right _ _)
  · have upper : (2:ℤ)^(h+2) ∣ (pellUnit^n).im :=
      (pow_dvd_pow (2:ℤ) (show h+2 ≤ u+1 by omega)).trans scalar
    rw [hnm, coeff] at upper
    obtain ⟨t,ht⟩ := upper
    have eq : (2:ℤ)^(h+1)*w = 2^(h+1)*(2*t) := by
      calc _ = _ := ht
           _ = _ := by rw [show h+2=(h+1)+1 by omega, pow_succ]; ring
    have he := mul_left_cancel₀ (pow_ne_zero (h+1) (by norm_num : (2:ℤ)≠0)) eq
    omega

/-- The full three-exponent search interval fits below the native period. -/
theorem no_alternative_at_two_layer {K : Type*} [Group K] (g : K) (m n u : ℕ)
    (layer : ∀ j : ℕ, g^j=1 → (2:ℤ)^(u+1) ∣ (pellUnit^j).im)
    (room : m+1+n < 2^u) : g^(m+1) ≠ (g^n)⁻¹ := by
  intro pass
  have per := (alternative_period g m n).mp pass
  have h := two_layer_spacing (layer _ (orderOf_dvd_iff_pow_eq_one.mp per))
  exact (Nat.not_dvd_of_pos_of_lt (by omega) room) h

/-- An interval of length at most four spacings costs at most four rows. -/
theorem early_prefix_four (S : Finset ℕ) {a k : ℕ} (hk : 0<k) (width : a≤4*k)
    (early : ∀ i ∈ S, i<a) (gap : ∀ i ∈ S, ∀ j ∈ S, i<j → i+k≤j) : S.card ≤ 4 := by
  have lands : ∀ i ∈ S, i/k ∈ Finset.range 4 := fun i hi =>
    Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hk).mpr ((early i hi).trans_le width))
  have inj : (S : Set ℕ).InjOn (fun i => i/k) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h | h | h
    · have := gap i hi j hj h
      have := PrimeWindowBlockPeriodHeight.same_time_cell hk eq
      omega
    · exact h
    · have := gap j hj i hi h
      have := PrimeWindowBlockPeriodHeight.same_time_cell hk eq.symm
      omega
  simpa using Finset.card_le_card_of_injOn (fun i => i/k) lands inj

/-- With the terminal coefficient removed the deficit is a polynomial in
spaced source times. Nonzero small signed decimal digits cannot cancel. -/
theorem source_coordinate_nonzero {B : ℤ} (hB : 0 < B) (digits : List ℤ)
    (small : ∀ d ∈ digits, |d| < B) (someDigit : ∃ d ∈ digits, d ≠ 0) :
    PrimeWindowSpreadEdges.positional B digits ≠ 0 := by
  intro h
  obtain ⟨d, mem, ne⟩ := someDigit
  exact ne (PrimeWindowSpreadEdges.positional_zero hB digits small h d mem)

/-- The common target disappears even if its shift at the private ideal is zero. -/
theorem cancel_terminal {K : Type*} [CommRing K] (u a b c : K) :
    u*((c-a)-(c-b)) = u*(b-a) := by ring

/-- Both private orientations preserve distinct values when a nonzero
integer norm is smaller in absolute value than the residue characteristic. -/
theorem private_norm_exclusion {p D : ℤ} (hp : 0 < p) (hn : D ≠ 0)
    (small : |D| < p) : ¬ p ∣ D := by
  rintro ⟨v,hv⟩
  have nv : v ≠ 0 := by intro h; apply hn; simp [hv,h]
  have pos := abs_pos.mpr nv
  have ge : 1 ≤ |v| := by omega
  rw [hv, abs_mul, abs_of_pos hp] at small
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr ge)]

/-- A single public and archimedean bucket preserves the full number of
pairwise different private values when translated about a member. -/
theorem translate_packet {ι C K : Type*} [DecidableEq C] [AddGroup K]
    (S : Finset ι) (buckets : Finset C) (key : ι → C) (priv : ι → K) (n : ℕ)
    (maps : ∀ x ∈ S, key x ∈ buckets) (cost : buckets.card*n < S.card)
    (inj : Set.InjOn priv (S : Set ι)) :
    ∃ s ∈ S, n < (S.filter (fun x => key x = key s)).card ∧
      Set.InjOn (fun x => priv x - priv s) (↑(S.filter (fun x => key x = key s)) : Set ι) := by
  obtain ⟨b,_,hb⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps cost
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le n) hb)
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hs
  refine ⟨s,mem,by simpa [eq] using hb,?_⟩
  intro x hx y hy same
  exact inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 (sub_left_inj.mp same)

/-- At its own split ideal the conjugate balanced representative gives the
actual private unit phase after division by twice the rational numerator. -/
theorem conjugate_at_own_prime {K : Type*} [Field K] (p Q s u : K)
    (own : p+Q*s=0) (den : 2*p ≠ 0) : u*(p-Q*s)/(2*p) = u := by
  apply (div_eq_iff den).mpr
  linear_combination -u*own

end DecimalBlocks.PrimeWindowOwnOrientation
