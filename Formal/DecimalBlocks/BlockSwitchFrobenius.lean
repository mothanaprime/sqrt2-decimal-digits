import Mathlib

namespace DecimalBlocks.BlockSwitchFrobenius

open Polynomial
open scoped BigOperators

/-- Sum of all coefficients through n, including both endpoints. -/
def cutSum {R : Type*} [Semiring R] (f : R[X]) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n+1), f.coeff i

theorem prefix_succ {R : Type*} [Semiring R] (f : R[X]) (n : ℕ) :
    cutSum f (n+1) = cutSum f n + f.coeff (n+1) :=
  Finset.sum_range_succ ..

theorem prefix_expand {R : Type*} [CommSemiring R] (f : R[X]) {p : ℕ}
    (hp : 0 < p) (n : ℕ) : cutSum (expand R p f) n = cutSum f (n/p) := by
  induction n with
  | zero => simp [cutSum, coeff_expand hp]
  | succ n ih =>
    rw [prefix_succ, ih, coeff_expand hp]
    by_cases h : p ∣ n+1
    · simp only [h, if_true, Nat.succ_div_of_dvd h, prefix_succ]
    · simp only [h, if_false, add_zero, Nat.succ_div_of_not_dvd h]

noncomputable def annihilator {R : Type*} [CommRing R] (p : ℕ) (c d : R) (f : R[X]) : R[X] :=
  (f + C c)^p - C (2*d^2)*(f + C c)^(p-2)

theorem annihilator_at_root (p : ℕ) (hp : 2 ≤ p) (c d x : ℝ)
    (hx : (x+c)^2 = 2*d^2) :
    (x+c)^p - 2*d^2*(x+c)^(p-2) = 0 := by
  conv_lhs => lhs; rw [show p = 2 + (p-2) by omega, pow_add, hx]
  exact sub_self _

/-- In characteristic p the coefficients of the norm multiple survive
only at indices divisible by p. -/
theorem norm_prefix (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) (c : ZMod p)
    (j : ℕ) : cutSum (annihilator p c 0 f) j = cutSum (f+C c) (j/p) := by
  have h := expand_char p (f + C c)
  rw [ZMod.frobenius_zmod, Polynomial.map_id] at h
  simp only [annihilator, zero_pow (by decide : 2 ≠ 0), mul_zero, C_0, zero_mul, sub_zero]
  rw [← h, prefix_expand _ (Fact.out : Nat.Prime p).pos]

/-- Arbitrarily high Frobenius powers dilate the coefficient indices. -/
theorem prime_power_expansion (p a : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) :
    f^(p^a) = expand (ZMod p) (p^a) f := by
  have h := map_expand_pow_char p f a
  rw [ZMod.frobenius_zmod, ← RingHom.one_def, one_pow, RingHom.one_def, Polynomial.map_id] at h
  exact h.symm

theorem prime_power_cut (p a : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) (j : ℕ) :
    cutSum (f^(p^a)) j = cutSum f (j/(p^a)) := by
  rw [prime_power_expansion, prefix_expand _ (pow_pos (Fact.out : Nat.Prime p).pos a)]

/-- Moving the support g places to the right gives a zero cut before g. -/
theorem shifted_cut {R : Type*} [Semiring R] (f : R[X]) (g j : ℕ) :
    cutSum (X^g*f) j = if g ≤ j then cutSum f (j-g) else 0 := by
  induction j with
  | zero => simp [cutSum, coeff_X_pow_mul']
  | succ j ih =>
    rw [prefix_succ, ih, coeff_X_pow_mul']
    by_cases h : g ≤ j
    · have h' : g ≤ j+1 := by omega
      rw [if_pos h, if_pos h', if_pos h', show j+1-g = (j-g)+1 by omega, prefix_succ]
    · by_cases h' : g ≤ j+1
      · have hgap : j+1-g = 0 := by omega
        simp [h, h', hgap, cutSum]
      · simp [h, h']

/-- The cubic and its shifted square correction, including both cutoffs. -/
theorem corrected_cubic_cut (f : (ZMod 3)[X]) (a : ZMod 3) (g j : ℕ) :
    cutSum (f^3-C a*(1-X^g)^2*f) j = cutSum f (j/3) -
      a*(cutSum f j - 2*(if g ≤ j then cutSum f (j-g) else 0) +
        (if 2*g ≤ j then cutSum f (j-2*g) else 0)) := by
  have hsub (u v : (ZMod 3)[X]) : cutSum (u-v) j = cutSum u j - cutSum v j := by
    simp [cutSum, Finset.sum_sub_distrib]
  have hadd (u v : (ZMod 3)[X]) : cutSum (u+v) j = cutSum u j + cutSum v j := by
    simp [cutSum, Finset.sum_add_distrib]
  have hmul (u : (ZMod 3)[X]) : cutSum (C a * u) j = a * cutSum u j := by
    simp [cutSum, coeff_C_mul, Finset.mul_sum]
  have hl : C a*(1-X^g)^2*f = C a*(f-(X^g*f+X^g*f)+X^(2*g)*f) := by
    rw [two_mul, pow_add]; ring
  have hc : cutSum (f^3) j = cutSum f (j/3) := by simpa using prime_power_cut 3 1 f j
  rw [hl, hsub, hmul, hadd, hsub, hadd, shifted_cut, shifted_cut, hc]
  ring

/-- A monic degree-d norm whose reduction is a single d-th power
can be padded to the first Frobenius exponent at least d. -/
theorem padded_norm_cut (p a d : ℕ) [Fact p.Prime] (hd : d ≤ p^a)
    (g f : (ZMod p)[X]) (hg : g = f^d) (j : ℕ) :
    cutSum (g*f^(p^a-d)) j = cutSum f (j/(p^a)) := by
  rw [hg, ← pow_add, Nat.add_sub_of_le hd, prime_power_cut]

/-- The coefficients of the first-difference polynomial telescope. -/
theorem differences_prefix {R : Type*} [Ring R] (f : R[X]) (e : ℕ → R) (N : ℕ)
    (h0 : f.coeff 0 = e 0)
    (hd : ∀ i < N, f.coeff (i+1) = e (i+1) - e i)
    (j : ℕ) (hj : j ≤ N) : cutSum f j = e j := by
  induction j with
  | zero => simpa [cutSum] using h0
  | succ j ih => rw [prefix_succ, ih (by omega), hd j (by omega)]; abel

/-- Integer cut of the uncarried coefficient array reduced at B ≡ 1. -/
theorem integer_cut_mod (p : ℕ) (B : ℤ) (hB : (B : ZMod p) = 1)
    (f : ℤ[X]) (j : ℕ) :
    ((∑ i ∈ Finset.range (j+1), f.coeff i * B^(j-i) : ℤ) : ZMod p)
      = cutSum (f.map (Int.castRingHom (ZMod p))) j := by
  simp [cutSum, coeff_map, hB]

/-- The one-step carry recurrence controls the total absolute cost of
all cuts by the final error and the uncarried coefficients. -/
theorem carry_budget (B : ℝ) (hB : 0 ≤ B) (a u : ℕ → ℝ) (N : ℕ)
    (h : ∀ j < N, u (j+1) = B*u j + a (j+1)) :
    (B-1)*(∑ j ∈ Finset.range N, |u j|) ≤
      |u N| - |u 0| + ∑ j ∈ Finset.range N, |a (j+1)| := by
  induction N with
  | zero => simp
  | succ n ih =>
    have previous := ih (fun j hj => h j (by omega))
    have last : B*|u n| ≤ |u (n+1)| + |a (n+1)| := by
      calc B*|u n| = |B*u n| := by rw [abs_mul, abs_of_nonneg hB]
           _ = |u (n+1)-a (n+1)| := by rw [h n (by omega)]; simp
           _ ≤ _ := abs_sub _ _
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith only [previous, last]

theorem mixed_norm (b c d y g : ℝ) (hyg : b*y = 1-g)
    (hn : (g + (c-1))^2 = 2*d^2) :
    b*(y*(1-g-2*c)) = 2*d^2-c^2 := by
  calc b*(y*(1-g-2*c)) = (b*y)*(1-g-2*c) := by ring
       _ = 2*d^2-c^2 := by rw [hyg]; nlinarith [hn]

theorem template_residues :
    (10^8 : ZMod 3) = 1 ∧ (10^8 : ZMod 11) = 1 ∧
    (101000 : ZMod 3) = 2 ∧ (101000 : ZMod 11) = 9 ∧
    (101001 : ZMod 11)^2 ≠ 0 := by decide

/-- The positive tail of an integer-valued series with nonnegative
integer coefficients, scaled to the cut, is a positive integer.
The witness is the integer total times B^j minus its integer cut. -/
theorem positive_integer_tail (B : ℕ) (hB : 0 < B) (c : ℕ → ℕ) (z : ℤ)
    (hz : HasSum (fun i => (c i : ℝ)/(B:ℝ)^i) (z:ℝ)) (j : ℕ)
    (hpos : ∃ k, 0 < c (k+(j+1))) :
    ∃ t : ℤ, 1 ≤ t ∧
      (t : ℝ) = (B:ℝ)^j * ∑' k : ℕ, (c (k+(j+1)) : ℝ)/(B:ℝ)^(k+(j+1)) := by
  let f := fun i : ℕ => (c i : ℝ)/(B:ℝ)^i
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hs : Summable f := hz.summable
  have hsplit := hs.sum_add_tsum_nat_add (j+1)
  rw [show ∑' i, f i = (z:ℝ) from hz.tsum_eq] at hsplit
  have hcut : (B:ℝ)^j * ∑ i ∈ Finset.range (j+1), f i =
      (∑ i ∈ Finset.range (j+1), (c i : ℤ)*(B:ℤ)^(j-i) : ℤ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    change (B:ℝ)^j*((c i : ℝ)/(B:ℝ)^i) = _
    conv_lhs => lhs; rw [show j = j-i+i by omega, pow_add]
    field_simp; ring
  let t : ℤ := (B:ℤ)^j*z - ∑ i ∈ Finset.range (j+1), (c i : ℤ)*(B:ℤ)^(j-i)
  have ht : (t:ℝ) = (B:ℝ)^j * ∑' k, f (k+(j+1)) := by
    dsimp only [t]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← hcut, ← mul_sub]
    congr 1
    linarith only [hsplit]
  obtain ⟨k,hk⟩ := hpos
  have hshift := (summable_nat_add_iff (j+1)).2 hs
  have htpos := hshift.tsum_pos (fun i => by dsimp [f]; positivity) k
    (by dsimp [f]; positivity)
  have htr : (0:ℝ) < t := ht ▸ mul_pos (pow_pos hBr _) htpos
  have hti : (0:ℤ) < t := by exact_mod_cast htr
  exact ⟨t, by omega, ht⟩

/-- Left-enlarging each pairwise interval sum costs at most T+1
extra points per ordered pair when widths denote interval diameters. -/
theorem enlarged_interval_cover (r T : ℕ) (start width : Fin r → ℕ) :
    (Finset.univ.biUnion (fun i : Fin r => Finset.univ.biUnion (fun j : Fin r =>
      Finset.Icc (start i+start j-T) (start i+start j+width i+width j)))).card
    ≤ 2*r*(∑ i, width i) + r^2*(T+1) := by
  calc _ ≤ ∑ i : Fin r, ∑ j : Fin r, (width i + width j + (T+1)) := by
         refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => ?_))
         refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun j _ => ?_))
         rw [Nat.card_Icc]
         omega
       _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

end DecimalBlocks.BlockSwitchFrobenius
