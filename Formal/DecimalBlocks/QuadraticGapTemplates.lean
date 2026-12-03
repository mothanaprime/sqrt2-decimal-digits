import DecimalBlocks.BlockSwitchFrobenius

namespace DecimalBlocks.QuadraticGapTemplates

open Polynomial BlockSwitchFrobenius
open scoped BigOperators

/-- A general quadratic relation gives a cubic with no quadratic term,
even when the trace is nonzero. -/
theorem remove_quadratic_term {R : Type*} [CommRing R] (a b c h f : R) :
    (a*f-b*h)*(a*f^2+b*h*f+c*h^2) =
      a^2*f^3+(a*c-b^2)*h^2*f-b*c*h^3 := by ring

/-- Positivity propagates back across any interval where the signed
convolution coefficients are nonnegative. -/
theorem positive_tail_back (T c : ℕ → ℤ) (step : ∀ i, 10*T i = c (i+1)+T (i+1))
    (u n : ℕ) (hc : ∀ i, u < i → i ≤ u+n → 0 ≤ c i)
    (hpos : 0 < T (u+n)) : 0 < T u := by
  induction n with
  | zero => simpa using hpos
  | succ n ih =>
    apply ih (fun i hi hu => hc i hi (by omega))
    have h := step (u+n)
    have ht := hc (u+n+1) (by omega) (by omega)
    change 0 < T (u+n+1) at hpos
    omega

/-- The decimal weighted cut of the cube, multiplied by a 3-adically
divisible leading coefficient, still reads the shorter digit sum. -/
theorem lifted_cubic_cut (f : ℤ[X]) (j v : ℕ) (a : ℤ) (ha : (3:ℤ)^v ∣ a) :
    (3:ℤ)^(v+1) ∣ a*((∑ i ∈ Finset.range (j+1), (f^3).coeff i * (10:ℤ)^(j-i))
      - cutSum f (j/3)) := by
  have hcut (h : ℤ[X]) (n : ℕ) :
      ((cutSum h n : ℤ) : ZMod 3) = cutSum (h.map (Int.castRingHom (ZMod 3))) n := by
    simp [cutSum, coeff_map]
  have hw := integer_cut_mod 3 10 (by decide) (f^3) j
  have hd : (3:ℤ) ∣ (∑ i ∈ Finset.range (j+1), (f^3).coeff i * (10:ℤ)^(j-i))
      - cutSum f (j/3) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    rw [Int.cast_sub, hw, hcut]
    rw [Polynomial.map_pow]
    have h := prime_power_cut 3 1 (f.map (Int.castRingHom (ZMod 3))) j
    simpa only [pow_one, h, sub_self] using congrArg
      (fun x => x - cutSum (f.map (Int.castRingHom (ZMod 3))) (j/3)) h
  rw [pow_succ]
  exact mul_dvd_mul ha hd

/-- Group a truncated product by the support of its first factor.
This makes the exceptional translates in a second residue test explicit. -/
theorem product_cut {R : Type*} [CommSemiring R] (f g : R[X]) (j : ℕ) :
    cutSum (f*g) j = ∑ i ∈ f.support,
      f.coeff i * (if i ≤ j then cutSum g (j-i) else 0) := by
  classical
  calc
    cutSum (f*g) j = ∑ i ∈ f.support, cutSum ((C (f.coeff i) * X^i)*g) j := by
      conv_lhs => rw [f.as_sum_support_C_mul_X_pow, Finset.sum_mul]
      simp only [cutSum, finset_sum_coeff]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, ← shifted_cut]
      simp [cutSum, coeff_C_mul, Finset.mul_sum]

/-- A square reads the squared residue whenever all earlier translates of the
cut by a support index have the prescribed residue. -/
theorem square_cut_of_translates {R : Type*} [CommSemiring R] (f : R[X]) (j : ℕ)
    (s : R) (h0 : cutSum f j = s)
    (hs : ∀ i ∈ f.support, i ≤ j → cutSum f (j-i) = s) :
    cutSum (f^2) j = s^2 := by
  classical
  have hone (n : ℕ) : cutSum (1 : R[X]) n = 1 := by
    induction n with
    | zero => simp [cutSum]
    | succ n ih => simp [prefix_succ, ih, coeff_one]
  calc
    cutSum (f^2) j = cutSum (f*1) j * s := by
      rw [pow_two, product_cut, product_cut, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hij : i ≤ j
      · simp [hij, hs i hi hij, hone]
      · simp [hij]
    _ = s^2 := by simp [h0, pow_two]

end DecimalBlocks.QuadraticGapTemplates
