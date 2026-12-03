import DecimalBlocks.BlockSwitchFrobenius

namespace DecimalBlocks.EndpointLiftedCuts

open Polynomial BlockSwitchFrobenius
open scoped BigOperators

/-- For integer coefficients representing normalized decimal weights modulo
the prime power, consecutive power cutoffs divide the index by p only once. -/
theorem consecutive_power_cuts (p : ℕ) [Fact p.Prime] (k j : ℕ) (f : ℤ[X]) :
    (p : ℤ)^(k+1) ∣ cutSum (f^(p^(k+1))) j - cutSum (f^(p^k)) (j/p) := by
  let red := Int.castRingHom (ZMod p)
  have hred : (f^p - expand ℤ p f).map red = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_expand, sub_eq_zero]
    simpa only [pow_one] using (prime_power_expansion p 1 (f.map red))
  have hdiv : (p : ℤ[X]) ∣ f^p-expand ℤ p f := by
    rw [← C_eq_natCast, C_dvd_iff_dvd_coeff]
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have hc := congrArg (fun g : (ZMod p)[X] => g.coeff i) hred
    change ((f^p - expand ℤ p f).map red).coeff i = (0 : (ZMod p)[X]).coeff i at hc
    rw [coeff_map, coeff_zero] at hc
    exact hc
  have hlift := dvd_sub_pow_of_dvd_sub hdiv k
  rw [← pow_mul, ← pow_succ', ← map_pow] at hlift
  have hcoeff : ∀ i, (p : ℤ)^(k+1) ∣
      (f^(p^(k+1)) - expand ℤ p (f^(p^k))).coeff i := by
    apply (C_dvd_iff_dvd_coeff _ _).mp
    simpa only [map_pow, C_eq_natCast] using hlift
  rw [← prefix_expand _ (Fact.out : Nat.Prime p).pos j]
  simp only [cutSum, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => by simpa using hcoeff i

end DecimalBlocks.EndpointLiftedCuts
