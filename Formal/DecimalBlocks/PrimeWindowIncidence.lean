import DecimalBlocks.UnitWindowJointSieve

namespace DecimalBlocks.PrimeWindowIncidence

/-- Opposite choices of the two square roots color every cross edge
at the same time, for arbitrary endpoint coordinates. -/
theorem split_cross_norm {R : Type*} [CommRing R] {s : R} (root : s^2=2)
    (a b : R) : (-s*b-s*a)^2-2*(b-a)^2 = 8*a*b := by
  linear_combination (a+b)^2*root

/-- Two neighboring quadratic polynomials with a common root force the
resultant to vanish. This works over the base ring, even at nonsplit primes. -/
theorem common_root_resultant {R : Type*} [CommRing R] {x y t u : R}
    (one : x^2=2*t^2) (two : y^2=2*u^2) :
    ((x-y)^2-2*(t-u)^2)*((x-y)^2-2*(t+u)^2)=0 := by
  calc
    _ = ((x^2-2*t^2)+(y^2-2*u^2)-2*x*y)^2-16*t^2*u^2 := by ring
    _ = 4*x^2*y^2-16*t^2*u^2 := by rw [sub_eq_zero.mpr one,sub_eq_zero.mpr two]; ring
    _ = 0 := by rw [one,two]; ring

/-- For distinct integer traces the precomputed resultant is nonzero. -/
theorem distinct_trace_resultant {a : ℤ} (ha : a≠0) (t u : ℤ) :
    (a^2-2*(t-u)^2)*(a^2-2*(t+u)^2)≠0 := by
  have nonzero (v : ℤ) : a^2-2*v^2≠0 := by
    intro h
    have small : |a^2-2*v^2|<(1:ℤ)^2 := by simp [h]
    exact ha (UnitWindowJointSieve.rigid_seed (one_dvd _) (one_dvd _) small).1
  exact mul_ne_zero (nonzero _) (nonzero _)

end DecimalBlocks.PrimeWindowIncidence
