import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowCommonReturn

/-- The same exponent must give both returns, even in different groups. -/
theorem common_period {G H : Type*} [Group G] [Group H] (g : G) (u : H) (m b : ℕ) :
    ((g^m)^b=1 ∧ (u^m)^b=1) ↔ Nat.lcm (orderOf g) (orderOf u) ∣ m*b := by
  rw [← pow_mul, ← pow_mul, Nat.lcm_dvd_iff]
  simp only [orderOf_dvd_iff_pow_eq_one]

/-- A public identity of the b-th powers restricts the index m to one
lattice of multiples whose exact spacing is order(g)/gcd(order(g),b). -/
theorem public_index_lattice {G : Type*} [Group G] (g : G) {b : ℕ} (hb : b ≠ 0)
    (m : ℕ) : (g^m)^b=1 ↔ orderOf g / Nat.gcd (orderOf g) b ∣ m := by
  rw [← orderOf_pow' g hb, orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- For a translated target, two possible indices differ by a multiple of
the same public spacing. -/
theorem translated_spacing {G : Type*} [Group G] (g : G) {b : ℕ} (hb : b ≠ 0)
    {m n : ℕ} (hmn : m ≤ n) (eq : (g^m)^b=(g^n)^b) :
    orderOf g / Nat.gcd (orderOf g) b ∣ n-m := by
  apply (public_index_lattice g hb _).1
  have factor : (g^n)^b=(g^m)^b*(g^(n-m))^b := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    rw [← Nat.add_mul, Nat.add_sub_of_le hmn]
  rw [factor] at eq
  exact (mul_left_cancel (show (g^m)^b*(g^(n-m))^b=(g^m)^b*1 by simpa using eq.symm))

end DecimalBlocks.PrimeWindowCommonReturn
