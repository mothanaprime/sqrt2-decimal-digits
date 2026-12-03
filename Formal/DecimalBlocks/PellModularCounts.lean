import Mathlib.Tactic
import Mathlib.Data.Nat.GCD.Basic

namespace DecimalBlocks.PellModularCounts

/-- Positive decimal orbit differences, indexed by the initial exponent and gap. -/
def frequency (i d : ℕ) : ℕ := 10 ^ i * (10 ^ d - 1)

theorem frequency_eq (i d : ℕ) : frequency i d = 10 ^ (i+d) - 10 ^ i := by
  rw [frequency, Nat.mul_sub_left_distrib, ← pow_add, Nat.mul_one]

private theorem ten_coprime (d : ℕ) (hd : 0 < d) : Nat.Coprime 10 (10^d-1) := by
  have h : Nat.Coprime (10^d) (10^d-1) :=
    (Nat.coprime_self_sub_right (Nat.one_le_pow d 10 (by decide))).2 (Nat.coprime_one_right _)
  exact (Nat.coprime_pow_left_iff hd _ _).mp h

private theorem gcd_at_offset (i e d f : ℕ) (hd : 0 < d) :
    Nat.gcd (frequency i d) (frequency (i+e) f) = 10^i*(10^Nat.gcd d f-1) := by
  dsimp [frequency]
  rw [pow_add, Nat.mul_assoc, Nat.gcd_mul_left, Nat.gcd_comm (10^d-1)]
  rw [Nat.Coprime.gcd_mul_left_cancel _ ((ten_coprime d hd).pow_left e), Nat.gcd_comm,
    Nat.pow_sub_one_gcd_pow_sub_one]

/-- The common divisor separates the initial exponents from the two word gaps. -/
theorem frequency_gcd (i u d f : ℕ) (hd : 0 < d) (hf : 0 < f) :
    Nat.gcd (frequency i d) (frequency u f) =
      10^(min i u)*(10^Nat.gcd d f-1) := by
  rcases le_total i u with h | h
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
    simpa using gcd_at_offset i e d f hd
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.gcd_comm, Nat.gcd_comm d f]
    simpa using gcd_at_offset u e f d hf

private theorem denominator (i d : ℕ) (hd : 0 < d) :
    9 * 10^(i+d) ≤ 10 * frequency i d := by
  have ten : 10 ≤ 10^d := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1≤d by omega)
  rw [frequency,pow_add]
  have scale := Nat.mul_le_mul_left (10^i) (by omega : 9 * 10^d ≤ 10 * (10^d-1))
  nlinarith only [scale]

/-- Multiplying the normalized gcd by the exponential of the maximum endpoint
separation costs an absolute factor 10/9. Thus the pairwise covariance kernel
is summable on the two-dimensional array of starting and ending exponents. -/
theorem frequency_gcd_decay (i u d f : ℕ) (hd : 0 < d) (hf : 0 < f) :
    let R := max (max (i-u) (u-i)) (max ((i+d)-(u+f)) ((u+f)-(i+d)))
    9 * 10^R * Nat.gcd (frequency i d) (frequency u f) ≤
      10 * max (frequency i d) (frequency u f) := by
  let R := max (max (i-u) (u-i)) (max ((i+d)-(u+f)) ((u+f)-(i+d)))
  change 9*10^R*_≤_
  have b1 := Nat.gcd_le_left f hd
  have b2 : Nat.gcd d f ≤ f := by rw [Nat.gcd_comm]; exact Nat.gcd_le_left d hf
  have ex : R+min i u+Nat.gcd d f ≤ max (i+d) (u+f) := by dsimp [R]; omega
  have low : 10^R * Nat.gcd (frequency i d) (frequency u f) ≤ 10^(max (i+d) (u+f)) := by
    rw [frequency_gcd i u d f hd hf]
    calc
      _ ≤ 10^R*(10^(min i u)*10^(Nat.gcd d f)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
      _ = 10^(R+min i u+Nat.gcd d f) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) ex
  have high : 9*10^(max (i+d) (u+f)) ≤ 10*max (frequency i d) (frequency u f) := by
    rcases le_total (i+d) (u+f) with h | h
    · rw [max_eq_right h]
      exact (denominator u f hf).trans (Nat.mul_le_mul_left _ (le_max_right ..))
    · rw [max_eq_left h]
      exact (denominator i d hd).trans (Nat.mul_le_mul_left _ (le_max_left ..))
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ low).trans high

end DecimalBlocks.PellModularCounts
