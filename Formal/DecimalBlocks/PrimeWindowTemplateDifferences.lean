import Mathlib.Data.Real.Basic
import Mathlib.Algebra.GeomSum
import DecimalBlocks.PrimeWindowShortLabels

namespace DecimalBlocks.PrimeWindowTemplateDifferences

open Finset

/-- Sum over all cyclic translations of a fiber: each ordered pair occurs once. -/
theorem cyclic_pair_sum {G : Type*} [AddGroup G] [Fintype G] (f : G → ℕ) :
    (∑ x, ∑ j, f x * f (x + j)) = (∑ x, f x)^2 := by
  classical
  have row (x : G) : (∑ j, f (x + j)) = ∑ j, f j :=
    Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  simp_rw [← mul_sum, row]
  rw [← sum_mul, pow_two]

/-- In two independent complete lift fibers, each difference of lift indices
occurs exactly as often. This is the multiplicity in the projection identity. -/
theorem lift_difference_count {G : Type*} [AddGroup G] [Fintype G] (f : G → ℕ) :
    (∑ x : G, ∑ y : G, f (y-x)) = Fintype.card G * ∑ z, f z := by
  classical
  have row (x : G) : (∑ y : G, f (y-x)) = ∑ z, f z :=
    Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ => rfl
  simp [row]

/-- Differencing only inside the specified fibers suffices to control all hits. -/
theorem fiber_pair_upper {ι G : Type*} [Fintype ι] [AddGroup G] [Fintype G]
    (hit : ι → G → ℕ) (close : ι → G → G → ℕ)
    (pair_close : ∀ a x j, hit a x * hit a (x+j) ≤ close a x j) :
    (∑ a, ∑ x, hit a x)^2 ≤
      Fintype.card ι * ∑ a, ∑ x, ∑ j, close a x j := by
  classical
  have cs := sum_mul_sq_le_sq_mul_sq (R := ℕ) (univ : Finset ι)
    (fun _ => 1) (fun a => ∑ x, hit a x)
  simp only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one] at cs
  apply cs.trans
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro a _
  rw [← cyclic_pair_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun j _ => pair_close a x j

/-- A divisor cancelled in the first shift cancels in every iterated shift. -/
theorem common_shift_divisor {u g : ℕ} (h : u ∣ 10^g - 1) (j : ℕ) :
    u ∣ 10^(g*j)-1 := by
  apply h.trans
  simpa [pow_mul] using nat_sub_dvd_pow_sub_pow (10^g) 1 j

/-- If b = u M and u divides a difference coefficient, its reduced denominator
divides M, including the zero difference. -/
theorem difference_denominator {b u M v : ℕ} (hb : 0 < b)
    (hu : b = u*M) (hv : u ∣ v) : b / b.gcd v ∣ M := by
  have pos : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at hu
    omega
  have hdiv : u ∣ b.gcd v := Nat.dvd_gcd (hu ▸ dvd_mul_right u M) hv
  obtain ⟨d, hd⟩ := hdiv
  have hbase := Nat.div_mul_cancel (Nat.gcd_dvd_left b v)
  use d
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    u*M = b := hu.symm
    _ = (b / b.gcd v) * b.gcd v := hbase.symm
    _ = u * ((b / b.gcd v)*d) := by rw [hd]; ring

/-- The radical order divides a product of shift and residual orders. Removing
the common shift from the radical order leaves a divisor of the residual order. -/
theorem residual_order {W j m : ℕ} (hw : 0 < W) (h : W ∣ j*m) :
    W / W.gcd j ∣ m := by
  have hg : 0 < W.gcd j := Nat.gcd_pos_of_pos_left j hw
  have hcop := Nat.coprime_div_gcd_div_gcd (m := W) (n := j) hg
  apply hcop.dvd_of_dvd_mul_left
  have eqn : j*m = W.gcd j * (j / W.gcd j * m) := by
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right W j)]
  have h' : W.gcd j * (W / W.gcd j) ∣ W.gcd j * (j / W.gcd j * m) := by
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left W j), ← eqn]
  exact Nat.dvd_of_mul_dvd_mul_left hg h'

/-- Nearby bins of a circular partition may be charged to equal bins.
Both adjacent-bin orientations are included. -/
theorem adjacent_bin_budget {A : Type*} [Fintype A] (shift : A ≃ A) (f : A → ℝ) :
    (∑ i : A, ((f i)^2 + 2 * f i * f (shift i))) ≤ 3 * ∑ i, (f i)^2 := by
  classical
  have perm : (∑ i, (f (shift i))^2) = ∑ i, (f i)^2 :=
    Fintype.sum_equiv shift _ _ fun _ => rfl
  have bound : (∑ i : A, ((f i)^2 + 2 * f i * f (shift i))) ≤
      ∑ i : A, (2 * (f i)^2 + (f (shift i))^2) := by
    apply sum_le_sum
    intro i _
    nlinarith [sq_nonneg (f i - f (shift i))]
  apply bound.trans_eq
  rw [sum_add_distrib, ← mul_sum, perm]
  ring

/-- Summed Cauchy–Schwarz within the bins compares unrestricted pairs to
pairs in the same exponent fiber, without taking a square root. -/
theorem equal_bin_fibers {A B : Type*} [Fintype A] [Fintype B] (n : A → B → ℕ) :
    (∑ a, (∑ b, n a b)^2) ≤ Fintype.card B * ∑ a, ∑ b, (n a b)^2 := by
  classical
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) (univ : Finset B)
    (fun _ => 1) (fun b => n a b)

/-- Cost of projecting the congruence grid cancels against the reduction
in the first difference denominator. Written without divisions. -/
theorem projected_height {M M' K L W e : ℕ} (hK : 0 < K)
    (order : W*K = L*e) (height : M'*K ≤ M*e) : M'*L ≤ M*W := by
  apply Nat.le_of_mul_le_mul_left _ hK
  calc
    K*(M'*L) = (M'*K)*L := by ring
    _ ≤ (M*e)*L := Nat.mul_le_mul_right _ height
    _ = M*(W*K) := by rw [order]; ring
    _ = K*(M*W) := by ring

end DecimalBlocks.PrimeWindowTemplateDifferences
