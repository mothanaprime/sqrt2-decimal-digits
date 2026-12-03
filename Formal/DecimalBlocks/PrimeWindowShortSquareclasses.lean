import DecimalBlocks.LocalNormPrimes
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace DecimalBlocks.PrimeWindowShortSquareclasses

/-- Equality of the positive local square-root ratios recovers the
actual chord slope, even when the original chord coordinates had a common factor. -/
theorem recover_slope {a b y a' b' y' s : ℤ}
    (eqn : a^2 - 2*b^2 = s*y^2) (eqn' : a'^2 - 2*b'^2 = s*y'^2)
    (cross : a*y' = a'*y) (hb : 0 < b) (hb' : 0 < b')
    (hy : 0 < y) (hy' : 0 < y') : a*b' = a'*b := by
  have hc : (a*y'-a'*y)*(a*y'+a'*y) = 0 := by rw [cross]; ring
  rw [DecimalBlocks.LocalNormPrimes.squareclass_difference eqn eqn'] at hc
  have pos : 0 < b*y'+b'*y := by positivity
  have hprod : (b*y'-b'*y)*(b*y'+b'*y)=0 := by nlinarith [hc]
  have he : b*y'=b'*y := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (ne_of_gt pos))
  have hz : (a*b'-a'*b)*y=0 := by
    linear_combination b*cross - a*he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt hy))

/-- A common reduced chord denominator dividing the decimal chords
also divides the chord with the gcd of all their time offsets. -/
theorem common_period_denominator {Q B : ℕ} (hs : List ℕ)
    (h : ∀ j ∈ hs, Q ∣ B*(10^j-1)) :
    Q ∣ B*(10^(hs.foldr Nat.gcd 0)-1) := by
  induction hs with
  | nil => simp
  | cons j js ih =>
    have hj := h j (by simp)
    have ht := ih (fun k hk => h k (by simp [hk]))
    have hg := Nat.dvd_gcd hj ht
    rw [Nat.gcd_mul_left, Nat.pow_sub_one_gcd_pow_sub_one] at hg
    exact hg

/-- A common rational chord slope gives a nearest-integer witness for
each smaller integer coefficient whose product with that slope is integral. -/
theorem rescale_chord {x r A B D eps : ℝ} {m : ℤ}
    (gap : A < B) (hD : 0 ≤ D)
    (edge : |(B-A)*x-(B-A)*r| ≤ eps) (hm : D*r = m) :
    |D*x-(m:ℝ)| ≤ D*eps/(B-A) := by
  rw [← hm, ← mul_sub, abs_mul, abs_of_nonneg hD]
  rw [← mul_sub, abs_mul, abs_of_pos (sub_pos.mpr gap)] at edge
  apply (le_div_iff₀ (sub_pos.mpr gap)).mpr
  calc
    D * |x-r| * (B-A) = D*((B-A)*|x-r|) := by ring
    _ ≤ D*eps := mul_le_mul_of_nonneg_left edge hD

/-- Sum the outgoing chords into a selected pool of squareclasses.
A vertex either has at most two families of R-1 neighbours per class,
or is charged once as a deep vertex, independently of how many slopes
led to that charge. -/
theorem count_squareclass_chords {ι : Type*} [DecidableEq ι]
    (vertices deep : Finset ι) (f : ι → ℕ) (K R : ℕ)
    (shallow : ∀ j ∈ vertices, j ∉ deep → f j ≤ 2*K*(R-1))
    (cap : ∀ j ∈ vertices, f j ≤ vertices.card) :
    ∑ j ∈ vertices, f j ≤ 2*K*(R-1)*vertices.card + vertices.card*(vertices ∩ deep).card := by
  classical
  calc
    _ ≤ ∑ j ∈ vertices, (2*K*(R-1) + if j ∈ deep then vertices.card else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hd : j ∈ deep
      · simp only [if_pos hd]
        exact le_trans (cap _ hj) (Nat.le_add_left _ _)
      · simpa [hd] using shallow j hj hd
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter, Nat.mul_comm]

/-- For p/Q = a/b at late times, the common decimal power in p equals
the elapsed time since b's larger local valuation. Arbitrarily deep
cancellation at just one of the two primes does not affect this bound. -/
theorem decimal_depth {p b a U j : ℕ} (hp : p ≠ 0) (hb : b ≠ 0)
    (ha : a ≠ 0) (hU : U ≠ 0) (h : p*b = a*10^j*U)
    (a2 : ¬2 ∣ a) (U2 : ¬2 ∣ U) (a5 : ¬5 ∣ a) (U5 : ¬5 ∣ U) :
    min (padicValNat 2 p) (padicValNat 5 p) =
      j - max (padicValNat 2 b) (padicValNat 5 b) := by
  have localVal (l : ℕ) [Fact l.Prime] (base : padicValNat l 10 = 1)
      (h₁ : ¬ l ∣ a) (h₂ : ¬ l ∣ U) :
      padicValNat l p + padicValNat l b = j := by
    have ht : 10^j ≠ (0:ℕ) := by positivity
    have eq := congrArg (padicValNat l) h
    simpa only [padicValNat.mul hp hb,
      padicValNat.mul (mul_ne_zero ha ht) hU, padicValNat.mul ha ht,
      padicValNat.pow j (by decide : (10:ℕ) ≠ 0),
      padicValNat.eq_zero_of_not_dvd h₁, padicValNat.eq_zero_of_not_dvd h₂,
      base, zero_add, add_zero, mul_one] using eq
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ten (l : ℕ) [Fact l.Prime] :
      padicValNat l 10 = padicValNat l 2 + padicValNat l 5 :=
    padicValNat.mul (by decide : (2:ℕ) ≠ 0) (by decide : (5:ℕ) ≠ 0)
  have atTwo := localVal 2 (by rw [ten, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd (by decide : ¬2∣5)]) a2 U2
  have atFive := localVal 5 (by rw [ten, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd (by decide : ¬5∣2)]) a5 U5
  omega

/-- A nonintegral rational point lying within the error of its primitive
parent edge forces the denominator needed in the decimal depth test. -/
theorem parent_gap_forces_denominator {a p : ℤ} {D N : ℕ}
    (hD : 0 < D) (hN : 0 < N) (hdiff : p*(D:ℤ) ≠ a)
    (close : |(p:ℝ)-(a:ℝ)/D| ≤ 10/(9*(N:ℝ))) :
    9*N ≤ 10*D := by
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hi : 1 ≤ |p*(D:ℤ)-a| := Int.one_le_abs (sub_ne_zero.mpr hdiff)
  have hr : (1:ℝ) ≤ |(p:ℝ)*D-a| := by exact_mod_cast hi
  have scale : |(p:ℝ)*D-a| = |(p:ℝ)-a/D| * D := by
    have he : (p:ℝ)*D-a = (p-a/D)*D := by field_simp
    rw [he, abs_mul, abs_of_pos hD']
  rw [scale] at hr
  have hb := hr.trans (mul_le_mul_of_nonneg_right close hD'.le)
  have hx : (1:ℝ) ≤ (10*D)/(9*N) := by
    convert hb using 1
    ring
  have := (le_div_iff₀ (by positivity : (0:ℝ) < 9*N)).mp hx
  exact_mod_cast (show (9:ℝ)*N ≤ 10*D by linarith)

end DecimalBlocks.PrimeWindowShortSquareclasses
