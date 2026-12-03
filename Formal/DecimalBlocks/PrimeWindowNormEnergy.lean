import DecimalBlocks.PrimeWindowSpreadEdges

namespace DecimalBlocks.PrimeWindowNormEnergy

open Finset

/-- A leading sum divisible by the precision of its smallest endpoint is
exactly zero if the sum of all discarded corrections is smaller. -/
theorem marker_zero {b n : ℤ} (hb : 0 < b) (div : b ∣ n) (small : |n| < b) :
    n = 0 := by
  by_contra hn
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr div)
  have h' : (b.natAbs:ℤ) ≤ (n.natAbs:ℤ) := by exact_mod_cast le
  simp only [Int.natCast_natAbs, abs_of_pos hb] at h'
  omega

/-- Distinct small subsets cannot encode the same sum after common labels
have been removed, when every disjoint short signed relation is forbidden. -/
theorem decode_subset {ι : Type*} [DecidableEq ι] (w : ι → ℤ) (h : ℕ)
    (free : ∀ a b : Finset ι, a.card + b.card ≤ 2*h → Disjoint a b →
      (∑ i ∈ a, w i) = (∑ i ∈ b, w i) → a = ∅ ∧ b = ∅)
    (u v : Finset ι) (hu : u.card ≤ h) (hv : v.card ≤ h)
    (eq : (∑ i ∈ u, w i) = ∑ i ∈ v, w i) : u = v := by
  have decomp (a b : Finset ι) :
      (∑ i ∈ a \ b, w i) + (∑ i ∈ a ∩ b, w i) = ∑ i ∈ a, w i := by
    rw [← sum_union (disjoint_sdiff_inter a b), sdiff_union_inter]
  have s1 := decomp u v
  have s2 := decomp v u
  rw [inter_comm v u] at s2
  have eq' : (∑ i ∈ u \ v, w i) = ∑ i ∈ v \ u, w i := by omega
  have card1 := card_le_card (sdiff_subset : u \ v ⊆ u)
  have card2 := card_le_card (sdiff_subset : v \ u ⊆ v)
  have dj : Disjoint (u \ v) (v \ u) := by
    apply disjoint_left.mpr
    intro i h1 h2
    exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  obtain ⟨empty1,empty2⟩ := free (u \ v) (v \ u) (by omega) dj eq'
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp empty1)
    (sdiff_eq_empty_iff_subset.mp empty2)

/-- Counting all repeated labels and the smaller signed singleton class uses
at most half as many free labels as there are tuple positions. -/
theorem shape_budget {h p n t : ℕ} (positions : 2*t+p+n ≤ 2*h) :
    t+min p n ≤ h := by omega

/-- Separate residue classes of exponents so that all multiplicity differences
are strictly smaller than the new base. Zero marker frequency then forces
multiplicity zero at every occupied endpoint, including intermediate gaps. -/
theorem marker_multiplicities {B : ℤ} (hB : 0 < B) (l : List ℤ)
    (small : ∀ x ∈ l, |x| < B)
    (zero : PrimeWindowSpreadEdges.positional B l = 0) : ∀ x ∈ l, x = 0 :=
  PrimeWindowSpreadEdges.positional_zero hB l small zero

/-- Inserting the second Fourier coordinate preserves the entire zero energy
whenever every zero sum already has zero endpoint marker. -/
theorem insert_marker {ι : Type*} (s : Finset ι) (n m : ι → ℤ)
    (forces : ∀ i ∈ s, n i = 0 → m i = 0) :
    s.filter (fun i => n i = 0) = s.filter (fun i => n i = 0 ∧ m i = 0) := by
  ext i
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2,forces i h.1 h.2⟩,fun h => ⟨h.1,h.2.1⟩⟩

/-- A shifted convolution is bounded by the unshifted square energy when
both translate sums are taken over a support large enough for their squares. -/
theorem shifted_energy {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (same : (∑ i ∈ s, (f i)^2) = ∑ i ∈ s, (g i)^2) :
    (∑ i ∈ s, f i*g i) ≤ ∑ i ∈ s, (f i)^2 := by
  have h : (∑ i ∈ s, 2*(f i*g i)) ≤ ∑ i ∈ s, ((f i)^2+(g i)^2) := by
    apply sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (f i-g i)]
  rw [← mul_sum, sum_add_distrib, ← same] at h
  linarith

/-- The exact truncated first moment differs from the auxiliary frequency by
one lower-order monomial on each of the long rows, in every algebraic degree. -/
theorem truncated_frequency {ι : Type*} (s : Finset ι) (c T R : ι → ℤ) (u : ℕ)
    (zero : (∑ i ∈ s, c i*(T i)^u*(T i-R i)) = 0) :
    (∑ i ∈ s, c i*(T i)^(u+1)) = ∑ i ∈ s, c i*(T i)^u*R i := by
  have e : (∑ i ∈ s, c i*(T i)^(u+1)) - (∑ i ∈ s, c i*(T i)^u*R i) = 0 := by
    rw [← sum_sub_distrib, ← zero]
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  exact sub_eq_zero.mp e

/-- If both consecutive signed orbit distances stay in the narrow interval,
the integer carry vanishes. -/
theorem small_orbit_carry {b x y : ℝ} {z : ℤ} (hb : 0 ≤ b)
    (hx : (b+1)*|x| < 1) (hy : (b+1)*|y| < 1)
    (carry : (z:ℝ) = b*x-y) : z = 0 := by
  have hb1 : 0 < b+1 := by linarith
  have hx' : |x| < 1/(b+1) := (lt_div_iff₀ hb1).2 (by linarith only [hx])
  have hy' : |y| < 1/(b+1) := (lt_div_iff₀ hb1).2 (by linarith only [hy])
  have v : (|(z:ℝ)|) < 1 := by
    rw [carry]
    calc
      |b*x-y| ≤ |b*x|+|y| := abs_sub _ _
      _ < b*(1/(b+1)) + 1/(b+1) := by
        rw [abs_mul, abs_of_nonneg hb]
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx'.le hb) hy'
      _ = 1 := by field_simp
  have vi : |z| < (1:ℤ) := by exact_mod_cast v
  have both := abs_lt.mp vi
  omega

/-- For two unsigned positive truncated frequencies, their common sign and
frequency recover the same positive base, hence the original denominators. -/
theorem recover_denominator {u A B Q R : ℕ} (hu : 0 < u) (hA : 0 < A)
    (freq : A^u = B^u) (moment : A^(u-1)*Q = B^(u-1)*R) : Q = R := by
  have eq : A = B := (Nat.pow_left_inj hu.ne').mp freq
  subst B
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hA _) moment

end DecimalBlocks.PrimeWindowNormEnergy
