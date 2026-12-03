import DecimalBlocks.WordSumCore

namespace DecimalBlocks.WordSumTriples

open Finset WordSumCore WordSumPaths WordLibrarySums

/-- Number of ordered decompositions `z = a+s` with a in A and s in S. -/
def reps {G : Type*} [AddCommGroup G] [DecidableEq G] (A S : Finset G) (z : G) : ℕ :=
  (revNeighbours (adjacent S) A z).card

/-- Counts incidences, not just sum classes, that have at least three representations. -/
theorem triple_mass_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A S Y : Finset G) (L : ℕ) (recover : WordSumCoreCount.PositiveRecovery S)
    (large : 2*A.card < L*(L+1)) :
    ∑ z ∈ Y.filter (fun z => 3 ≤ reps A S z), reps A S z ≤ 3*(L*A.card) := by
  apply WordLibrarySparseTransfer.inputs_with_three_representations
  intro T _
  have edges := partial_edge_bound A T S L recover large
  rwa [edgeCount_columns] at edges

/-- Fractional residue just after the n-digit word at j. -/
noncomputable def tail (x : ℝ) (n j : ℕ) := Int.fract ((10:ℝ)^(j+n)*x)

/-- A four-power frequency associated with two window pairs. -/
def frequency (i j k l : ℕ) : ℤ := 10^i+10^j-(10^k+10^l)

/-- The two independent errors below one half force equality of the integer labels. -/
theorem collision_of_short_return (x : ℝ) (n i j k l : ℕ) (z : ℤ)
    (ret : |(10:ℝ)^n*((frequency i j k l : ℝ)*x-z)| < 1/2)
    (carry : |tail x n i + tail x n j - (tail x n k + tail x n l)| ≤ 1/2) :
    (cell x n i + cell x n j) ≡ (cell x n k + cell x n l) [ZMOD (10:ℤ)^n] := by
  let u (v : ℕ) : ℤ := ⌊(10:ℝ)^(v+n)*x⌋
  let e : ℤ := u i + u j - (u k + u l) - (10:ℤ)^n*z
  have eq : (e:ℝ) = (10:ℝ)^n*((frequency i j k l:ℝ)*x-z) -
      (tail x n i + tail x n j - (tail x n k + tail x n l)) := by
    simp only [e, u, tail, Int.fract, frequency, Int.cast_sub, Int.cast_add,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add]
    ring
  have small : |(e:ℝ)| < 1 := by
    rw [eq]
    exact (abs_sub _ _).trans_lt (by linarith)
  have smallInt : |e| < 1 := by exact_mod_cast small
  have zero : e = 0 := by rw [abs_lt] at smallInt; omega
  have floors : u i + u j - (u k+u l) = (10:ℤ)^n*z := sub_eq_zero.mp zero
  simp only [cell_eq_block,radixBlock, Nat.cast_ofNat]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨⌊(10:ℝ)^i*x⌋+⌊(10:ℝ)^j*x⌋-(⌊(10:ℝ)^k*x⌋+⌊(10:ℝ)^l*x⌋)-z,?_⟩
  dsimp [u] at floors
  linear_combination -floors

/-- A norm test with no division, also valid for a negative sparse frequency. -/
theorem sqrt_two_norm_collision (n i j k l : ℕ) (z : ℤ)
    (hnorm : 2*(10:ℝ)^n*|((z^2-2*(frequency i j k l)^2 : ℤ):ℝ)| <
      |(z:ℝ)+(frequency i j k l:ℝ)*Real.sqrt 2|)
    (carry : |tail (Real.sqrt 2) n i + tail (Real.sqrt 2) n j -
      (tail (Real.sqrt 2) n k + tail (Real.sqrt 2) n l)| ≤ 1/2) :
    (cell (Real.sqrt 2) n i + cell (Real.sqrt 2) n j) ≡
    (cell (Real.sqrt 2) n k + cell (Real.sqrt 2) n l) [ZMOD (10:ℤ)^n] := by
  apply collision_of_short_return _ _ _ _ _ _ z _ carry
  set t : ℝ := (frequency i j k l:ℝ)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have normeq : ((z^2-2*(frequency i j k l)^2 : ℤ):ℝ) =
      -((t*Real.sqrt 2-z)*(z+t*Real.sqrt 2)) := by
    push_cast
    change (z:ℝ)^2-2*t^2 = _
    linear_combination t^2*hs
  rw [normeq,abs_neg,abs_mul] at hnorm
  have hn : 0 < |(z:ℝ)+t*Real.sqrt 2| :=
    lt_of_le_of_lt (by positivity) hnorm
  change |(10:ℝ)^n*(t*Real.sqrt 2-z)| < 1/2
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (10:ℝ)^n)]
  have h : (2*(10:ℝ)^n*|t*Real.sqrt 2-z|)*|z+t*Real.sqrt 2| <
      1*|z+t*Real.sqrt 2| := by simpa [mul_assoc] using hnorm
  have := (mul_lt_mul_right hn).mp h
  linarith

end DecimalBlocks.WordSumTriples
