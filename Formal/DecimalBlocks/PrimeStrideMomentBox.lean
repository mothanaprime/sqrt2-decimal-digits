import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

namespace DecimalBlocks.PrimeStrideMomentBox

open Finset

/-- Reflecting the coordinates with negative coefficients preserves the
available relation size. Hence the number of possible outputs is at most
one plus the side length times the sum of absolute coefficient values. -/
theorem box_relation_of_width {m U : ℕ} (a : Fin m → ℤ)
    (more : (∑ i, (a i).natAbs)*U + 1 < (U+1)^m) :
    ∃ n : Fin m → ℤ, n ≠ 0 ∧ (∀ i, |n i| ≤ (U : ℤ)) ∧ ∑ i, a i * n i = 0 := by
  let score (v : Fin m → Fin (U+1)) := ∑ i, (a i).natAbs * (v i).val
  have score_bound (v : Fin m → Fin (U+1)) : score v ≤ (∑ i, (a i).natAbs)*U := by
    rw [sum_mul]
    exact sum_le_sum fun i _ =>
      Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (v i).isLt)
  let bucket (v : Fin m → Fin (U+1)) : Fin ((∑ i, (a i).natAbs)*U + 1) :=
    ⟨score v, Nat.lt_succ_of_le (score_bound v)⟩
  obtain ⟨v,w,hvw,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket (by simpa using more)
  have same_score : score v = score w := congrArg Fin.val heq
  let diff (i : Fin m) : ℤ := ((v i).val : ℤ) - (w i).val
  let n (i : Fin m) : ℤ := if 0 ≤ a i then diff i else -diff i
  have mag (i : Fin m) : |n i| = |diff i| := by
    dsimp [n]
    split_ifs <;> simp
  have term (i : Fin m) : a i * n i = ((a i).natAbs : ℤ) * diff i := by
    rw [Int.natCast_natAbs]
    dsimp [n]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      ring
  refine ⟨n, ?_, ?_, ?_⟩
  · intro zero
    apply hvw
    funext i
    apply Fin.ext
    have hi : n i = 0 := congrFun zero i
    have hz : diff i = 0 := abs_eq_zero.mp (by simpa [hi] using (mag i).symm)
    dsimp [diff] at hz
    omega
  · intro i
    rw [mag,abs_le]
    have := (v i).isLt
    have := (w i).isLt
    dsimp [diff]
    omega
  · simp_rw [term, diff, mul_sub, sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact_mod_cast same_score

/-- For signed coefficients bounded by `A`, the usual box bound has no
factor two, since the score uses reflected coordinates. -/
theorem box_relation {m U A : ℕ} (a : Fin m → ℤ) (ha : ∀ i, |a i| ≤ (A : ℤ))
    (more : m*A*U + 1 < (U+1)^m) :
    ∃ n : Fin m → ℤ, n ≠ 0 ∧ (∀ i, |n i| ≤ (U : ℤ)) ∧ ∑ i, a i * n i = 0 := by
  have total : ∑ i, (a i).natAbs ≤ m*A := by
    calc
      _ ≤ ∑ _i : Fin m, A := by
        apply sum_le_sum
        intro i _
        exact_mod_cast (show ((a i).natAbs : ℤ) ≤ A by
          rw [Int.natCast_natAbs]
          exact ha i)
      _ = _ := by simp
  exact box_relation_of_width a
    ((Nat.add_le_add_right (Nat.mul_le_mul_right U total) 1).trans_lt more)

/-- A nonzero relation in the box is detected by a moment of order
strictly below the number of distinct evaluation nodes. -/
theorem exists_nonzero_moment {m : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (x n : Fin m → R) (distinct : Function.Injective x) (nonzero : n ≠ 0) :
    ∃ j : Fin m, ∑ i, n i * x i ^ j.val ≠ 0 := by
  by_contra! all_zero
  exact nonzero (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct all_zero)

end DecimalBlocks.PrimeStrideMomentBox
