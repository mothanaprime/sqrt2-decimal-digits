import DecimalBlocks.ShortLagShallow
import Mathlib.Data.Real.Irrational
import Mathlib.Data.ZMod.Basic

namespace DecimalBlocks.QuadraticRepeatUnits

/-- Before division by 2s the three summands of the unit equation are
-(q+(T-1)s), q-(T-1)s, and 2sT. All proper subsums are nonzero. -/
theorem nondegenerate_row {s : ℝ} (hs : Irrational s) (q T : ℚ) (hT : 1<T) :
    let a := -((q:ℝ) + ((T:ℝ)-1)*s)
    let b := (q:ℝ) - ((T:ℝ)-1)*s
    let c := 2*s*(T:ℝ)
    a+b+c = 2*s ∧ a≠0 ∧ b≠0 ∧ c≠0 ∧ a+b≠0 ∧ a+c≠0 ∧ b+c≠0 := by
  dsimp only
  have neq (r : ℚ) (h : r ≠ 0) : (q:ℝ) ≠ (r:ℝ)*s := ((hs.ratCast_mul h).ne_rat q).symm
  have h₁ := neq (1-T) (by linarith)
  have h₂ := neq (T-1) (by linarith)
  have h₃ := neq (T+1) (by linarith)
  have h₄ := neq (-(T+1)) (by linarith)
  push_cast at h₁ h₂ h₃ h₄
  have hT' : (1:ℝ) < T := by exact_mod_cast hT
  have p : 2*s*(T:ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hs.ne_zero) (by linarith)
  have ds : -2*((T:ℝ)-1)*s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) hs.ne_zero
  refine ⟨by ring, ?_, ?_, p, ?_, ?_, ?_⟩ <;> intro h
  · apply h₁; linarith only [h]
  · apply h₂; linarith only [h]
  · apply ds; linarith only [h]
  · apply h₃; linarith only [h]
  · apply h₄; linarith only [h]

/-- For all pairs from a repeated word, every modulus below the number of
occurrences at which 2 has a root divides at least one pair norm. -/
theorem some_pair_norm_zero {m q : ℕ} [NeZero q] (hm : q<m) (r : ZMod q)
    (hr : r^2=2) (A B : Fin m → ZMod q) :
    ∃ i j : Fin m, i≠j ∧ (A j-A i)^2 - 2*(B j-B i)^2 = 0 := by
  obtain ⟨i,j,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => A i-r*B i) (by simpa using hm)
  have eq : A j-A i = r*(B j-B i) := by linear_combination -he
  exact ⟨i,j,ne,by rw [eq,mul_pow,hr,sub_self]⟩

/-- An integral quadratic norm alone supplies one inverse power of Q. -/
theorem norm_size {u Q : ℤ} (nonzero : u^2-2*Q^2 ≠ 0) :
    1 ≤ |(u:ℝ)-Real.sqrt 2*Q| * |(u:ℝ)+Real.sqrt 2*Q| := by
  rw [←abs_mul]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  rw [show ((u:ℝ)-Real.sqrt 2*Q)*((u:ℝ)+Real.sqrt 2*Q) = (u:ℝ)^2 - 2*(Q:ℝ)^2 by
    linear_combination -(Q:ℝ)^2 * hs]
  exact_mod_cast (show 1 ≤ |u^2-2*Q^2| by have := abs_pos.mpr nonzero; omega)

end DecimalBlocks.QuadraticRepeatUnits
