import DecimalBlocks.RealDigits
import DecimalBlocks.PrimeStrideMoments
import Mathlib.Tactic

namespace DecimalBlocks.WordLibrarySums

open Finset

noncomputable def cell (x : ℝ) (n j : ℕ) : ℤ :=
  ⌊(10:ℝ)^n * Int.fract ((10:ℝ)^j*x)⌋

/-- The actual length-n decimal block, with arbitrary (including moving) starts. -/
theorem cell_eq_block (x : ℝ) (n j : ℕ) : cell x n j = radixBlock 10 j n x := by
  rw [radixBlock_eq_floor_fract]; rfl

/-- A modular collision among real word labels gives an approximation with
loss at most the l1 norm of the coefficients, here bounded by nine per term. -/
theorem sparse_approx {m : ℕ} (x : ℝ) (n : ℕ) (J : Fin m → ℕ) (d : Fin m → ℤ)
    (bound : ∀ i, |d i| ≤ 9)
    (collision : (10:ℤ)^n ∣ ∑ i, d i * cell x n (J i)) :
    ∃ z : ℤ, |((∑ i, d i * (10:ℤ)^(J i) : ℤ):ℝ)*x-z| ≤ (9*m:ℝ)/10^n := by
  let R : ℝ := 10^n
  have hR : 0<R := by dsimp [R]; positivity
  let X (i : Fin m) : ℝ := 10^(J i)*x
  let rem (i : Fin m) := Int.fract (R*Int.fract (X i))/R
  obtain ⟨k,hk⟩ := collision
  have hk' : (∑ i, (d i:ℝ)*(cell x n (J i):ℝ))/R=k := by
    apply (div_eq_iff hR.ne').mpr
    rw [mul_comm]
    dsimp [R]
    exact_mod_cast hk
  have total : (∑ i, (d i:ℝ)*(10:ℝ)^(J i)*x) =
      (∑ i, (d i:ℝ)*(⌊X i⌋:ℝ)) + (∑ i, (d i:ℝ)*(cell x n (J i):ℝ))/R +
        ∑ i, (d i:ℝ)*rem i := by
    rw [sum_div,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc]
    change (d i:ℝ)*X i = _
    have e1 : Int.fract (X i) = X i - ⌊X i⌋ := rfl
    have e2 : Int.fract (R*Int.fract (X i)) =
        R*Int.fract (X i) - (cell x n (J i):ℝ) := rfl
    dsimp only [rem]
    rw [e2, e1]
    field_simp only [hR.ne']
    ring
  rw [hk'] at total
  refine ⟨(∑ i, d i * ⌊X i⌋)+k,?_⟩
  have approx : ((∑ i, d i*(10:ℤ)^(J i):ℤ):ℝ)*x - (((∑ i, d i*⌊X i⌋)+k:ℤ):ℝ) =
      ∑ i, (d i:ℝ)*rem i := by
    push_cast
    rw [sum_mul]
    linarith only [total]
  rw [approx]
  calc |∑ i, (d i:ℝ)*rem i| ≤ ∑ i, |(d i:ℝ)*rem i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, (9:ℝ)/R := by
      apply sum_le_sum
      intro i _
      have di : |(d i:ℝ)| ≤ 9 := by exact_mod_cast bound i
      rw [abs_mul, abs_of_nonneg (show 0≤rem i from div_nonneg (Int.fract_nonneg _) hR.le)]
      have small : rem i ≤ 1/R := div_le_div_of_nonneg_right (Int.fract_lt_one _).le hR.le
      simpa [mul_one_div] using mul_le_mul di small
        (div_nonneg (Int.fract_nonneg _) hR.le) (by norm_num : (0:ℝ)≤9)
    _ = _ := by simp [R]; ring

/-- Digits in two vectors make the signed coefficients stay in [-9,9]. -/
theorem digit_sum_collision {m : ℕ} (x : ℝ) (n : ℕ) (J : Fin m → ℕ)
    (e f : Fin m → Fin 10)
    (collision : (∑ i, ((f i).val:ℤ)*cell x n (J i)) ≡
      (∑ i, ((e i).val:ℤ)*cell x n (J i)) [ZMOD (10:ℤ)^n]) :
    ∃ z : ℤ, |((∑ i, (((e i).val:ℤ)-(f i).val)*(10:ℤ)^(J i):ℤ):ℝ)*x-z| ≤ (9*m:ℝ)/10^n := by
  apply sparse_approx
  · intro i
    have he := (e i).isLt
    have hf := (f i).isLt
    rw [abs_le]
    omega
  · simpa only [sub_mul, sum_sub_distrib] using Int.modEq_iff_dvd.mp collision

noncomputable def residue {m : ℕ} (x : ℝ) (n : ℕ) (J : Fin m → ℕ)
    (e : Fin m → Fin 10) : ℤ := (∑ i, ((e i).val:ℤ)*cell x n (J i)) % 10^n

theorem injective_of_separation {m : ℕ} (x : ℝ) (n : ℕ) (J : Fin m → ℕ)
    (separated : ∀ e f : Fin m → Fin 10, e≠f → ∀ z : ℤ, (9*m:ℝ)/10^n <
      |((∑ i, (((e i).val:ℤ)-(f i).val)*(10:ℤ)^(J i):ℤ):ℝ)*x-z|) :
    Function.Injective (residue x n J) := by
  intro e f eq
  by_contra ne
  obtain ⟨z,hz⟩ := digit_sum_collision x n J e f eq.symm
  exact (not_lt_of_ge hz) (separated e f ne z)

private def weight {m : ℕ} (e : Fin m → Fin 10) : ℤ :=
  ∑ i, ((e i).val:ℤ)*(10:ℤ)^i.val

private theorem weight_succ {m : ℕ} (e : Fin (m+1) → Fin 10) :
    weight e = (e 0).val + 10*weight (fun i : Fin m => e i.succ) := by
  simp [weight,Fin.sum_univ_succ,pow_succ,Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc]

private theorem weight_bounds {m : ℕ} (e : Fin m → Fin 10) : 0 ≤ weight e ∧ weight e < 10^m := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    have h := ih (fun i : Fin m => e i.succ)
    have z := (e 0).isLt
    rw [weight_succ,pow_succ]
    omega

private theorem weight_injective (m : ℕ) : Function.Injective (@weight m) := by
  induction m with
  | zero => intro e f _; funext i; exact Fin.elim0 i
  | succ m ih =>
    intro e f eq
    rw [weight_succ,weight_succ] at eq
    have ea := (e 0).isLt
    have fa := (f 0).isLt
    have e0 : e 0 = f 0 := Fin.ext (by omega)
    have et : (fun i : Fin m => e i.succ) = (fun i : Fin m => f i.succ) := ih (by omega)
    exact funext (Fin.cases e0 (fun i => congrFun et i))

/-- For sqrt(2) one can take the windows starting at 0,1,...,m-1. -/
theorem sqrt_two_prefix_injective (m n : ℕ) (fits : 36*m*10^m < 10^n) :
    Function.Injective (residue (Real.sqrt 2) n (fun i : Fin m => i.val)) := by
  apply injective_of_separation
  intro e f ne z
  let t := weight e-weight f
  have nt : t ≠ 0 := by
    intro hz
    exact ne (weight_injective m (sub_eq_zero.mp hz))
  have small : |t| < 10^m := by
    have a := weight_bounds e
    have b := weight_bounds f
    dsimp [t]; rw [abs_lt]; omega
  have iid : (∑ i, (((e i).val:ℤ)-(f i).val)*(10:ℤ)^i.val) = t := by
    simp only [sub_mul, sum_sub_distrib]; rfl
  rw [iid]
  have g := PrimeStrideMoments.sqrt_two_gap (-z) t nt
  rw [Int.cast_neg,neg_add_eq_sub,mul_comm (Real.sqrt 2) (t:ℝ)] at g
  have small' : |(t:ℝ)| ≤ (10:ℝ)^m := by exact_mod_cast small.le
  have fits' : (36:ℝ)*m*10^m < 10^n := by exact_mod_cast fits
  by_contra! h
  have hR : 0 < (10:ℝ)^n := by positivity
  have big : 1 ≤ (4*(10:ℝ)^m)*(9*m/10^n) := g.trans
    (mul_le_mul (by linarith : 4*|(t:ℝ)|≤4*(10:ℝ)^m) h (abs_nonneg _) (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ hR] at big
  nlinarith

end DecimalBlocks.WordLibrarySums
