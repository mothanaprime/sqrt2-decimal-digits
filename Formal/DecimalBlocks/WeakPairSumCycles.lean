import DecimalBlocks.RealDigits
import Mathlib.Tactic

namespace DecimalBlocks.WeakPairSumCycles

/-- Long division starting at remainder v. -/
def nines (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, v => (if 10*v/q=9 then 1 else 0) + nines q n (10*v%q)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem orbit81 : ∀ v : Fin 81, v.val%3 ≠ 0 → nines 81 9 v.val = 1 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem orbit729 : ∀ v : Fin 729, v.val%3 ≠ 0 → nines 729 81 v.val = 8 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem orbit3969 : ∀ k : Fin 441,
    7 ≤ nines 3969 126 (4+9*k.val) ∧ 7 ≤ nines 3969 126 (7+9*k.val) := by decide

theorem seven_orbit_lower {v : ℕ} (hv : v<3969) (allowed : v%9=4 ∨ v%9=7) :
    7 ≤ nines 3969 126 v := by
  let k : Fin 441 := ⟨v/9,by omega⟩
  rcases allowed with h|h
  · have hv' : v=4+9*k.val := by dsimp [k]; omega
    simpa only [←hv'] using (orbit3969 k).1
  · have hv' : v=7+9*k.val := by dsimp [k]; omega
    simpa only [←hv'] using (orbit3969 k).2

theorem square_classes_seven (b : Fin 10) (edge : b.val+7<10 ∨ 7≤b.val)
    (nonzero : b.val%3≠0) : (-(5:ℤ)*(b.val:ℤ)^2)%9=4 ∨
      (-(5:ℤ)*(b.val:ℤ)^2)%9=7 := by
  fin_cases b <;> norm_num at *

private theorem shift_digit (q v n : ℕ) (hq : 0<q) :
    10^(n+1)*(10*v%q)/q%10 = 10^(n+2)*v/q%10 := by
  have he : 10^(n+2)*v =
      q*(10^(n+1)*(10*v/q)) + 10^(n+1)*(10*v%q) := by
    calc
      _ = 10^(n+1)*(10*v) := by ring
      _ = 10^(n+1)*((10*v)%q+q*(10*v/q)) :=
        congrArg (fun s : ℕ => 10^(n+1)*s) (Nat.mod_add_div (10*v) q).symm
      _ = _ := by ring
  rw [he,Nat.mul_add_div hq]
  have hm : 10^(n+1)*(10*v/q) = 10*(10^n*(10*v/q)) := by ring
  rw [hm]; omega

theorem nines_eq_digits (q n v : ℕ) (hq : 0<q) (hv : v<q) :
    nines q n v = ∑ i ∈ Finset.range n, if 10^(i+1)*v/q%10=9 then 1 else 0 := by
  induction n generalizing v with
  | zero => simp [nines]
  | succ n ih =>
    rw [nines, ih _ (Nat.mod_lt _ hq), Finset.sum_range_succ']
    have ds : 10*v/q<10 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
    simp only [Nat.zero_add, pow_one, Nat.mod_eq_of_lt ds, shift_digit q v _ hq]
    rw [Nat.add_comm]

theorem real_digit (q v n : ℕ) :
    decimalDigit ((v:ℝ)/(q:ℝ)) n = 10^(n+1)*v/q%10 := by
  unfold decimalDigit decimalPrefix
  rw [show (10:ℝ)^(n+1)*((v:ℝ)/q) = ((10^(n+1)*v:ℕ):ℝ)/q by push_cast; ring,
    Nat.floor_div_natCast,Nat.floor_natCast]

/-- Applied directly to the fractional part after the first digit at Δ=7. -/
theorem seven_real_digits {v : ℕ} (hv : v < 3969) (allowed : v%9=4 ∨ v%9=7) :
    7 ≤ ∑ n ∈ Finset.range 126, if decimalDigit ((v:ℝ)/3969) n=9 then 1 else 0 := by
  have h := seven_orbit_lower hv allowed
  rw [nines_eq_digits 3969 126 v (by decide) hv] at h
  simpa only [show (3969:ℝ) = ((3969:ℕ):ℝ) by norm_num,real_digit] using h

theorem numerator_mod_nine (J b : ℤ) (square : J%9=(-b^2)%9) :
    (5*J%3969)%9 = (-5*b^2)%9 := by omega

/-- Data for stripping all powers of 2 and 5 from 162*Δ². Each entry
means (discarded digits, remaining denominator, numerator multiplier). -/
def strip (i : Fin 8) : ℕ × ℕ × ℕ :=
  ![(1,81,5),(3,81,125),(1,729,5),(5,81,3125),
    (2,81,2),(3,729,125),(1,3969,5),(7,81,78125)] i

theorem strip_exact : ∀ i : Fin 8,
    10^(strip i).1*(strip i).2.1 = 162*(i.val+1)^2*(strip i).2.2 ∧
    (strip i).2.2%3 ≠ 0 := by decide

end DecimalBlocks.WeakPairSumCycles
