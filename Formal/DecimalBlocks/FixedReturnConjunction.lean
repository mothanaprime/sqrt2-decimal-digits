import DecimalBlocks.ShiftedSevenCenters
import Mathlib.Tactic

namespace DecimalBlocks.FixedReturnConjunction

open ShiftedSevenCenters

/-- Intersect balls with their outer endpoints on the two different sides. -/
theorem interval_intersection (a b l r y : ℝ) (hl : 2*l ≤ a+b) (hr : a+b ≤ 2*r) :
    (a<y ∧ y<b) ↔ |y-l|<b-l ∧ |y-r|<r-a := by
  rw [abs_lt, abs_lt]
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨_,hi⟩,⟨lo,_⟩⟩
    exact ⟨by linarith, by linarith⟩

/-- Two positive circle tests intersect in exactly the intended open arc.
The width condition eliminates a second overlap around the other side. -/
theorem circle_intersection (a b l r y : ℝ) (hl : 2*l ≤ a+b) (hr : a+b ≤ 2*r)
    (width : b-a ≤ 1) (gap : 2*(r-l)+(b-a) ≤ 1) :
    (∃ i : ℤ, a<y-i ∧ y-i<b) ↔
      (∃ i : ℤ, |y-l-i|<b-l) ∧ (∃ j : ℤ, |y-r-j|<r-a) := by
  constructor
  · rintro ⟨i,lo,hi⟩
    obtain ⟨h₁,h₂⟩ := (interval_intersection a b l r (y-i) hl hr).mp ⟨lo,hi⟩
    exact ⟨⟨i,by simpa [sub_right_comm] using h₁⟩,⟨i,by simpa [sub_right_comm] using h₂⟩⟩
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    rcases abs_lt.mp hi with ⟨i₁,i₂⟩
    rcases abs_lt.mp hj with ⟨j₁,j₂⟩
    have ih : (i : ℝ) < j + 1 := by linarith
    have jh : (j : ℝ) < i + 1 := by linarith
    have iz : i < j + 1 := by exact_mod_cast ih
    have jz : j < i + 1 := by exact_mod_cast jh
    have same : i=j := by omega
    subst j
    exact ⟨i,by linarith,by linarith⟩

/-- Two consecutive center-sum phases cannot both lie within 1/22 of 1/2. -/
theorem away_in_two (u v : ℝ) (z : ℤ) (relation : 10*u-v=z+1/2) :
    1/22 ≤ |u| ∨ 1/22 ≤ |v| := by
  by_contra! near
  obtain ⟨ul,uh⟩ := abs_lt.mp near.1
  obtain ⟨vl,vh⟩ := abs_lt.mp near.2
  have neg : (z:ℝ)<0 := by linarith
  have low : (-1:ℝ)<z := by linarith
  have neg' : z<(0:ℤ) := by exact_mod_cast neg
  have low' : (-1:ℤ)<z := by exact_mod_cast low
  omega

/-- Distances to a point and to its antipode sum to one half on the circle. -/
theorem antipodal_local (v : ℝ) (h : |v|≤1/2) :
    abs (1/2-abs v) = 1/2-abs v := abs_of_nonneg (by linarith)

/-- Reflected inputs give identical translated absolute returns, even after any slope. -/
theorem reflected_test (x c v r : ℝ) :
    (∃ z : ℤ, |v*((2*c-x)-c)-z|<r) ↔ ∃ z : ℤ, |v*(x-c)-z|<r := by
  constructor <;> rintro ⟨z,h⟩ <;> refine ⟨-z,?_⟩ <;> push_cast
  · rw [show v*(x-c)- -(z:ℝ) = -(v*((2*c-x)-c)-(z:ℝ)) by ring, abs_neg]
    exact h
  · rw [show v*((2*c-x)-c)- -(z:ℝ) = -(v*(x-c)-(z:ℝ)) by ring, abs_neg]
    exact h

/-- Digit seven equals a conjunction of two actual homogeneous returns at fixed phases. -/
theorem seven_iff_two_fixed_hits (x : ℝ) (n : ℕ)
    (endpoint : Int.fract ((10:ℝ)^n*x) ≠ 7/10) :
    radixBlock 10 n 1 x = 7 ↔ Hit x (6/9) (2/15) n ∧ Hit x (7/9) (7/90) n := by
  obtain ⟨u,hu⟩ := PeriodicTargets.cycle (t:=6/9) (P:=1) (a:=6) (by norm_num) n
  obtain ⟨v,hv⟩ := PeriodicTargets.cycle (t:=7/9) (P:=1) (a:=7) (by norm_num) n
  rw [one_mul] at hu hv
  rw [hit_iff hu (by norm_num) (by norm_num), hit_iff hv (by norm_num) (by norm_num),
      abs_lt, abs_lt, radixBlock_eq_floor_fract, pow_one, Int.floor_eq_iff]
  push_cast
  constructor
  · rintro ⟨lo,hi⟩
    have strict : 7/10 < Int.fract ((10:ℝ)^n*x) :=
      lt_of_le_of_ne (by linarith) (Ne.symm endpoint)
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨_,hi⟩,⟨lo,_⟩⟩
    exact ⟨by linarith,by linarith⟩

/-- The nominal reflected center of a decimal cylinder never has precisely fixed phase. -/
theorem nominal_separation (j w m : ℤ) : 9*(2*w+1) ≠ m*(2*j) := by
  intro h
  have bad : 2*(9*w-j*m)+9=0 := by linarith only [h]
  omega

/-- At equality the upper greedy tail consists of ones, so w is 11...10.
The lower-greedy case is obtained by complementing the word. -/
theorem exceptional_word_gap (B w : ℤ) (size : 100 ≤ B) (digits : 9*w=B-10) (m : ℤ) :
    1 < |9*(2*w+1)-m*B| := by
  have id : 9*(2*w+1)-m*B=(2-m)*B-11 := by linarith only [digits]
  rw [id]
  rcases le_or_gt m 1 with h|h
  · have large : B ≤ (2-m)*B := by nlinarith only [mul_nonneg (show 0 ≤ 1-m by omega) (show 0 ≤ B by omega)]
    rw [abs_of_nonneg (by omega)]
    omega
  · have small : (2-m)*B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    rw [abs_of_nonpos (by omega)]
    omega

end DecimalBlocks.FixedReturnConjunction
