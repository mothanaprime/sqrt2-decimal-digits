import DecimalBlocks.WordSumTriples

namespace DecimalBlocks.ExactWordSumCarry

open WordSumTriples WordLibrarySums

noncomputable def state (x : ℝ) (n i j k l : ℕ) (z : ℤ) : ℤ :=
  ⌊(10:ℝ)^(i+n)*x⌋ + ⌊(10:ℝ)^(j+n)*x⌋ -
    (⌊(10:ℝ)^(k+n)*x⌋ + ⌊(10:ℝ)^(l+n)*x⌋) - (10:ℤ)^n*z

noncomputable def tailDiff (x : ℝ) (n i j k l : ℕ) : ℝ :=
  tail x n i + tail x n j - (tail x n k + tail x n l)

theorem state_eq_phase_sub_tails (x : ℝ) (n i j k l : ℕ) (z : ℤ) :
    (state x n i j k l z : ℝ) =
      (10:ℝ)^n*((frequency i j k l:ℝ)*x-z) - tailDiff x n i j k l := by
  simp only [state, tailDiff, tail, Int.fract, frequency, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add]
  ring

theorem collision_iff_dvd_state (x : ℝ) (n i j k l : ℕ) (z : ℤ) :
    (cell x n i + cell x n j ≡ cell x n k + cell x n l [ZMOD (10:ℤ)^n]) ↔
      (10:ℤ)^n ∣ state x n i j k l z := by
  let b : ℤ := ⌊(10:ℝ)^i*x⌋ + ⌊(10:ℝ)^j*x⌋ - (⌊(10:ℝ)^k*x⌋ + ⌊(10:ℝ)^l*x⌋) - z
  have id : state x n i j k l z =
      cell x n i + cell x n j - (cell x n k + cell x n l) + (10:ℤ)^n*b := by
    simp only [state,b,cell_eq_block,radixBlock,Nat.cast_ofNat]
    ring
  rw [Int.modEq_iff_dvd]
  constructor <;> rintro ⟨v,hv⟩
  · exact ⟨b-v,by linear_combination id - hv⟩
  · exact ⟨b-v,by linear_combination id - hv⟩

/-- At a positive precision, anchoring at a nearest integer makes a modular
collision equivalent to zero signed error. -/
theorem collision_iff_zero {x : ℝ} {n i j k l : ℕ} {z : ℤ} (hn : 1 ≤ n)
    (nearest : |(frequency i j k l:ℝ)*x-z| ≤ 1/2) :
    (cell x n i + cell x n j ≡ cell x n k + cell x n l [ZMOD (10:ℤ)^n]) ↔
      state x n i j k l z = 0 := by
  rw [collision_iff_dvd_state x n i j k l z]
  refine ⟨?_,fun h => by simp [h]⟩
  rintro ⟨v,hv⟩
  have D : (10:ℝ) ≤ 10^n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hn
  have bounds (a : ℕ) : 0 ≤ tail x n a ∧ tail x n a < 1 :=
    ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have terr : |tailDiff x n i j k l| < 2 := by
    rw [abs_lt]; dsimp [tailDiff]
    obtain ⟨_,_⟩ := bounds i; obtain ⟨_,_⟩ := bounds j
    obtain ⟨_,_⟩ := bounds k; obtain ⟨_,_⟩ := bounds l
    constructor <;> linarith
  have phase : |(10:ℝ)^n*((frequency i j k l:ℝ)*x-z)| ≤ 10^n*(1/2:ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 10^n)]
    exact mul_le_mul_of_nonneg_left nearest (by positivity)
  have small : |(state x n i j k l z:ℝ)| < 10^n := by
    rw [state_eq_phase_sub_tails]
    apply (abs_sub _ _).trans_lt
    linarith
  have castEq : (state x n i j k l z:ℝ) = (10:ℝ)^n*v := by exact_mod_cast hv
  rw [castEq,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 10^n)] at small
  have av : |(v:ℝ)| < 1 := (mul_lt_mul_left (by positivity : (0:ℝ) < 10^n)).mp
    (by simpa using small)
  have az : |v| < 1 := by exact_mod_cast av
  rw [abs_lt] at az
  simp [show v=0 by omega] at hv
  exact hv

/-- The signed four-tail floor is the precise carry, including negative phases. -/
theorem collision_iff_equal_floors {x : ℝ} {n i j k l : ℕ} {z : ℤ} (hn : 1 ≤ n)
    (nearest : |(frequency i j k l:ℝ)*x-z| ≤ 1/2) :
    (cell x n i + cell x n j ≡ cell x n k + cell x n l [ZMOD (10:ℤ)^n]) ↔
      ⌊(10:ℝ)^n*((frequency i j k l:ℝ)*x-z)⌋ = ⌊tailDiff x n i j k l⌋ := by
  rw [collision_iff_zero hn nearest]
  have id := state_eq_phase_sub_tails x n i j k l z
  rw [show (10:ℝ)^n*((frequency i j k l:ℝ)*x-z) =
    tailDiff x n i j k l + state x n i j k l z by linarith,Int.floor_add_intCast]
  omega

/-- Extending all four actual windows by h digits updates the signed error
by their four ordinary appended integer blocks. -/
theorem state_append (x : ℝ) (n h i j k l : ℕ) (z : ℤ) :
    state x (n+h) i j k l z = (10:ℤ)^h*state x n i j k l z +
      (cell x h (i+n) + cell x h (j+n) - (cell x h (k+n) + cell x h (l+n))) := by
  simp only [state,cell_eq_block,radixBlock,Nat.cast_ofNat,Nat.add_assoc,
    pow_add (10:ℤ)]
  ring

/-- The lower integer endpoint of the accepted interval is a four-valued
carry. The next digit of the four-power phase and four actual digits update it. -/
theorem tail_carry_step (x : ℝ) (n i j k l : ℕ) (z : ℤ) :
    let R := (10:ℝ)^n*((frequency i j k l:ℝ)*x-z)
    let g := cell x 1 (i+n) + cell x 1 (j+n) - (cell x 1 (k+n) + cell x 1 (l+n))
    ⌊tailDiff x (n+1) i j k l⌋ = 10*⌊tailDiff x n i j k l⌋ +
      ⌊10*Int.fract R⌋ - g := by
  dsimp only
  let T := tailDiff x n i j k l
  let R := (10:ℝ)^n*((frequency i j k l:ℝ)*x-z)
  let g := cell x 1 (i+n) + cell x 1 (j+n) - (cell x 1 (k+n) + cell x 1 (l+n))
  have en : (state x n i j k l z:ℝ) = R - T := state_eq_phase_sub_tails ..
  have frac : Int.fract R = Int.fract T := by
    rw [show R=T+state x n i j k l z by linarith,Int.fract_add_intCast]
  have ep := state_eq_phase_sub_tails x (n+1) i j k l z
  have step : (state x (n+1) i j k l z:ℝ) = 10*state x n i j k l z + (g:ℝ) := by
    exact_mod_cast (by simpa [g] using state_append x n 1 i j k l z :
      state x (n+1) i j k l z = 10*state x n i j k l z + g)
  rw [pow_succ] at ep
  have tails : tailDiff x (n+1) i j k l = 10*T-(g:ℝ) := by
    dsimp [R] at en
    linear_combination ep - step - 10*en
  change ⌊tailDiff x (n+1) i j k l⌋ = 10*⌊T⌋ + ⌊10*Int.fract R⌋ - g
  rw [tails,Int.floor_sub_intCast,frac]
  have split : (10:ℝ)*T = 10*Int.fract T + ((10*⌊T⌋:ℤ):ℝ) := by
    simp only [Int.fract, Int.cast_mul, Int.cast_ofNat]
    ring
  rw [split,Int.floor_add_intCast]
  omega

private theorem digit_bounds (x : ℝ) (i : ℕ) : 0 ≤ cell x 1 i ∧ cell x 1 i ≤ 9 := by
  dsimp [cell]
  rw [pow_one]
  constructor
  · exact Int.floor_nonneg.mpr (mul_nonneg (by norm_num) (Int.fract_nonneg _))
  · have lt : ⌊(10:ℝ)*Int.fract (10^i*x)⌋ < 10 := Int.floor_lt.mpr (by
      change 10 * Int.fract ((10:ℝ)^i*x) < (10:ℝ)
      linarith only [Int.fract_lt_one ((10:ℝ)^i*x)])
    omega

/-- A signed discrepancy of magnitude at least two can never return to zero
at any higher precision. This holds for every real x and fixed anchor z. -/
theorem permanent_separation (x : ℝ) (n i j k l : ℕ) (z : ℤ)
    (far : 2 ≤ |state x n i j k l z|) (h : ℕ) :
    2 ≤ |state x (n+h) i j k l z| := by
  induction h with
  | zero => simpa using far
  | succ h ih =>
    rw [show n+(h+1)=(n+h)+1 by omega,state_append,pow_one]
    obtain ⟨_,_⟩ := digit_bounds x (i+(n+h))
    obtain ⟨_,_⟩ := digit_bounds x (j+(n+h))
    obtain ⟨_,_⟩ := digit_bounds x (k+(n+h))
    obtain ⟨_,_⟩ := digit_bounds x (l+(n+h))
    rw [le_abs] at ih ⊢
    omega

end DecimalBlocks.ExactWordSumCarry
