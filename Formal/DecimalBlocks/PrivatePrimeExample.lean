import DecimalBlocks.PellLagCounts

namespace DecimalBlocks.PrivatePrimeExample

open PellLagCounts

def numerator : ℕ :=
  14142135623730950488016887242096980785696717339555918358671748578218600574922991818831999966328342550670400471576644508142209510170973044484868479957153127401835201734439

def denominator (i : ℕ) : ℕ := 10^i*(10^43-1)

def absNorm : ℕ := ((numerator : ℤ)^2 - 2*(denominator 126 : ℤ)^2).natAbs

noncomputable def point (i : ℕ) : ℝ := Real.sqrt 2 * denominator i

private theorem times_ten (i : ℕ) : point (i+1) = 10*point i := by
  unfold point denominator
  push_cast
  rw [pow_succ]
  ring

/-- The two integer square comparisons enclose the signed error between
76 and 77 millionths. -/
theorem error_interval :
    76 < 1000000*(point 126-numerator) ∧
    1000000*(point 126-numerator) < 77 := by
  have lo : (1000000*numerator + 76)^2 <
      2*(1000000*denominator 126)^2 := by decide
  have hi : 2*(1000000*denominator 126)^2 <
      (1000000*numerator + 77)^2 := by decide
  have lor : (1000000*(numerator : ℝ)+76)^2 <
      2*(1000000*(denominator 126 : ℝ))^2 := by exact_mod_cast lo
  have hir : 2*(1000000*(denominator 126 : ℝ))^2 <
      (1000000*(numerator : ℝ)+77)^2 := by exact_mod_cast hi
  have sq : (1000000*point 126)^2 =
      2*(1000000*(denominator 126 : ℝ))^2 := by
    unfold point
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hn : 0 ≤ 1000000*point 126 := by unfold point; positivity
  rw [← sq] at lor hir
  have lower := (sq_lt_sq₀ (by positivity) hn).mp lor
  have upper := (sq_lt_sq₀ hn (by positivity)).mp hir
  constructor <;> linarith

private theorem away_between {x r : ℝ} (a : ℤ)
    (lower : (a : ℝ)+r ≤ x) (upper : x ≤ (a : ℝ)+1-r) : ¬Near x r := by
  rintro ⟨b,hb⟩
  rw [abs_lt] at hb
  rcases le_or_gt b a with le | gt
  · have hr : (b : ℝ) ≤ a := by exact_mod_cast le
    linarith
  · have hr : (a : ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    linarith

/-- At k=4 the horizon is 100, the integer tenth root is 2 and 43 is an
admissible prime stride with t=1. -/
theorem admissible_stride :
    Nat.sqrt (10^4) = 100 ∧ (2:ℕ)^10 ≤ 10^4 ∧ (10:ℕ)^4 < 3^10 ∧
    Nat.Prime 43 ∧ (100:ℕ)/(2*2) < 43 ∧ 43 ≤ (100:ℕ)/2 ∧
    127+43 < (10:ℕ)^4 := by norm_num

/-- The displayed row is fully reduced and isolated at radius 10⁻⁴.
Its absolute norm has the proper divisor 68767. -/
theorem isolated_composite :
    Near (point 126) (1/10000) ∧ ¬Near (point 125) (1/10000) ∧
    ¬Near (point 127) (1/10000) ∧ numerator.Coprime (denominator 126) ∧
    68767 ∣ absNorm ∧ 68767 < absNorm ∧ ¬absNorm.Prime := by
  obtain ⟨lo,hi⟩ := error_interval
  have prev : point 126 = 10*point 125 := times_ten 125
  have succ : point 127 = 10*point 126 := times_ten 126
  have last : numerator = 10*(numerator / 10)+9 := by decide
  have lastR : (numerator : ℝ) = 10*((numerator / 10 : ℕ) : ℝ)+9 := by
    exact_mod_cast last
  have hd : 68767 ∣ absNorm := by decide
  have hlt : 68767 < absNorm := by decide
  refine ⟨⟨(numerator:ℤ),?_⟩, ?_, ?_, by decide, hd, hlt, ?_⟩
  · rw [abs_lt]
    push_cast
    constructor <;> linarith
  · apply away_between ((numerator / 10 : ℕ) : ℤ)
    all_goals simp only [Int.cast_natCast]; linarith
  · apply away_between ((10*numerator : ℕ) : ℤ)
    all_goals push_cast; linarith
  · intro hp
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

end DecimalBlocks.PrivatePrimeExample
