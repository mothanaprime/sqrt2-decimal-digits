import Mathlib.Tactic
import DecimalBlocks.RealDigits

namespace DecimalBlocks.SparseRandomApproximations

/-- Common numerator and denominator factors both divide the cross determinant
as a product, even when the two factors are not coprime. -/
theorem determinant_dvd {e d p₁ p₂ q₁ q₂ : ℤ}
    (hp₁ : e ∣ p₁) (hp₂ : e ∣ p₂) (hq₁ : d ∣ q₁) (hq₂ : d ∣ q₂) :
    e*d ∣ p₁*q₂-p₂*q₁ :=
  dvd_sub (mul_dvd_mul hp₁ hq₂) (mul_dvd_mul hp₂ hq₁)

/-- Inequality of the rational values excludes the zero determinant,
independently of how each fraction is represented. -/
theorem determinant_ne_zero {p₁ p₂ q₁ q₂ : ℤ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hne : (p₁ : ℚ)/q₁ ≠ (p₂ : ℚ)/q₂) : p₁*q₂-p₂*q₁ ≠ 0 := by
  intro h
  apply hne
  apply (div_eq_div_iff (by exact_mod_cast hq₁) (by exact_mod_cast hq₂)).mpr
  exact_mod_cast sub_eq_zero.mp h

theorem determinant_bound {e d p₁ p₂ q₁ q₂ : ℤ}
    (hp₁ : e ∣ p₁) (hp₂ : e ∣ p₂) (hq₁ : d ∣ q₁) (hq₂ : d ∣ q₂)
    (hq₁' : q₁ ≠ 0) (hq₂' : q₂ ≠ 0) (hne : (p₁ : ℚ)/q₁ ≠ (p₂ : ℚ)/q₂) :
    |e*d| ≤ |p₁*q₂-p₂*q₁| := by
  have h := Int.natAbs_le_of_dvd_ne_zero (determinant_dvd hp₁ hp₂ hq₁ hq₂)
    (determinant_ne_zero hq₁' hq₂' hne)
  simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr h)

/-- The same spacing, expressed in the rational coordinate of the centres. -/
theorem fraction_spacing {e d p₁ p₂ q₁ q₂ : ℤ}
    (hp₁ : e ∣ p₁) (hp₂ : e ∣ p₂) (hq₁ : d ∣ q₁) (hq₂ : d ∣ q₂)
    (hq₁' : q₁ ≠ 0) (hq₂' : q₂ ≠ 0) (hne : (p₁ : ℚ)/q₁ ≠ (p₂ : ℚ)/q₂) :
    |(e:ℚ)*d| / |(q₁:ℚ)*q₂| ≤ |(p₁:ℚ)/q₁-(p₂:ℚ)/q₂| := by
  have ha : |(e:ℚ)*d| ≤ |(p₁:ℚ)*q₂-(p₂:ℚ)*q₁| := by
    exact_mod_cast determinant_bound hp₁ hp₂ hq₁ hq₂ hq₁' hq₂' hne
  have h₁ : (q₁:ℚ) ≠ 0 := by exact_mod_cast hq₁'
  have h₂ : (q₂:ℚ) ≠ 0 := by exact_mod_cast hq₂'
  rw [div_sub_div _ _ h₁ h₂, abs_div]
  rw [mul_comm (q₁:ℚ) (p₂:ℚ)]
  exact div_le_div_of_nonneg_right ha (abs_nonneg _)

/-- The first 202 synchronizes the code. The optional 2 is at offset 5. -/
def block : Bool → List ℕ
  | false => [2,0,2,0,0,0,0,0]
  | true  => [2,0,2,0,0,2,0,0]

theorem block_counts : ∀ b : Bool,
    (block b).length = 8 ∧ (block b).count 2 = (if b then 3 else 2) := by decide

/-- Exhaustive check of all four neighbours, including offsets 6 and 7
whose three-digit windows cross the boundary. -/
theorem pair_marker : ∀ (a b : Bool) (i : Fin 16),
    (((block a ++ block b).drop i.val).take 3 = [2,0,2] ↔ i.val = 0 ∨ i.val = 8) := by
  decide

theorem pair_no_adjacent_twos : ∀ (a b : Bool) (i : Fin 16),
    ((block a ++ block b).drop i.val).take 2 ≠ [2,2] := by decide

/-- Block concatenation at an arbitrary integer index. -/
def streamDigit (bits : ℕ → Bool) (n : ℕ) : ℕ :=
  ((block (bits (n/8)))[n%8]?).getD 0

private theorem residue_table : ∀ (b : Bool) (i : Fin 8),
    (((block b)[i.val]?).getD 0 = 2 ↔ i.val = 0 ∨ i.val = 2 ∨ (i.val = 5 ∧ b = true)) ∧
    (((block b)[i.val]?).getD 0 = 0 ∨ ((block b)[i.val]?).getD 0 = 2) := by decide

theorem stream_two_iff (bits : ℕ → Bool) (n : ℕ) :
    streamDigit bits n = 2 ↔ n%8=0 ∨ n%8=2 ∨ (n%8=5 ∧ bits (n/8)=true) :=
  (residue_table (bits (n/8)) ⟨n%8, Nat.mod_lt _ (by decide)⟩).1

theorem stream_isolated (bits : ℕ → Bool) (n : ℕ) (h : streamDigit bits n = 2) :
    streamDigit bits (n+1) = 0 := by
  rcases (residue_table (bits ((n+1)/8)) ⟨(n+1)%8, Nat.mod_lt _ (by decide)⟩).2 with h₀ | h₂
  · exact h₀
  · change streamDigit bits (n+1) = 2 at h₂
    rw [stream_two_iff] at h h₂
    omega

theorem stream_marker_iff (bits : ℕ → Bool) (n : ℕ) :
    (streamDigit bits n = 2 ∧ streamDigit bits (n+1) = 0 ∧ streamDigit bits (n+2) = 2) ↔
      n%8=0 := by
  constructor
  · rintro ⟨h,_,h'⟩
    rw [stream_two_iff] at h h'
    omega
  · intro hn
    have h : streamDigit bits n = 2 := (stream_two_iff bits n).mpr (Or.inl hn)
    exact ⟨h,stream_isolated bits n h,(stream_two_iff bits (n+2)).mpr (by omega)⟩


/-- Two sixteen-digit decimal words. Their extra 2s start at offsets 5, 8 and 11. -/
def block16 : Bool → List ℕ
  | false => [2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | true  => [2,0,2,0,0,2,0,0,2,0,0,2,0,0,0,0]

def block16Value (b : Bool) : ℕ := (block16 b).foldl (fun v e => 10*v+e) 0

theorem block16_values : block16Value false = 2020000000000000 ∧
    block16Value true = 2020020020020000 := by decide

theorem block16_data : ∀ b : Bool,
    (block16 b).length = 16 ∧ (block16 b).count 2 = (if b then 5 else 2) ∧
    block16Value b < 10^16 ∧ block16Value b % 3 = 1 := by decide

theorem pair16_marker : ∀ (a b : Bool) (i : Fin 32),
    (((block16 a ++ block16 b).drop i.val).take 3 = [2,0,2] ↔ i.val = 0 ∨ i.val = 16) := by
  decide

theorem pair16_no_adjacent_twos : ∀ (a b : Bool) (i : Fin 32),
    ((block16 a ++ block16 b).drop i.val).take 2 ≠ [2,2] := by decide

/-- Two equal base-B digits a force a single digit in ((B-1)/3)y whenever
B and a are both 1 modulo 3. The unread real tail may be anywhere in [0,1). -/
theorem repeated_digit_floor {B a : ℕ} (hB : 2 ≤ B) (hB₃ : B%3=1)
    (ha : a < B) (ha₃ : a%3=1) (u y : ℝ) (hu : 0 ≤ u) (hu' : u < 1)
    (hy : y = ((a:ℝ)*(B+1)+u)/(B:ℝ)^2) :
    ⌊(B:ℝ)*Int.fract (((((B-1)/3:ℕ):ℝ))*y)⌋ = (((B-1)/3:ℕ):ℤ) := by
  let m := (B-1)/3
  let t := a/3
  change ⌊(B:ℝ)*Int.fract ((m:ℝ)*y)⌋ = (m:ℤ)
  have hBN : B = 3*m+1 := by dsimp [m]; omega
  have haN : a = 3*t+1 := by dsimp [t]; omega
  have hBr : (B:ℝ) = 3*m+1 := by exact_mod_cast hBN
  have har : (a:ℝ) = 3*t+1 := by exact_mod_cast haN
  have hBpos : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hBge : (0:ℝ) ≤ B-1 := by linarith only [hBr, Nat.cast_nonneg (α := ℝ) m]
  have haB : (a:ℝ) < B := by exact_mod_cast ha
  have hmul := (eq_div_iff (pow_ne_zero 2 hBpos.ne')).mp hy
  have heq : 3*(B:ℝ)*((B:ℝ)*((m:ℝ)*y-t)-m) = B-a+(B-1)*u := by
    rw [hBr, har] at hmul ⊢
    linear_combination 3*(m:ℝ)*hmul
  have hnum₀ : (0:ℝ) < B-a+(B-1)*u := by
    linarith only [haB, mul_nonneg hBge hu]
  have hnum₁ : (B:ℝ)-a+(B-1)*u < 3*B := by
    nlinarith only [hBpos, Nat.cast_nonneg (α := ℝ) a,
      mul_nonneg hBge (sub_nonneg.mpr hu'.le)]
  have hden : 0 ≤ 3*(B:ℝ) := by positivity
  have hlo : (0:ℝ) < B*((m:ℝ)*y-t)-m := by
    by_contra! h
    linarith only [mul_nonpos_of_nonneg_of_nonpos hden h, heq, hnum₀]
  have hhi : (B:ℝ)*((m:ℝ)*y-t)-m < 1 := by
    by_contra! h
    nlinarith only [mul_nonneg hden (sub_nonneg.mpr h), heq, hnum₁]
  have myfloor : ⌊(m:ℝ)*y⌋ = (t:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · by_contra! h
      linarith only [mul_nonpos_of_nonneg_of_nonpos hBpos.le (sub_nonpos.mpr h.le),
        hlo, Nat.cast_nonneg (α := ℝ) m]
    · by_contra! h
      nlinarith only [mul_nonneg hBpos.le (show 0 ≤ (m:ℝ)*y-t-1 by linarith only [h]),
        hhi, hBr, Nat.cast_nonneg (α := ℝ) m]
  rw [Int.fract, myfloor, Int.cast_natCast]
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith only [hlo,hhi]

/-- Read the equal digits at the actual radix position, for any real input. -/
theorem repeated_digit_radix {B a : ℕ} (hB : 2 ≤ B) (hB₃ : B%3=1)
    (ha : a < B) (ha₃ : a%3=1) (n : ℕ) (x : ℝ)
    (hpair : radixBlock B n 2 x = (a:ℤ)*(B+1)) :
    radixBlock B n 1 (((((B-1)/3:ℕ):ℝ))*x) = (((B-1)/3:ℕ):ℤ) := by
  let y := Int.fract ((B:ℝ)^n*x)
  let u := (B:ℝ)^2*y-(a:ℝ)*(B+1)
  have hpair' : ⌊(B:ℝ)^2*y⌋ = (a:ℤ)*(B+1) := by
    simpa only [y, radixBlock_eq_floor_fract] using hpair
  have cell := Int.floor_eq_iff.mp hpair'
  push_cast at cell
  have hu : 0 ≤ u := by dsimp [u]; linarith only [cell.1]
  have hu' : u < 1 := by dsimp [u]; linarith only [cell.2]
  have hBpos : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have rep : y = ((a:ℝ)*(B+1)+u)/(B:ℝ)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hBpos.ne')).mpr
    dsimp [u]
    ring
  let m := (B-1)/3
  have hf := repeated_digit_floor hB hB₃ ha ha₃ u y hu hu' rep
  change radixBlock B n 1 ((m:ℝ)*x) = (m:ℤ)
  rw [radixBlock_eq_floor_fract, pow_one]
  have split : (B:ℝ)^n*((m:ℝ)*x) =
      (m:ℝ)*y + (((m:ℤ)*⌊(B:ℝ)^n*x⌋ : ℤ) : ℝ) := by
    simp only [y, Int.fract, Int.cast_mul, Int.cast_natCast]
    ring
  rw [split, Int.fract_add_intCast]
  exact hf

/-- An AA or CC pair in the true square-root input gives the sixteen threes
as one base-10^16 digit in the indicated single multiplier. -/
theorem sqrt2_block16_digit (b : Bool) (n : ℕ)
    (hpair : radixBlock (10^16) n 2 (Real.sqrt 2) =
      (block16Value b : ℤ)*(((10^16 : ℕ) : ℤ)+1)) :
    radixBlock (10^16) n 1 ((3333333333333333:ℝ)*Real.sqrt 2) = 3333333333333333 := by
  have h := repeated_digit_radix (B := 10^16) (by decide) (by decide)
    (block16_data b).2.2.1 (block16_data b).2.2.2 n (Real.sqrt 2) hpair
  exact h

end DecimalBlocks.SparseRandomApproximations
