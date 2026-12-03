import Mathlib.Tactic

namespace DecimalBlocks.HighSparsePowerOffsets

/-- If two consecutive base-ten states are both too close to small-denominator
rationals, the two chosen rationals belong to one exact base-ten orbit. -/
theorem shadow_determinant (x η : ℝ) (q r p p' : ℤ)
    (hq : 0 ≤ q) (hr : 0 ≤ r)
    (he : |(p : ℝ)-(q : ℝ)*x| ≤ η)
    (he' : |(r : ℝ)*(10*x)-(p' : ℝ)| ≤ η)
    (hsmall : (10*(r : ℝ)+(q : ℝ))*η < 1) :
    10*p*r-p'*q=0 := by
  have hqr : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hrr : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hterm : (0 : ℝ) ≤ 10*r := by positivity
  have hreal : |((10 * p * r - p' * q : ℤ) : ℝ)| < 1 := by
    push_cast
    calc
      _ = |10*(r : ℝ)*((p : ℝ)-q*x)+(q : ℝ)*(r*(10*x)-p')| := by ring_nf
      _ ≤ |10*(r : ℝ)*((p : ℝ)-q*x)|+|(q : ℝ)*(r*(10*x)-p')| := abs_add_le ..
      _ = (10*(r : ℝ))*|(p : ℝ)-q*x|+(q : ℝ)*|r*(10*x)-p'| := by
        rw [abs_mul, abs_of_nonneg hterm, abs_mul, abs_of_nonneg hqr]
      _ ≤ (10*(r : ℝ))*η+(q : ℝ)*η := by gcongr
      _ = (10*(r : ℝ)+(q : ℝ))*η := by ring
      _ < 1 := hsmall
  have hi : |10*p*r-p'*q| < (1:ℤ) := by exact_mod_cast hreal
  rw [abs_lt] at hi
  omega

/-- An h-digit all-nine prefix changed by subtraction of one still has digit
sum at least 9h−1. This numerical budget rules out fewer than h late corrections. -/
theorem nine_budget (h r : ℕ) (bound : 9*h-1 ≤ 9*r+1) :
    h ≤ r := by omega

/-- For d = gcd(q,10^(L-1)), the last reduced denominator is q/d and
the 2,5-part qS is a positive multiple of d. -/
theorem last_denominator_budget (q d qS H : ℕ)
    (hdq : d ∣ q) (hdS : d ∣ qS) (hS : 0 < qS) (hq : q ≤ H) :
    q ≤ (q / d) * qS ∧ q ^ 2 ≤ H * (q / d) * qS := by
  have hlast : q ≤ (q / d) * qS := calc
    q = (q / d) * d := (Nat.div_mul_cancel hdq).symm
    _ ≤ (q / d) * qS := Nat.mul_le_mul_left _ (Nat.le_of_dvd hS hdS)
  exact ⟨hlast, by simpa [pow_two, mul_assoc] using Nat.mul_le_mul hq hlast⟩

/-- With m = mS * mPerp and U = 10^s, this identity keeps track of
the factor contributed by a moving modulus after 2,5-normalization. -/
theorem moving_modulus_factor (m mS mPerp q qS U H qEnd A : ℝ)
    (hm : m = mS * mPerp) (hms : mS ≠ 0) (hmp : mPerp ≠ 0) (hu : U ≠ 0)
    (hH : H ≠ 0) (hEnd : qEnd ≠ 0) (hqS : qS ≠ 0) :
    (m*q*U)^2 * (A/(m*U*H*qEnd)) / (mS*qS*U) =
      A*mPerp*q^2/(H*qEnd*qS) := by
  subst m
  field_simp
  ring

/-- The first floor reads the all-seven block. The floor of the signed
remainder determines the all-zero or all-nine block of the shifted number. -/
theorem seven_two_sided_floors (R : ℤ) (e : ℝ) (hl : -(7:ℝ)/9 < e)
    (hr : e < (2:ℝ)/9) :
    ⌊7 * (R : ℝ) + 7/9 + e⌋ = 7*R ∧
      (0 ≤ e → ⌊e⌋ = 0) ∧ (e < 0 → ⌊e⌋ = -1) := by
  refine ⟨Int.floor_eq_iff.mpr ?_, ?_, ?_⟩
  · push_cast
    constructor <;> linarith
  · intro he
    apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨he, by linarith⟩
  · intro he
    apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨by linarith, he⟩

/-- Between the prime-modulus threshold and the full bandwidth, the
shrinking interval can be enlarged by a fixed positive exponent while the
total radius of all permitted changes still tends to zero. -/
theorem prime_modulus_margin (w rate : ℝ) (hw : 0 < w)
    (lower : 5*w/6 < rate) (upper : rate < w) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/5 ∧ w - (6/5-ε)*rate < 0 := by
  have hr : 0 < rate := lt_trans (by positivity : 0 < 5*w/6) lower
  have hden : 0 < 10*rate := by positivity
  let ε := (6*rate-5*w)/(10*rate)
  have balance : ε*rate = (6*rate-5*w)/10 := by
    dsimp [ε]
    field_simp
    ring
  refine ⟨ε, div_pos (by linarith) hden, (div_lt_iff₀ hden).2 (by linarith), ?_⟩
  nlinarith [balance]

/-- Write qExp and lExp for log_X of the denominator and the frequency.
These are the exponents of the three terms X/√q, X^(4/5), and √(Xq)
in Vaughan's estimate, with the denominator loss supplied by Ridout. -/
theorem vaughan_exponents (qExp lExp loss : ℝ) (hloss : 0 ≤ loss)
    (denominator : 3/5-loss ≤ qExp+lExp) (frequency : lExp ≤ 1/5)
    (dirichlet : qExp ≤ 3/5) :
    2/5-loss ≤ qExp ∧ 1-qExp/2 ≤ 4/5+loss/2 ∧
      (4/5 : ℝ) ≤ 4/5+loss/2 ∧ (1+qExp)/2 ≤ 4/5 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end DecimalBlocks.HighSparsePowerOffsets
