import Mathlib.Tactic

namespace DecimalBlocks.TriggerWindowEntropy

/-- The linear approximation to a power, with an explicit quadratic error. -/
theorem power_bounds (m : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (m : ℝ) * t ≤ (1-t)^m ∧
    (1-t)^m ≤ 1 - (m : ℝ) * t + (m : ℝ)^2 * t^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₀ : 0 ≤ 1-t := sub_nonneg.mpr ht1
    have h₁ := mul_le_mul_of_nonneg_right ih.1 h₀
    have h₂ := mul_le_mul_of_nonneg_right ih.2 h₀
    have hm : 0 ≤ (m : ℝ) := by positivity
    push_cast
    rw [pow_succ]
    constructor
    · nlinarith [mul_nonneg hm (sq_nonneg t)]
    · nlinarith [mul_nonneg hm (sq_nonneg t), mul_nonneg (sq_nonneg (m:ℝ))
                    (mul_nonneg (sq_nonneg t) ht), sq_nonneg t]

/-- A bound uniform in the memory length for the reciprocal power in the root equation. -/
theorem reciprocal_power_bounds (m : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    1 - (m : ℝ)*d ≤ (1/(1+d))^m ∧ (1/(1+d))^m ≤ 1 ∧
    (1/(1+d))^m ≤ 1 - (m : ℝ)*d + ((m:ℝ)^2 + m)*d^2 := by
  let t := d/(1+d)
  have hpos : 0 < 1+d := by linarith
  have ht : 0 ≤ t := div_nonneg hd hpos.le
  have ht1 : t ≤ 1 := by dsimp [t]; apply (div_le_iff₀ hpos).mpr; linarith
  have htd : t ≤ d := by
    dsimp [t]; apply (div_le_iff₀ hpos).mpr; nlinarith [sq_nonneg d]
  have hmul : t*(1+d)=d := by dsimp [t]; field_simp
  have hdiff : d-t ≤ d^2 := by nlinarith [mul_le_mul_of_nonneg_right htd hd]
  have hs : t^2 ≤ d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr htd) (add_nonneg hd ht)]
  have heq : 1/(1+d) = 1-t := by dsimp [t]; field_simp
  rw [heq]
  have hpow := power_bounds m t ht ht1
  have hm : 0 ≤ (m : ℝ) := by positivity
  refine ⟨?_, pow_le_one₀ (sub_nonneg.mpr ht1) (by linarith), ?_⟩
  · linarith [mul_le_mul_of_nonneg_left htd hm, hpow.1]
  · nlinarith [mul_le_mul_of_nonneg_left hdiff hm,
                mul_le_mul_of_nonneg_left hs (sq_nonneg (m:ℝ)), hpow.2]

/-- The approximate root equation already forces the coefficient of the second term. -/
theorem root_remainder (m : ℕ) (a d C : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hda : d ≤ 2*a)
    (herr : |d - a*(1/(1+d))^m| ≤ C*a^2) :
    |d - a + (m:ℝ)*a^2| ≤ C*a^2 + (6*(m:ℝ)^2+(4+C)*m)*a^3 := by
  let y := (1/(1+d))^m
  change |d-a*y| ≤ C*a^2 at herr
  obtain ⟨hlo,hone,hhi⟩ := reciprocal_power_bounds m d hd
  change 1-(m:ℝ)*d ≤ y at hlo
  change y ≤ 1 at hone
  change y ≤ 1-(m:ℝ)*d+((m:ℝ)^2+m)*d^2 at hhi
  have hm : 0 ≤ (m:ℝ) := by positivity
  have hma : 0 ≤ (m:ℝ)*a := mul_nonneg hm ha
  have hM : 0 ≤ (m:ℝ)^2+m := by positivity
  have hbound : |d-a| ≤ (2*(m:ℝ)+C)*a^2 := by
    rw [abs_le] at herr ⊢
    constructor
    · nlinarith [herr.1, mul_le_mul_of_nonneg_left hlo ha, mul_le_mul_of_nonneg_left hda hma]
    · nlinarith [herr.2, mul_le_mul_of_nonneg_left hone ha, mul_nonneg hm (sq_nonneg a)]
  have hdsq : d^2 ≤ 4*a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hda) (add_nonneg (by positivity : 0 ≤ 2*a) hd)]
  have hu : |y-(1-(m:ℝ)*d)| ≤ ((m:ℝ)^2+m) * (4*a^2) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith [mul_le_mul_of_nonneg_left hdsq hM]
  calc
    |d-a+(m:ℝ)*a^2| =
      |(d-a*y) + a*(y-(1-(m:ℝ)*d)) + ((m:ℝ)*a)*(a-d)| := by
        congr 1; ring
    _ ≤ |d-a*y| + |a*(y-(1-(m:ℝ)*d))| + |((m:ℝ)*a)*(a-d)| :=
      (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
    _ ≤ C*a^2 + a*(((m:ℝ)^2+m)*(4*a^2)) + ((m:ℝ)*a)*((2*m+C)*a^2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hma, abs_sub_comm a d]
      exact add_le_add (add_le_add herr (mul_le_mul_of_nonneg_left hu ha))
        (mul_le_mul_of_nonneg_left hbound hma)
    _ = _ := by ring

end DecimalBlocks.TriggerWindowEntropy
