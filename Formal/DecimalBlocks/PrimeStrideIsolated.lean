import DecimalBlocks.PellLagSlopes

namespace DecimalBlocks.PrimeStrideIsolated

open PellLagCounts

/-- Two close returns whose error cannot wrap around the circle force the
immediate successor to be a return. Hence isolated decimal k-hits have gap ≥ k. -/
theorem successor_hit_of_short_gap {u radius : ℝ} {g : ℕ} (gp : 0 < g)
    (noWrap : (10:ℝ)^g*radius+radius ≤ 1) (first : Near u radius)
    (next : Near ((10:ℝ)^g*u) radius) : Near (10*u) radius := by
  obtain ⟨p,hp⟩ := first
  obtain ⟨q,hq⟩ := next
  have pos : 0 < (10:ℝ)^g := by positivity
  have scaled := mul_lt_mul_of_pos_left hp pos
  have hdiff : |(10:ℝ)^g*(u-p)| < (10:ℝ)^g*radius := by
    simpa [abs_mul, abs_of_pos pos] using scaled
  rw [mul_sub, abs_lt] at hdiff
  rw [abs_lt] at hq
  have eq : |(10:ℝ)^g*p-q| < 1 := by rw [abs_lt]; constructor <;> linarith
  have intEq : |(10:ℤ)^g*p-q| < 1 := by exact_mod_cast eq
  rw [abs_lt] at intEq
  have z : (10:ℤ)^g*p=q := by omega
  have zr : (10:ℝ)^g*p=q := by exact_mod_cast z
  have narrow : (10:ℝ)^g*|u-p| < radius := by
    rw [←abs_of_pos pos,←abs_mul,mul_sub,zr]
    exact abs_lt.mpr hq
  refine ⟨10*p,?_⟩
  push_cast
  rw [←mul_sub,abs_mul]
  norm_num
  apply lt_of_le_of_lt _ narrow
  exact mul_le_mul_of_nonneg_right (by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10)
      (show 1 ≤ g by omega)) (abs_nonneg _)

/-- A decimal k-hit whose successor is outside the arc is separated by
at least k positions from its next hit; this includes every isolated hit. -/
theorem isolated_hit_gap {u : ℝ} {k g : ℕ} (gp : 0 < g)
    (first : Near u (1/(10:ℝ)^k)) (exitNext : ¬ Near (10*u) (1/(10:ℝ)^k))
    (later : Near ((10:ℝ)^g*u) (1/(10:ℝ)^k)) : k ≤ g := by
  by_contra! short
  have ge : (10:ℝ)^(g+1) ≤ (10:ℝ)^k := pow_le_pow_right₀ (by norm_num) (by omega)
  have unit : 1 ≤ (10:ℝ)^g := one_le_pow₀ (by norm_num)
  rw [pow_succ] at ge
  have num : (10:ℝ)^g+1 ≤ (10:ℝ)^k := by linarith
  have budget : (10:ℝ)^g*(1/(10:ℝ)^k)+1/(10:ℝ)^k ≤ 1 := by
    rw [←add_one_mul, mul_one_div, div_le_one (by positivity : 0 < (10:ℝ)^k)]
    exact num
  exact exitNext (successor_hit_of_short_gap gp budget first later)

end DecimalBlocks.PrimeStrideIsolated
