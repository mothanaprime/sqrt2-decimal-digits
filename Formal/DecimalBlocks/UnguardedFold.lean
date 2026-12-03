import Mathlib.Tactic

/-! Arithmetic for the small-root family when the near-integer exclusion
is removed. The digit truncation is supplied by its defining inequalities.
The counting and dimension arguments are separate. -/

namespace DecimalBlocks.UnguardedFold

noncomputable def smallRoot (a : ℝ) := 2 / (a + Real.sqrt (a^2-4))

theorem root_spec {a : ℝ} (ha : 4 ≤ a) :
    1/a ≤ smallRoot a ∧ smallRoot a ≤ 2/a ∧
    smallRoot a ^ 2 - a * smallRoot a + 1 = 0 := by
  have ap : 0 < a := by linarith
  have h := Real.sq_sqrt (show 0 ≤ a^2-4 by nlinarith)
  have hp := Real.sqrt_nonneg (a^2-4)
  have he : Real.sqrt (a^2-4) ≤ a := by nlinarith
  have den : 0 < a + Real.sqrt (a^2-4) := by linarith
  unfold smallRoot
  refine ⟨(div_le_div_iff₀ ap den).mpr (by linarith),
    (div_le_div_iff₀ den ap).mpr (by nlinarith), ?_⟩
  field_simp
  nlinarith

theorem unit_bounds {a : ℝ} (ha : 4 ≤ a) :
    0 < smallRoot a ∧ smallRoot a < 1 := by
  obtain ⟨lo, hi, _⟩ := root_spec ha
  have ap : 0 < a := by linarith
  exact ⟨lt_of_lt_of_le (by positivity) lo,
    hi.trans_lt ((div_lt_iff₀ ap).mpr (by linarith))⟩

/-- Distinct integer parameters in [T,2T] give gaps at least 1/(4T²)
before the common division by T. -/
theorem spacing {T a b : ℝ} (hT : 4 ≤ T) (ha : T ≤ a)
    (hab : a+1 ≤ b) (hb : b ≤ 2*T) :
    1 / (4*T^2) ≤ smallRoot a - smallRoot b := by
  have a4 : 4 ≤ a := by linarith
  have b4 : 4 ≤ b := by linarith
  obtain ⟨ua, va⟩ := unit_bounds a4
  obtain ⟨ub, vb⟩ := unit_bounds b4
  have ea := (root_spec a4).2.2
  obtain ⟨lo, _, eb⟩ := root_spec b4
  have bp : 0 < b := by linarith
  have Tp : 0 < T := by linarith
  have h : (smallRoot a-smallRoot b)*(a-smallRoot a-smallRoot b) =
      (b-a)*smallRoot b := by linear_combination -ea + eb
  have pos : 0 < smallRoot a-smallRoot b := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn
      (show 0 ≤ a-smallRoot a-smallRoot b by linarith)
    nlinarith [mul_nonneg (show 0 ≤ b-a-1 by linarith) ub.le]
  have h1 : smallRoot b ≤ (smallRoot a-smallRoot b)*(2*T) := by
    nlinarith [mul_nonneg (show 0 ≤ b-a-1 by linarith) ub.le,
      mul_nonneg pos.le (show 0 ≤ 2*T-(a-smallRoot a-smallRoot b) by linarith)]
  have h2 : 1 ≤ smallRoot b*(2*T) :=
    ((div_le_iff₀ bp).mp lo).trans (mul_le_mul_of_nonneg_left hb ub.le)
  apply (div_le_iff₀ (by positivity : 0 < 4*T^2)).mpr
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2*T by linarith)]

/-- Before the offset, the zero double root is sufficient. -/
theorem early {a T t : ℝ} (hT : 4 ≤ T) (ha : T ≤ a)
    (ht : 0 ≤ t) (hu : t ≤ smallRoot a) : t^2 ≤ 5/T^2 := by
  have ap : 0 < a := by linarith
  have Tp : 0 < T := by linarith
  have h : t*T ≤ 2 := by
    have h1 := (le_div_iff₀ ap).mp (hu.trans (root_spec (by linarith : 4 ≤ a)).2.1)
    nlinarith [mul_le_mul_of_nonneg_left ha ht]
  apply (le_div_iff₀ (by positivity : 0 < T^2)).mpr
  nlinarith [sq_nonneg (t*T), mul_nonneg (mul_nonneg ht Tp.le) (sub_nonneg.mpr h)]

/-- From the offset onward, H is a power of ten and D is the integer
prefix of H times the small root. Both transported coefficients are integral. -/
theorem transported_root {a H D : ℝ} (ha : 4 ≤ a) :
    (H*smallRoot a-D)^2+(2*D-H*a)*(H*smallRoot a-D)
      +(D^2-H*a*D+H^2) = 0 := by
  linear_combination H^2 * (root_spec ha).2.2

theorem truncation {T u t b c : ℝ} (hT : 4 ≤ T)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hd : |t-u| ≤ 1/T^3) (hb : |b| ≤ 2*T)
    (he : u^2+b*u+c=0) : |t^2+b*t+c| ≤ 5/T^2 := by
  have Tp : 0 < T := by linarith
  have bound : |t+u+b| ≤ 5*T := by
    obtain ⟨_,_⟩ := hu
    obtain ⟨_,_⟩ := ht
    rw [abs_le] at hb ⊢
    constructor <;> linarith
  rw [show t^2+b*t+c=(t-u)*(t+u+b) by linear_combination he, abs_mul]
  calc
    _ ≤ (1/T^3)*(5*T) := mul_le_mul hd bound (abs_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

theorem late {S a H D t : ℝ} (hs : 4 ≤ S) (ha : S ≤ a) (ha' : a ≤ 2*S)
    (hh : 1 ≤ H) (hd : 0 ≤ D ∧ D ≤ H)
    (hu : H*smallRoot a-D ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (he : |t-(H*smallRoot a-D)| ≤ 1/(H*S)^3) :
    |2*D-H*a| ≤ 2*(H*S) ∧
    |t^2+(2*D-H*a)*t+(D^2-H*a*D+H^2)| ≤ 5/(H*S)^2 := by
  have h : |2*D-H*a| ≤ 2*(H*S) := by
    rw [abs_le]
    constructor <;> nlinarith
  exact ⟨h, truncation (by nlinarith) hu ht he h
    (transported_root (by linarith))⟩

end DecimalBlocks.UnguardedFold
