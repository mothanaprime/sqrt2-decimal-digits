import Mathlib.Tactic

namespace DecimalBlocks.SmoothBaseDigits

/-- Horner evaluation, in increasing degree order, of signed integer coefficients. -/
def expand (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::cs => c + B * expand B cs

/-- A rational subspace relation among distinct powers of B splits
degree-by-degree once every integral coefficient has absolute value below B. -/
theorem small_coefficients_vanish (B : ℤ) (hB : 0<B) (cs : List ℤ)
    (height : ∀ a ∈ cs, |a|<B) (eq : expand B cs=0) : ∀ a ∈ cs, a=0 := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    change a+B*expand B cs=0 at eq
    have dvd : B∣a := ⟨-(expand B cs), by linarith⟩
    have ha := Int.eq_zero_of_abs_lt_dvd dvd (height a (by simp))
    rw [ha,zero_add] at eq
    have tail := ih (fun b hb => height b (List.mem_cons_of_mem _ hb))
      ((mul_eq_zero.mp eq).resolve_left (ne_of_gt hB))
    intro b hb
    rcases List.mem_cons.mp hb with same|mem
    · exact same.trans ha
    · exact tail b mem

/-- Error in identifying an actual digit with B times the fractional tail. -/
theorem digit_rounding (B y : ℝ) :
    0 ≤ B*Int.fract y - (⌊B*Int.fract y⌋:ℤ) ∧
      B*Int.fract y - (⌊B*Int.fract y⌋:ℤ) < 1 := by
  exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (B*Int.fract y)]⟩

/-- Transfer the no-small-linear-form estimate to digits with arbitrary
fixed signed integer weights, including negative ones. -/
theorem weighted_rounding {ι : Type*} [Fintype ι] (B : ℝ) (y : ι → ℝ) (c : ι → ℤ) :
    ∃ z : ℤ, |(∑ i, (c i : ℝ)*(⌊B*Int.fract (y i)⌋ : ℤ)) -
        B*((∑ i, (c i : ℝ)*y i)-(z:ℝ))| ≤ ∑ i, |(c i : ℝ)| := by
  refine ⟨∑ i, c i * ⌊y i⌋, ?_⟩
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have bounds := digit_rounding B (y i)
  have factor : (c i : ℝ)*(⌊B*Int.fract (y i)⌋ : ℤ) -
      B*((c i : ℝ)*y i - (c i : ℝ)*(⌊y i⌋ : ℤ)) =
      (c i : ℝ)*((⌊B*Int.fract (y i)⌋ : ℤ)-B*Int.fract (y i)) := by
    simp only [Int.fract]; ring
  rw [factor, abs_mul]
  calc
    _ ≤ |(c i : ℝ)| * 1 := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply abs_le.mpr
      constructor <;> linarith [bounds.1,bounds.2]
    _ = _ := mul_one _

end DecimalBlocks.SmoothBaseDigits
