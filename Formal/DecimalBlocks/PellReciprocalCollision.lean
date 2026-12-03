import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt

namespace DecimalBlocks.PellReciprocalCollision

/-- The reciprocals used by the two integer reports. -/
theorem inverses (P Q : ℤ) (h : P ^ 2 - 2 * Q ^ 2 = 1) :
    Q ∣ P*P - 1 ∧ P ∣ (-2*Q)*Q - 1 := by
  constructor
  · refine ⟨2*Q, ?_⟩
    linear_combination h
  · refine ⟨-P, ?_⟩
    linear_combination h

/-- Exact positive error when adding the two Pell approximations. -/
theorem sum_error (P Q T : ℝ) (hp : 0 < P) (hq : 0 < Q) (ht : 0 < T)
    (h : P ^ 2 - 2 * Q ^ 2 = 1) :
    T/2*(P/Q + 2*Q/P) - T*Real.sqrt 2 =
        T/(2*P*Q*(P+Real.sqrt 2*Q)^2) ∧
    0 < T/2*(P/Q + 2*Q/P) - T*Real.sqrt 2 ∧
    T/2*(P/Q + 2*Q/P) - T*Real.sqrt 2 < T/(2*P^3*Q) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hunit : (P-Real.sqrt 2*Q)*(P+Real.sqrt 2*Q) = 1 := by
    linear_combination h - Q^2 * hs2
  have hden : 0 < P+Real.sqrt 2*Q := by positivity
  have heq : T/2*(P/Q + 2*Q/P) - T*Real.sqrt 2 =
      T/(2*P*Q*(P+Real.sqrt 2*Q)^2) := by
    calc
      _ = T*(P-Real.sqrt 2*Q)^2/(2*P*Q) := by
        field_simp
        ring_nf
        simp [hs2]
        ring
      _ = _ := by
        have hinv : P-Real.sqrt 2*Q = 1/(P+Real.sqrt 2*Q) :=
          (eq_div_iff hden.ne').mpr hunit
        rw [hinv]
        field_simp
        exact Or.inl (mul_comm _ _)
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    positivity
  · rw [heq]
    apply div_lt_div_of_pos_left ht (by positivity)
    have hlt : P^2 < (P+Real.sqrt 2*Q)^2 := by
      gcongr
      exact lt_add_of_pos_right _ (by positivity)
    calc
      2*P^3*Q = 2*P*Q*P^2 := by ring
      _ < _ := mul_lt_mul_of_pos_left hlt (by positivity)

/-- Two independently checked residue intervals certify a true seven.
The lower guard compensates for the positive error of the pair. -/
theorem collision (P Q T : ℝ) (a b : ℤ) (hp : 0 < P) (hq : 0 < Q)
    (ht : 0 < T) (h : P ^ 2 - 2 * Q ^ 2 = 1)
    (hu : 35/100 ≤ T/2*(P/Q) - a ∧ T/2*(P/Q) - a < 4/10)
    (hv : 35/100 + T/(2*P^3*Q) ≤ T/2*(2*Q/P) - b ∧
      T/2*(2*Q/P) - b < 4/10) :
    7/10 ≤ T*Real.sqrt 2 - ((a:ℝ)+b) ∧
      T*Real.sqrt 2 - ((a:ℝ)+b) < 8/10 := by
  obtain ⟨_,hpos,hlt⟩ := sum_error P Q T hp hq ht h
  constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]

/-- Read the actual digit, including the lower endpoint. -/
theorem digit_seven (x : ℝ) (a b : ℤ)
    (h : 7/10 ≤ x - ((a:ℝ)+b) ∧ x - ((a:ℝ)+b) < 8/10) :
    ⌊10*x⌋ % 10 = 7 := by
  have he : ⌊10*x⌋ = 10*(a+b)+7 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [h.1,h.2]
  omega

end DecimalBlocks.PellReciprocalCollision
