import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowRationalRuns

private theorem int_eq_of_lifts {a b : ℤ} {x : ℝ} {u v : ℝ}
    (ha : |x - (a : ℝ)| ≤ u) (hb : |x - (b : ℝ)| ≤ v) (hs : u + v < 1) :
    a = b := by
  rw [abs_le] at ha hb
  have h₁ : (a : ℝ) - b < 1 := by linarith
  have h₂ : (b : ℝ) - a < 1 := by linarith
  have h₃ : a - b < 1 := by exact_mod_cast h₁
  have h₄ : b - a < 1 := by exact_mod_cast h₂
  omega

/-- The previous tails have the same lifted rational label. -/
theorem ten_dvd_of_previous {x h : ℝ} {p z : ℤ}
    (hprev : |x - (z : ℝ)| ≤ 4 * h)
    (hhit : |10 * x - (p : ℝ)| ≤ h) (hsmall : 41 * h < 1) :
    10 ∣ p := by
  have hscaled : |10 * x - ((10 * z : ℤ) : ℝ)| ≤ 40 * h := by
    push_cast
    rw [abs_le] at hprev ⊢
    constructor <;> linarith
  exact ⟨z, int_eq_of_lifts hhit hscaled (by linarith)⟩

/-- Two further tracked steps shrink the signed displacements by 100. -/
theorem small_of_two_forward {h a b : ℝ}
    (ha : |100 * a| ≤ 2 * h) (hb : |100 * b| ≤ 2 * h) (hh : 0 < h) :
    |b - a| < h / 10 := by
  rw [abs_le] at ha hb
  rw [abs_lt]
  constructor <;> linarith

/-- The lifted actual numerator has the same error as the two displacements. -/
theorem error_of_common_label {x a b h : ℝ} {p z : ℤ}
    (hlabel : x = (z : ℝ) + b - a)
    (ha : |a| ≤ 2 * h) (hb : |b| ≤ 2 * h)
    (hhit : |x - (p : ℝ)| ≤ h) (hsmall : 5 * h < 1) :
    x - p = b - a := by
  have hbound : |x - (z : ℝ)| ≤ 4 * h := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  have hpz := int_eq_of_lifts hhit hbound (by linarith)
  rw [hpz, hlabel]
  ring

/-- If one endpoint has two more marked steps, closeness of the two actual
tails itself tracks the other endpoint by the first endpoint's rational label. -/
theorem partner_is_tracked {h a e : ℝ}
    (ha : |100 * a| ≤ 2 * h) (he : |e| ≤ h) :
    |a + e| ≤ 2 * h := by
  rw [abs_le] at ha he ⊢
  constructor <;> linarith

/-- Integer ambiguity vanishes in a coherent single step of a tracked run. -/
theorem lifted_step {a b h : ℝ} {z : ℤ}
    (ha : |a| ≤ 2 * h) (hb : |b| ≤ 2 * h)
    (hstep : 10 * a = (z : ℝ) + b) (hsmall : 22 * h < 1) :
    b = 10 * a := by
  have hzero : |(10 * a - b) - ((0 : ℤ) : ℝ)| ≤ 22 * h := by
    rw [abs_le] at ha hb ⊢
    norm_num
    constructor <;> linarith
  have hself : |(10 * a - b) - (z : ℝ)| ≤ 0 := by
    rw [hstep]
    simp
  have hz := int_eq_of_lifts hself hzero (by linarith)
  simpa [hz] using hstep.symm

/-- Length at least four puts a run's first point outside its last two points. -/
theorem opposite_boundaries {a b i c d j : ℕ}
    (hlen₁ : a + 3 ≤ b) (hlen₂ : c + 3 ≤ d)
    (left : i = a ∨ j = c) (right : b ≤ i + 1 ∨ d ≤ j + 1) :
    (i = a ∧ d ≤ j + 1) ∨ (j = c ∧ b ≤ i + 1) := by omega

/-- The actual signed norm, after clearing the common phase denominator. -/
theorem norm_polynomial (A B m X Y z : ℤ) :
    (A * z - B)^2 - 2 * m^2 * (X * z - Y)^2 =
      (A^2 - 2*m^2*X^2) * z^2 +
        (-2*A*B + 4*m^2*X*Y) * z + (B^2 - 2*m^2*Y^2) := by ring

/-- Three geometrically spaced samples determine every fixed divisor of
an integer-valued quadratic along this progression. -/
theorem geometric_recurrence (a b c x T : ℤ) (P : ℤ → ℤ)
    (hP : ∀ y, P y = a*y^2 + b*y + c) :
    P (T^3 * x) = (1+T+T^2)*P (T^2*x) -
      (T+T^2+T^3)*P (T*x) + T^3*P x := by simp_rw [hP]; ring

theorem all_dvd_iff_three (u : ℕ → ℤ) (A B C z : ℤ)
    (hs : ∀ n, u (n+3) = A*u (n+2) + B*u (n+1) + C*u n) :
    (∀ n, z ∣ u n) ↔ z ∣ u 0 ∧ z ∣ u 1 ∧ z ∣ u 2 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, ?_⟩
  rintro ⟨h₀, h₁, h₂⟩ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain hsmall | hlarge := lt_or_ge n 3
    · interval_cases n <;> assumption
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlarge
      rw [Nat.add_comm 3 i, hs]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (ih (i+2) (by omega)) _)
        (dvd_mul_of_dvd_right (ih (i+1) (by omega)) _))
        (dvd_mul_of_dvd_right (ih i (by omega)) _)

/-- A nonzero quadratic cannot vanish on three distinct residue classes
in a prime field; the statement works in any field. -/
theorem three_roots {K : Type*} [Field K] {A B C x y z : K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : A*x^2+B*x+C = 0) (hy : A*y^2+B*y+C = 0)
    (hz : A*z^2+B*z+C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have first : (x-y) * (A*(x+y)+B) = 0 := by linear_combination hx - hy
  have second : (x-z) * (A*(x+z)+B) = 0 := by linear_combination hx - hz
  have h₁ := (mul_eq_zero.mp first).resolve_left (sub_ne_zero.mpr hxy)
  have h₂ := (mul_eq_zero.mp second).resolve_left (sub_ne_zero.mpr hxz)
  have last : (y-z) * A = 0 := by linear_combination h₁ - h₂
  have hA := (mul_eq_zero.mp last).resolve_left (sub_ne_zero.mpr hyz)
  have hB : B = 0 := by simpa [hA] using h₁
  exact ⟨hA, hB, by simpa [hA, hB] using hx⟩

/-- Reduction of the geometric norm sequence modulo a prime away from 10
is reversible, so testing all future terms also tests the virtual time. -/
theorem backward_zeros {K : Type*} [Field K] (u : ℕ → K) (A B C : K)
    (hC : C ≠ 0) (hs : ∀ n, u (n+3) = A*u (n+2) + B*u (n+1) + C*u n)
    (t : ℕ) (hz : ∀ n ≥ t, u n = 0) : ∀ n, u n = 0 := by
  induction t with
  | zero => exact fun n ↦ hz n (Nat.zero_le _)
  | succ t ih =>
    apply ih
    intro n hn
    obtain rfl | hlt := eq_or_lt_of_le hn
    · have hc := hs t
      rw [hz (t+3) (by omega), hz (t+2) (by omega), hz (t+1) (by omega)] at hc
      simpa [hC] using hc.symm
    · exact hz n hlt

end DecimalBlocks.PrimeWindowRationalRuns
