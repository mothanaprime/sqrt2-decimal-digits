import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Comparing the lower and upper physical ends of parallel decimal chords. -/
namespace DecimalBlocks.PrimeWindowChordRecovery

/-- Cancel the common power of ten. A gap at the lower endpoints forces
the later numerator to vanish modulo every smaller power of ten. -/
theorem parallel_forces_decimal_divisor (p p' : ℤ) (a s h h' L : ℕ)
    (hs : L ≤ s) (hh : L ≤ h)
    (hp : p * (10^(a+s) * (10^h' - 1)) = p' * (10^a * (10^h - 1))) :
    (10:ℤ)^L ∣ p' := by
  have he : (10:ℤ)^a * (p * 10^s * (10^h' - 1)) =
      10^a * (p' * (10^h - 1)) := by
    rw [pow_add] at hp
    linear_combination hp
  have hc := mul_left_cancel₀ (by positivity : (10:ℤ)^a ≠ 0) he
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨h'', rfl⟩ := Nat.exists_eq_add_of_le hh
  refine ⟨p' * 10^h'' - p * 10^s' * (10^h' - 1), ?_⟩
  simp only [pow_add] at hc
  linear_combination hc

/-- Equal slopes in a thin strip force a smaller absolute error on
the chord with geometrically smaller denominator. -/
theorem parallel_forces_small_error (x p p' u v c K : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hcomp : K * u ≤ v)
    (hpar : p * v = p' * u) (hlarge : |p' - x*v| < c) :
    K * |p - x*u| < c := by
  have hi : (p - x*u) * v = (p' - x*v) * u := by linear_combination hpar
  have ha := congrArg abs hi
  simp only [abs_mul, abs_of_pos hu, abs_of_pos hv] at ha
  apply (mul_lt_mul_right hu).mp
  calc
    K * |p - x*u| * u = |p - x*u| * (K*u) := by ring
    _ ≤ |p - x*u| * v := mul_le_mul_of_nonneg_left hcomp (abs_nonneg _)
    _ = |p' - x*v| * u := ha
    _ < c * u := mul_lt_mul_of_pos_right hlarge hu

/-- Trailing coincidence of the numerator implies coincidence of the
signed quadratic norms when the common modulus divides both denominators. -/
theorem signed_norm_suffix (p p' Q Q' z : ℤ)
    (hp : z ∣ p-p') (hQ : z ∣ Q) (hQ' : z ∣ Q') :
    z ∣ (p^2-2*Q^2) - (p'^2-2*Q'^2) := by
  obtain ⟨w, hw⟩ := hp
  obtain ⟨v, rfl⟩ := hQ
  obtain ⟨u, rfl⟩ := hQ'
  refine ⟨w*(p+p')-2*z*(v^2-u^2), ?_⟩
  linear_combination (p+p')*hw

/-- When the numerator has extra trailing zeros, shifting the actual time
back by the same amount gives an integral witness at the finer radius. -/
theorem shift_back_decimal_error (p u : ℤ) (L : ℕ) (x c : ℝ)
    (hp : (10:ℤ)^L ∣ p)
    (he : |(p:ℝ) - x*(10:ℝ)^L*(u:ℝ)| < c) :
    ∃ z : ℤ, |(z:ℝ) - x*(u:ℝ)| < c / 10^L := by
  obtain ⟨z, rfl⟩ := hp
  refine ⟨z, (lt_div_iff₀ (by positivity)).2 ?_⟩
  push_cast at he
  rw [← abs_of_pos (by positivity : (0:ℝ) < 10^L), ← abs_mul]
  convert he using 2
  ring

/-- A reciprocal perturbation of a line has a factorizable three-point
determinant. The orientation corresponds to increasing abscissas. -/
theorem reciprocal_curvature (a b c U V W : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((b-a)*((U+V*c+W/c)-(U+V*a+W/a)) -
     (c-a)*((U+V*b+W/b)-(U+V*a+W/a))) * (a*b*c) =
      W*(b-a)*(c-a)*(c-b) := by
  field_simp
  ring

/-- The determinant divided by the smallest decimal abscissa is integral. -/
theorem integral_curvature (a h j : ℕ) (v₁ v₂ v₃ : ℤ) :
    (10:ℤ)^a ∣ (10^(a+h)-10^a)*(v₃-v₁) - (10^(a+j)-10^a)*(v₂-v₁) := by
  refine ⟨(10^h-1)*(v₃-v₁)-(10^j-1)*(v₂-v₁), ?_⟩
  simp only [pow_add]
  ring

/-- Sorting the subsequence of either parity turns local curvature
separation into geometric growth. -/
theorem span_doubles (X : ℕ → ℝ) (m : ℕ)
    (hs : ∀ j < m, 2 * X j ≤ X (j+1)) :
    2^m * X 0 ≤ X m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      2^(m+1) * X 0 = 2*(2^m * X 0) := by ring
      _ ≤ 2*X m := by linarith [ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))]
      _ ≤ X (m+1) := hs m (Nat.lt_succ_self m)

end DecimalBlocks.PrimeWindowChordRecovery
