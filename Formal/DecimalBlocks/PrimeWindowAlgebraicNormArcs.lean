import DecimalBlocks.PrimeWindowCollinearDifferences
import Mathlib.Algebra.Polynomial.Taylor

namespace DecimalBlocks.PrimeWindowAlgebraicNormArcs

open Polynomial
open DecimalBlocks.PrimeWindowCollinearDifferences

/-- A polynomial at one of its roots has a first-order term and a fixed
polynomial remainder divisible by the square of the displacement. -/
theorem polynomial_at_root (f : ℝ[X]) (α : ℝ) (root : f.eval α = 0) :
    ∃ g : ℝ[X], ∀ t : ℝ,
      f.eval (α+t) = f.derivative.eval α*t+t^2*g.eval t := by
  let l : ℝ[X] := C (f.derivative.eval α) * X
  have div : X^2 ∣ taylor α f - l := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    interval_cases i <;> simp [l, coeff_sub, taylor_coeff_zero, taylor_coeff_one, root]
  obtain ⟨g,hg⟩ := div
  refine ⟨g, fun t => ?_⟩
  have eq := congrArg (fun h : ℝ[X] => h.eval t) hg
  simp [l, taylor_eval, add_comm] at eq
  linarith

/-- With n=k+2 the homogeneous Taylor remainder is exactly
Q^k e^2 times a fixed polynomial evaluated at e/Q. -/
theorem homogeneous_expansion (f : ℝ[X]) (α : ℝ) (root : f.eval α = 0) (k : ℕ) :
    ∃ g : ℝ[X], ∀ (Q e : ℝ), Q ≠ 0 →
      Q^(k+2)*f.eval (α+e/Q) =
        f.derivative.eval α*Q^(k+1)*e+Q^k*e^2*g.eval (e/Q) := by
  obtain ⟨g, hg⟩ := polynomial_at_root f α root
  refine ⟨g, fun Q e hn => ?_⟩
  rw [hg, pow_succ Q (k+1), pow_succ Q k]
  field_simp
  ring

/-- An inverse higher power is bounded by a suitable inverse first power
to the right of the leftmost observed abscissa. -/
theorem reciprocal_majorant {b l y : ℝ} (k : ℕ) (hb : 0 ≤ b)
    (hl : 0 < l) (hy : l ≤ y) : b/y^(k+1) ≤ (b/l^k)/y := by
  rw [pow_succ, ← div_div]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left hb (pow_pos hl _) (pow_le_pow_left₀ hl.le hy k))
    (hl.le.trans hy)

/-- Five separated endpoint scales force a violation of the inner band,
uniformly over every positive inverse-power exponent. -/
theorem high_degree_interior {a b l x z : ℝ} (k : ℕ) (hl : 0<l) (hb : 0≤b)
    (hx : 81*l ≤ x) (hz : 81*x ≤ z)
    (left : b/l^(k+1) ≤ 1+a*l) (right : a*z ≤ 1+b/z^(k+1)) :
    a*x+b/x^(k+1) < 1/10 := by
  have xp : 0<x := by linarith
  have zp : 0<z := by linarith
  have left' : (b/l^k)/l ≤ 1+a*l := by simpa only [div_div, pow_succ] using left
  have hL := (div_le_iff₀ hl).mp left'
  have hZ : a*z ≤ 1+(b/l^k)/z := right.trans
    (add_le_add_left (reciprocal_majorant (y := z) k hb hl (by linarith)) _)
  have hR := (le_div_iff₀ zp).mp (show a*z-1 ≤ (b/l^k)/z by linarith)
  obtain ⟨h₁,h₂⟩ := envelope_endpoints (a := a) (b := b/l^k) (l := l) (u := z)
    hl (by linarith) (by nlinarith) (by nlinarith)
  exact (add_le_add_left (reciprocal_majorant (y := x) k hb hl (by linarith)) _).trans_lt
    (interior_below_band hl hx hz h₁ h₂)

end DecimalBlocks.PrimeWindowAlgebraicNormArcs
