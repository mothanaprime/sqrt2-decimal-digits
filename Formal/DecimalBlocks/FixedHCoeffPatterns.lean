import DecimalBlocks.SinglePellCoefficient
import Mathlib.NumberTheory.Zsqrtd.Basic

namespace DecimalBlocks.FixedHCoeffPatterns

/-- Multiplying consecutive rows to a common horizon cancels the leading decimal power. -/
theorem adjacent_error {x X L a y z p q E F : ℝ}
    (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hp : |p-(X+y)*x| ≤ E) (hq : |q-(a*X+z)*x| ≤ F) :
    |L*(a*p-q) - x*(L*a*y-L*z)| ≤ L*(a*E+F) := by
  rw [show L*(a*p-q)-x*(L*a*y-L*z) = L*(a*(p-(X+y)*x) - (q-(a*X+z)*x)) by ring,
    abs_mul, abs_of_nonneg hL]
  apply mul_le_mul_of_nonneg_left _ hL
  exact (abs_sub _ _).trans (add_le_add (by rw [abs_mul,abs_of_nonneg ha]; gcongr) hq)

/-- The time exponents remaining after all finite-place cancellations add
to the span of the packet, regardless of its internal gap pattern. -/
theorem horizon_cost (T : ℤ) (I : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range m, ((T-I j)-(T-I (j+1))) = I m-I 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The difference element w has imaginary coefficient b and one small conjugate. -/
theorem norm_bound {r b v U : ℝ} (hr : 0 ≤ r) (sr : r^2=2)
    (small : |v-b*r| ≤ U) :
    |v^2-2*b^2| ≤ U*(U+2*r*|b|) := by
  have identity : v^2-2*b^2 = (v-b*r)*(v+b*r) := by linear_combination b^2*sr
  have other : |v+b*r| ≤ U+2*r*|b| := by
    rw [show v+b*r = (v-b*r)+(2*r)*b by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*r)]
    linarith
  rw [identity,abs_mul]
  exact mul_le_mul small other (abs_nonneg _) ((abs_nonneg _).trans small)

/-- A nontrivial time shift cannot exactly carry a normalized coefficient to the next one. -/
theorem tail_nonzero {l m : ℕ} (s : ℕ) (hm : ¬10 ∣ m) :
    (m:ℤ)-(10:ℤ)^(s+1)*l ≠ 0 := by
  intro h
  have q : m=10^(s+1)*l := by exact_mod_cast sub_eq_zero.mp h
  exact hm ⟨10^s*l,by rw [q,pow_succ]; ring⟩

/-- Every common principal-ideal divisor divides the cancelled quadratic integer. -/
theorem shared_norm_dvd (g v w a : ℤ√2) (hv : g ∣ v) (hw : g ∣ w) :
    g.norm ∣ (w-a*v).norm := by
  have h : g ∣ w-a*v := dvd_sub hw (dvd_mul_of_dvd_right hv _)
  obtain ⟨t,ht⟩ := h
  exact ⟨t.norm,by rw [ht,Zsqrtd.norm_mul]⟩

/-- The two simultaneous gcd bounds give the uniform later-time exponent 1/3. -/
theorem ideal_separation_exponent {I J g slack : ℝ}
    (early : g ≤ I+slack) (gap : g ≤ 2*(J-I)+slack) :
    J/3 - 2*slack ≤ I+J-2*g := by
  by_cases h : 3*I ≤ 2*J
  · linarith
  · linarith

end DecimalBlocks.FixedHCoeffPatterns
