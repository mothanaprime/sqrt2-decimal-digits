import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowPowerRigidity

open Polynomial

/-- Every root of a degree-b pure-power differential equation has multiplicity b.
The result applies over the complex numbers and over any field of characteristic zero. -/
theorem root_multiplicity {K : Type*} [Field K] [CharZero K] (r : K)
    (f g : K[X]) (m b : ℕ) (hm : 0 < m)
    (fac : f = (X - C r)^m * g) (hg : g.eval r ≠ 0)
    (ode : (b : K[X])*f*f.derivative.derivative =
      ((b : K[X])-1)*f.derivative^2) : m = b := by
  let S : K[X] := X - C r
  have ds : S.derivative = 1 := by simp [S]
  have sn : S ≠ 0 := X_sub_C_ne_zero r
  have power (n : ℕ) : S * (S^n).derivative = (n : K[X]) * S^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, derivative_mul, ds, Nat.cast_succ]
      linear_combination S*ih
  let u : K[X] := (m : K[X])*g + S*g.derivative
  have h₁ : S*f.derivative = S^m*u := by
    rw [fac]
    change S*(S^m*g).derivative = S^m*((m : K[X])*g+S*g.derivative)
    rw [derivative_mul]
    linear_combination g * power m
  have hd := congrArg derivative h₁
  simp only [derivative_mul, ds, one_mul] at hd
  let v : K[X] := ((m : K[X])-1)*u + S*u.derivative
  have h₂ : S^2*f.derivative.derivative = S^m*v := by
    dsimp [v]
    linear_combination S*hd - h₁ + u * power m
  have he : (S^m)^2 * ((b : K[X])*g*v) =
      (S^m)^2 * (((b : K[X])-1)*u^2) := by
    calc
      _ = (b : K[X])*f*(S^m*v) := by rw [fac]; change _ = _ * (S^m*g) * _; ring
      _ = S^2*((b : K[X])*f*f.derivative.derivative) := by rw [← h₂]; ring
      _ = ((b : K[X])-1)*(S*f.derivative)^2 := by rw [ode]; ring
      _ = _ := by rw [h₁]; ring
  have hc := mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero m sn)) he
  have hval := congrArg (Polynomial.eval r) hc
  simp [v, u, S] at hval
  have hn : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hzero : ((m : K) - (b : K)) * ((m : K)*g.eval r^2) = 0 := by
    linear_combination hval
  have hmb := (mul_eq_zero.mp hzero).resolve_right (mul_ne_zero hn (pow_ne_zero _ hg))
  exact_mod_cast sub_eq_zero.mp hmb

/-- Over an algebraically closed field the exact differential identity
forces a scalar multiple of a single linear factor to the full degree. -/
theorem pure_power {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (f : K[X]) (b : ℕ) (hb : 0 < b) (degree : f.natDegree = b)
    (ode : (b : K[X])*f*f.derivative.derivative =
      ((b : K[X])-1)*f.derivative^2) :
    ∃ r c : K, c ≠ 0 ∧ f = C c * (X-C r)^b := by
  have hn : f ≠ 0 := by intro h; simp [h] at degree; omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f (by
    rw [degree_eq_natDegree hn, degree]
    exact_mod_cast hb.ne')
  obtain ⟨g, hfac, hnd⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn r
  have hg : g.eval r ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
  have hm := root_multiplicity r f g _ b ((rootMultiplicity_pos hn).mpr hr) hfac hg ode
  rw [hm] at hfac
  have hgn : g ≠ 0 := by intro h; simp [h] at hg
  have hdeg := congrArg natDegree hfac
  rw [degree, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero r)) hgn,
    natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
  have he := eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)
  refine ⟨r, g.coeff 0, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at he
    exact hgn he
  · calc
      f = (X-C r)^b*g := hfac
      _ = C (g.coeff 0)*(X-C r)^b := by nth_rw 1 [he]; ring

/-- For a monic polynomial the unique centre descends to the base field,
and its value is specified by the coefficient of degree b-1. -/
theorem monic_pure_power {K : Type*} [Field K] [CharZero K]
    (f : K[X]) (b : ℕ) (hf : f.Monic) (hb : 0 < b) (degree : f.natDegree = b)
    (ode : (b : K[X])*f*f.derivative.derivative =
      ((b : K[X])-1)*f.derivative^2) :
    f = (X - C (-f.nextCoeff / (b : K)))^b := by
  let φ := algebraMap K (AlgebraicClosure K)
  have mapped : (b : (AlgebraicClosure K)[X])*(f.map φ)*(f.map φ).derivative.derivative =
      ((b : (AlgebraicClosure K)[X])-1)*(f.map φ).derivative^2 := by
    simpa only [derivative_map, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_natCast] using
      congrArg (Polynomial.map φ) ode
  obtain ⟨r, c, _, he⟩ := pure_power (f.map φ) b hb
    (by simpa only [natDegree_map_eq_of_injective φ.injective] using degree) mapped
  have hc : c = 1 := by
    have h := congrArg leadingCoeff he
    simpa [((monic_X_sub_C r).pow b).leadingCoeff,
      (hf.map φ).leadingCoeff] using h.symm
  rw [hc, map_one, one_mul] at he
  have hnext := congrArg nextCoeff he
  rw [nextCoeff_map φ.injective, (monic_X_sub_C r).nextCoeff_pow,
    nextCoeff_X_sub_C, nsmul_eq_mul] at hnext
  have hb' : (b : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hr : φ (-f.nextCoeff / (b : K)) = r := by
    rw [map_div₀, map_neg, map_natCast, div_eq_iff hb', hnext]
    ring
  apply Polynomial.map_injective φ φ.injective
  simpa [Polynomial.map_pow, Polynomial.map_sub, hr] using he

end DecimalBlocks.PrimeWindowPowerRigidity
