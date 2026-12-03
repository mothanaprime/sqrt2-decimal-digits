import Mathlib.Tactic

namespace DecimalBlocks.DigitHistogramCovariance

/-- With ζ a tenth root, this encodes the first decimal digit, including
integer translates of the argument. -/
noncomputable def digitPhase (ζ : ℂ) (x : ℝ) : ℂ := ζ ^ ⌊10*x⌋

theorem shift_digit (ζ : ℂ) (hz : ζ ≠ 0) (x : ℝ) (n : ℤ) :
    digitPhase ζ (x+n/10) = digitPhase ζ x * ζ^n := by
  unfold digitPhase
  rw [show 10*(x+(n:ℝ)/10)=10*x+n by ring, Int.floor_add_intCast, zpow_add₀ hz]

theorem whole_shift (ζ : ℂ) (hz : ζ ≠ 0) (period : ζ^10=1) (x : ℝ) (n : ℤ) :
    digitPhase ζ (x+n) = digitPhase ζ x := by
  have h := shift_digit ζ hz x (10*n)
  push_cast at h
  have dec : (10:ℝ)*n/10=n := by ring
  rw [dec] at h
  rw [h,zpow_mul,show ζ^(10:ℤ)=1 by exact_mod_cast period,one_zpow,mul_one]

/-- A one-tenth shift rotates the coarse digit and induces a whole shift
at every strictly finer decimal time, at arbitrary relative phase. -/
theorem mixed_rotation (ζ : ℂ) (hz : ζ ≠ 0) (period : ζ^10=1)
    (x a b : ℝ) (d : ℕ) :
    digitPhase ζ (x+1/10+a) * star (digitPhase ζ ((10:ℝ)^(d+1)*(x+1/10)+b)) =
    (digitPhase ζ (x+a) * star (digitPhase ζ ((10:ℝ)^(d+1)*x+b))) * ζ := by
  have coarse := shift_digit ζ hz (x+a) 1
  norm_num at coarse
  rw [show x+1/10+a=x+a+1/10 by ring,coarse]
  have fine : (10:ℝ)^(d+1)*(x+1/10)+b = (10:ℝ)^(d+1)*x+b+((10:ℤ)^d : ℤ) := by
    push_cast
    rw [pow_succ]
    ring
  rw [fine,whole_shift ζ hz period]
  ring

/-- Rotation-invariant averaging of the preceding identity annihilates
the off-diagonal contribution. -/
theorem rotated_average_zero {z ζ : ℂ} (turn : z=z*ζ) (nontrivial : ζ≠1) : z=0 := by
  have eq : z*(ζ-1)=0 := by linear_combination -turn
  exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr nontrivial)

theorem diagonal_sum (N : ℕ) (E : ℕ → ℕ → ℂ) (k : ℕ → ℂ)
    (off : ∀ i j, i ≠ j → E i j=0) (diag : ∀ i, E i i=k i) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, E i j =
    ∑ i ∈ Finset.range N, k i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [← diag i]
  apply Finset.sum_eq_single_of_mem i hi
  intro j _ neq
  exact off i j neq.symm

/-- Both decimal endpoints of 7 map to integers after the first step.
If the propagated error is at most one tenth, a second near-boundary
observation is impossible. The target band contains both endpoint strips. -/
theorem no_boundary_return (y z c : ℝ) (d : ℕ) (k n : ℤ)
    (aligned : (10:ℝ)^d*c=k) (step : z=(10:ℝ)^d*y-n)
    (close : |(10:ℝ)^d*(y-c)| ≤ 1/10) (lo : 69/100 ≤ z) (hi : z ≤ 81/100) :
    False := by
  obtain ⟨lower,upper⟩ := abs_le.mp close
  have h0 : (0:ℝ)<((k-n:ℤ):ℝ) := by push_cast; linarith
  have h1 : ((k-n:ℤ):ℝ)<1 := by push_cast; linarith
  have i0 : 0<k-n := by exact_mod_cast h0
  have i1 : k-n<1 := by exact_mod_cast h1
  omega

/-- The triangular overlap from a label difference of 75 lives entirely
in the digit-7 cylinder. This includes the endpoints of that cylinder. -/
theorem tent75_recognizes (y : ℝ) (hit : 0 < 1-100*|y-3/4|) :
    7/10 < y ∧ y < 8/10 := by
  have h := abs_lt.mp (show |y-3/4| < 1/100 by linarith)
  constructor <;> linarith [h.1,h.2]

/-- Finite one-digit criterion with rational slack in both Fourier tails. -/
theorem seven_frequency_lower {w C F observed : ℝ}
    (weight : 967/1000 ≤ w) (small : C ≤ 1/100)
    (leak : w*F ≤ C+(1-w)) (freq : 1/20 - (19/20)*F - 1/240 ≤ observed)
    (nonneg : 0 ≤ F) : 3/1000 ≤ observed := by
  have pos := mul_nonneg (sub_nonneg.mpr weight) nonneg
  nlinarith

/-- A changed block contributes two units to the squared displacement of
its vector of counts. An unchanged block contributes none. -/
theorem one_block_square (b : ℕ) (i j : Fin b) :
    (∑ a : Fin b, ((if a=i then (1:ℝ) else 0) - (if a=j then 1 else 0))^2) =
    if i=j then 0 else 2 := by
  by_cases h : i=j
  · subst j
    simp
  · have split (a : Fin b) :
        ((if a=i then (1:ℝ) else 0) - (if a=j then 1 else 0))^2 =
        (if a=i then 1 else 0) + (if a=j then 1 else 0) := by
      by_cases hi : a=i <;> by_cases hj : a=j <;> simp_all
    simp [split,Finset.sum_add_distrib,h]
    norm_num

end DecimalBlocks.DigitHistogramCovariance
