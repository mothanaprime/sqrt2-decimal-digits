import DecimalBlocks.PrimeWindowTwoPackets

namespace DecimalBlocks.PrimeWindowThreePackets

/-- In the affine orbit each nonconstant coordinate can vanish for at most
one translation unless both original coordinates vanished. -/
theorem affine_coordinate {F : Type*} [Field F] [CharZero F] {A B s t : F}
    (hne : s ≠ t) (hs : A + 2*s*B = 0) (ht : A + 2*t*B = 0) :
    A = 0 ∧ B = 0 := by
  have hp : (s-t)*(2*B) = 0 := by linear_combination hs - ht
  have hB := (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne))).resolve_left
    (by norm_num : (2:F) ≠ 0)
  exact ⟨by simpa [hB] using hs, hB⟩

/-- If the three possible quadratic frequencies belong to the three original
coordinates, the two nonzero frequencies are the elements of order three. -/
theorem three_frequencies {G : Type*} [AddCommGroup G] {e f : G}
    (he : e ≠ 0) (hf : f ≠ 0) (hne : e ≠ f)
    (hee : e+e=0 ∨ e+e=e ∨ e+e=f)
    (hef : e+f=0 ∨ e+f=e ∨ e+f=f) :
    e+f=0 ∧ e+e=f ∧ f+f=e := by
  have hsum : e+f=0 := by
    rcases hef with h|h|h
    · exact h
    · exact False.elim (hf (add_eq_left.mp h))
    · exact False.elim (he (add_eq_right.mp h))
  have hdouble : e+e=f := by
    rcases hee with h|h|h
    · exact False.elim (hne (add_left_cancel (h.trans hsum.symm)))
    · exact False.elim (he (add_eq_left.mp h))
    · exact h
  refine ⟨hsum, hdouble, ?_⟩
  calc
    f+f = f + (e+e) := by rw [hdouble]
    _ = (e+f)+e := by abel
    _ = e := by rw [hsum, zero_add]

/-- In the positive pure-radical basis the two coincident square
coordinates add with positive weights. -/
theorem positive_square_collision {x y u v : ℚ} (hx : x ≠ 0)
    (hu : 0 < u) (hv : 0 ≤ v) : 0 < u*x^2 + v*y^2 := by positivity

/-- Reassembling a three-term target as a square after a change of
approximating field only needs the invariant cross-product identity. -/
theorem reassemble {F : Type*} [Field F] [CharZero F] {a m z : F}
    (ha : a ≠ 0) (cross : m^2 = 4*a^2*z) :
    (a + m/(2*a))^2 = a^2 + m + z := by
  field_simp
  linear_combination cross

/-- Constant projection removes the free rotating frequency from a pair
of signed roots. The projection need only be rational-linear. -/
theorem project_pair {K : Type*} [Field K] [Algebra ℚ K]
    (p : K →ₗ[ℚ] ℚ) (on_one : p 1 = 1) (a b s t T h : ℚ) (x y : K)
    (px : p x=0) (py : p y=0)
    (step : t • (b • (1:K) + y) - T • (s • (a • (1:K) + x)) = h • (1:K)) :
    t*b - T*(s*a) = h := by
  have hp := congrArg p step
  simpa [map_sub, map_add, map_smul, px, py, on_one] using hp

/-- Integer wrapping indices transform a twofold phase relation exactly at
the second simultaneous approximation. -/
theorem double_phase_transport (D a w n v₀ v₁ v₂ q E : ℤ)
    (phase : 2*v₁-v₀-v₂=n*q+E) :
    D*v₂-(2*a-w*D-n*D)*q =
      2*(D*v₁-a*q)-D*(v₀-w*q)-D*E := by
  linear_combination -D*phase

end DecimalBlocks.PrimeWindowThreePackets
