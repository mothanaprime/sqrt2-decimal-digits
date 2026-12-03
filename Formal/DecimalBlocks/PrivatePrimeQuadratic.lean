import DecimalBlocks.LocalNormSeparation

namespace DecimalBlocks.PrivatePrimeQuadratic

open Filter
open scoped BigOperators Topology

/-- Multiplication by a cofactor transports the rational direction test by
its signed norm. Coordinates refer to the basis (1,√2). -/
theorem cofactor_direction (c d x y u v : ℤ) :
    (v*c+u*d)*(c*x+2*d*y) - (2*v*d+u*c)*(d*x+c*y) =
      (c^2-2*d^2)*(v*x-u*y) := by ring

/-- Move to the neighboring unit representative if the chosen direction has
vanishing denominator. -/
theorem neighboring_direction (a b u v : ℤ) :
    (-u-v)*(a+2*b) - (-u-2*v)*(a+b) = v*a-u*b := by ring

/-- The two embeddings of a unit-reduced Pell element give the recurrence
whose finite geometric expansion is used in the Subspace Theorem. -/
theorem split_embeddings (a b u v l T Q z : ℝ) (hT : T ≠ 0)
    (embed : 2*l*Q = (a+l*b)*T-(a-l*b)*T*z) :
    (u+l*v)*b = v*(2*l*Q/T)-(v*a-u*b) +
      z*((v*a-u*b)+(u-l*v)*b) := by
  have hd : 2*l*Q/T = (a+l*b)-(a-l*b)*z := by
    apply (div_eq_iff hT).mpr
    linear_combination embed
  rw [hd]
  ring

theorem geometric_iteration (x y h : ℝ) (eq : y=x+h*y) (m : ℕ) :
    y = (∑ j ∈ Finset.range m, x*h^j) + h^m*y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linear_combination ih + h^m*eq

/-- Exact finite expansion with all three types of monomials and its
nontruncated remainder. -/
theorem peeled_expansion (b q w c z : ℝ) (hc : c ≠ 0)
    (step : b=q-w+z*(w+c*b)) (m : ℕ) :
    b = (∑ j ∈ Finset.range (m+1), q*(c*z)^j) - w +
      (∑ j ∈ Finset.range m, (1/c-1)*w*(c*z)^(j+1)) +
        (c*z)^(m+1)*(b+w/c) := by
  have seed : b+w/c = (q+(1/c-1)*w)+(c*z)*(b+w/c) := by
    field_simp
    linear_combination c*step
  have iterate := geometric_iteration (q+(1/c-1)*w) (b+w/c) (c*z) seed (m+1)
  simp_rw [add_mul, Finset.sum_add_distrib] at iterate
  rw [Finset.sum_range_succ' (fun j => (1/c-1)*w*(c*z)^j)] at iterate
  simp only [pow_zero, mul_one] at iterate
  linear_combination iterate

/-- After clearing the common denominator the surviving remainder has a
polynomial coefficient of degree at most M+1 in the tested direction. -/
theorem cleared_remainder (a b u v l z : ℝ) (hg : u+l*v ≠ 0)
    (hb : u-l*v ≠ 0) (m : ℕ) :
    (u+l*v)^(m+1) * (((u-l*v)/(u+l*v))*z)^(m+1) *
        (b + ((v*a-u*b)/(u+l*v))/((u-l*v)/(u+l*v))) =
      (u-l*v)^m * z^(m+1) * v*(a-l*b) := by
  have sign : b + ((v*a-u*b)/(u+l*v))/((u-l*v)/(u+l*v)) =
      v*(a-l*b)/(u-l*v) := by
    field_simp
    ring
  rw [sign, mul_pow, div_pow, pow_succ (u-l*v)]
  field_simp
  ring

/-- The eventual leading term of a relation survives a finite sum of terms
whose sizes are little-o of it, even for signed coefficients. -/
theorem leading_nonzero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (g : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0) (hg : ∀ᶠ n in atTop, g n ≠ 0)
    (hs : ∀ j ∈ s, Tendsto (fun n => f j n / g n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, c*g n + ∑ j ∈ s, f j n ≠ 0 := by
  have lim : Tendsto (fun n => ∑ j ∈ s, f j n / g n) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum s hs
  have limit : Tendsto (fun n => c + ∑ j ∈ s, f j n / g n) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x:=c)).add lim
  have hn := limit.eventually_ne hc
  filter_upwards [hg, hn] with n hgn hsn
  intro zero
  apply hsn
  rw [← Finset.sum_div]
  field_simp [hgn]
  exact zero

end DecimalBlocks.PrivatePrimeQuadratic
