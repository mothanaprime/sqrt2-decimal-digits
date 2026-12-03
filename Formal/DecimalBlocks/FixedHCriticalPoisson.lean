import DecimalBlocks.FixedHSimultaneousLift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace DecimalBlocks.FixedHCriticalPoisson

open Finset

/-- Both the lifting and inverse matrices have integral entries. -/
theorem seed_bijection (M N : ℤ) (hu : M*M-2*N*N=1) :
    Function.Bijective (fun z : ℤ × ℤ => (M*z.1+2*N*z.2, N*z.1+M*z.2)) := by
  let inv := fun z : ℤ × ℤ => (M*z.1-2*N*z.2, M*z.2-N*z.1)
  have h (a b : ℤ) :
      M*(M*a+2*N*b)-2*N*(N*a+M*b)=a ∧ M*(N*a+M*b)-N*(M*a+2*N*b)=b := by
    exact ⟨by linear_combination a * hu, by linear_combination b * hu⟩
  have h' (a b : ℤ) :
      M*(M*a-2*N*b)+2*N*(M*b-N*a)=a ∧ N*(M*a-2*N*b)+M*(M*b-N*a)=b := by
    exact ⟨by linear_combination a * hu, by linear_combination b * hu⟩
  constructor
  · apply Function.LeftInverse.injective (g := inv)
    rintro ⟨a,b⟩
    exact Prod.ext (h a b).1 (h a b).2
  · rintro ⟨a,b⟩
    exact ⟨inv (a,b), Prod.ext (h' a b).1 (h' a b).2⟩

/-- Exact signed error, scaled center and conjugate correction. -/
theorem seed_coordinates {x M N W Q t a b T : ℝ}
    (hs : x*x=2) (hu : (M-N*x)*W=1) (hw : W=M+N*x) (hw0 : 0<W)
    (hq : Q=t*W) :
    Q*((M*a+2*N*b)-(N*a+M*b)*x)=t*(a-b*x) ∧
    ((N*a+M*b)-Q*T)/W=b-t*T+N/W*(a-b*x) ∧
    (2*x)*(N/W)=1-1/W^2 := by
  have err : M*a+2*N*b-(N*a+M*b)*x=(M-N*x)*(a-b*x) := by
    linear_combination -(N*b)*hs
  refine ⟨?_, ?_, ?_⟩
  · rw [err,hq]
    linear_combination t*(a-b*x)*hu
  · field_simp [hw0.ne']
    rw [hq, hw]
    ring
  · have id : (2*x)*N*W = W^2-1 := by
      rw [hw] at hu ⊢
      linear_combination -hu
    field_simp [hw0.ne']
    linear_combination W * id

theorem seed_last_digit (j : ℕ) (a b : ℤ) :
    ((FixedHSimultaneousLift.unit^j).im*a + (FixedHSimultaneousLift.unit^j).re*b) % 10
    = b % 10 := by
  have h := FixedHSimultaneousLift.unit_residues j
  simp [Int.add_emod, Int.mul_emod, h.1, h.2]

/-- Sieve and bad approximation prevent a cluster at nearby times. -/
theorem short_return_gap {P M v D E : ℝ} (hp : 1≤P) (hm : 0≤M) (hv : 0≤v)
    (badApprox : 1≤4 * |D| * |E|) (hD : |D|≤M*P) (hE : |E|≤(P+1)*v) :
    1 ≤ 8*M*P^2*v := by
  have h := mul_le_mul hD hE (abs_nonneg E) (mul_nonneg hm (by linarith))
  calc
    1 ≤ 4*(|D| * |E|) := by linarith
    _ ≤ 4*((M*P)*((P+1)*v)) := by linarith
    _ ≤ 8*M*P^2*v := by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hm
      (show 0≤P by linarith)) (sub_nonneg.mpr hp)) hv]

theorem sieve_difference (i j b : ℤ) (hk : i%10 = 0) (hb : b%10 ≠ 0) :
    i*j-b ≠ 0 := by
  intro eq
  have he : b=i*j := by omega
  simp [he, Int.mul_emod, hk] at hb

/-- Exact finite expansion separating the near-pair, remote-correlation and
removed first-moment terms in a one-step PGF update. -/
theorem pgf_one_step {ι : Type*} (A : Finset ι) (w Z V F : ι → ℝ) (z μ : ℝ) :
    (∑ i ∈ A, w i * Z i * (1+(z-1)*F i)) -
      (1+(z-1)*μ) * (∑ i ∈ A, w i * Z i) =
    (1-z) * ((∑ i ∈ A, w i * (V i-Z i)*F i) -
      (∑ i ∈ A, w i * V i*(F i-μ)) - μ*(∑ i ∈ A, w i*(V i-Z i))) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [sum_insert ha]
    linear_combination ih

/-- Time-dependent row probabilities also cover disjoint marked boxes. -/
theorem pgf_product_iteration (P u : ℕ → ℝ) (hu : ∀ i, 0≤u i ∧ u i≤1)
    (initial : P 0=1) (n : ℕ) :
    |P n-(∏ i ∈ range n, u i)| ≤ ∑ i ∈ range n, |P (i+1)-u i*P i| := by
  induction n with
  | zero => simp [initial]
  | succ n ih =>
    rw [sum_range_succ, prod_range_succ]
    let v := ∏ i ∈ range n, u i
    have decomp : P (n+1)-v*u n=(P (n+1)-u n*P n)+u n*(P n-v) := by ring
    change |P (n+1)-v*u n| ≤ _
    rw [decomp]
    calc
      _ ≤ |P (n+1)-u n*P n| + |u n*(P n-v)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg (hu n).1]
        change |P n - v| ≤ _ at ih
        linarith [mul_le_mul_of_nonneg_right (hu n).2 (abs_nonneg (P n-v))]

theorem pgf_iteration (P : ℕ → ℝ) (u : ℝ) (hu : 0≤u) (hu' : u≤1)
    (initial : P 0=1) (n : ℕ) :
    |P n-u^n| ≤ ∑ i ∈ range n, |P (i+1)-u*P i| := by
  simpa using pgf_product_iteration P (fun _ => u) (fun _ => ⟨hu,hu'⟩) initial n

/-- Coordinates for a nonintegral quadratic irrational as well. Here W times
the contracting conjugate equation has already cleared the inverse. -/
theorem two_embeddings {x y W a b p B : ℝ} (different : x ≠ y) (hw : W ≠ 0)
    (expanding : p-B*y=W*(a-b*y)) (contracting : W*(p-B*x)=a-b*x) :
    B/W = b + (1-1/W^2)*(a-b*x)/(x-y) := by
  have h : (x-y)*W*B=(x-y)*W^2*b+(W^2-1)*(a-b*x) := by
    linear_combination W*expanding - contracting
  field_simp [hw, sub_ne_zero.mpr different]
  linear_combination W * h

open Filter Topology

/-- In the critical scaling a vanishing total one-step error implies the
Poisson generating-function limit, for each fixed argument z in (0,1). -/
theorem critical_pgf_limit (P : ℕ → ℕ → ℝ) (t : ℝ) (ht : t ≤ 0)
    (initial : ∀ n, P n 0=1)
    (errors : Tendsto (fun n : ℕ => ∑ i ∈ range n,
      |P n (i+1)-(1+t/(n:ℝ))*P n i|) atTop (𝓝 0)) :
    Tendsto (fun n => P n n) atTop (𝓝 (Real.exp t)) := by
  have diff : Tendsto (fun n : ℕ => P n n-(1+t/(n:ℝ))^n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds errors
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · obtain ⟨N,hN⟩ := exists_nat_gt (-t)
      filter_upwards [eventually_ge_atTop (N+1)] with n hn
      have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
      have hnN : (N:ℝ)≤n := by exact_mod_cast (show N≤n by omega)
      have lo : 0≤1+t/(n:ℝ) := by
        have : -(1:ℝ) ≤ t/n := (le_div_iff₀ hn').mpr (by linarith)
        linarith
      have hi : 1+t/(n:ℝ)≤1 := by linarith [div_nonpos_of_nonpos_of_nonneg ht hn'.le]
      exact pgf_iteration (P n) _ lo hi (initial n) n
  have limit := diff.add (tendsto_one_plus_div_pow_exp t)
  simpa using limit

end DecimalBlocks.FixedHCriticalPoisson
