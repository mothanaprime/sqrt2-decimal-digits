import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Tactic

namespace DecimalBlocks.FixedHSuperlogMoments

open Finset

/-- Transfer of a polynomial moment from its constituent characters. The
frequency bound is additive, including arbitrarily small combinations. -/
theorem shifted_power_transfer {ι : Type*} (S : Finset ι)
    (χ : ℝ → ℝ → ℂ) (add : ∀ a b x, χ (a+b) x = χ a x * χ b x)
    (coeff : ι → ℂ) (freq : ι → ℝ) (D : (ℝ → ℂ) →ₗ[ℂ] ℂ)
    {K err : ℝ} (hK : ∀ i ∈ S, |freq i| ≤ K)
    (n : ℕ) (a : ℝ)
    (test : ∀ u : ℝ, |u-a| ≤ n*K → ‖D (χ u)‖ ≤ err) :
    ‖D (fun x => χ a x * (∑ i ∈ S, coeff i * χ (freq i) x)^n)‖ ≤
      err*(∑ i ∈ S, ‖coeff i‖)^n := by
  induction n generalizing a with
  | zero =>
    simpa using test a (by simp)
  | succ n ih =>
    let P : ℝ → ℂ := fun x => ∑ i ∈ S, coeff i * χ (freq i) x
    have expand : (fun x => χ a x * P x ^ (n+1)) =
        ∑ i ∈ S, coeff i • (fun x => χ (a+freq i) x * P x ^ n) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add, pow_succ]
      nth_rw 2 [show P x = ∑ i ∈ S, coeff i * χ (freq i) x from rfl]
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have each (i : ι) (hi : i ∈ S) :
        ‖D (fun x => χ (a+freq i) x * P x ^ n)‖ ≤ err*(∑ j ∈ S, ‖coeff j‖)^n := by
      apply ih
      intro u hu
      apply test
      have h := abs_le.mp hu
      have f := abs_le.mp (hK i hi)
      rw [Nat.cast_succ, add_mul, one_mul]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    change ‖D (fun x => χ a x * P x ^ (n+1))‖ ≤ _
    rw [expand, map_sum]
    calc
      _ ≤ ∑ i ∈ S, ‖D (coeff i • (fun x => χ (a+freq i) x * P x ^ n))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ S, ‖coeff i‖ * (err*(∑ j ∈ S, ‖coeff j‖)^n) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [map_smul, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (each i hi) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, pow_succ]; ring

/-- Actual complex exponentials satisfy the additive-frequency hypotheses.
The factor 2π may be included in the frequencies. -/
theorem exponential_power_transfer {ι : Type*} (S : Finset ι)
    (coeff : ι → ℂ) (freq : ι → ℝ) (D : (ℝ → ℂ) →ₗ[ℂ] ℂ)
    {K err : ℝ} (hK : ∀ i ∈ S, |freq i| ≤ K) (n : ℕ)
    (test : ∀ u : ℝ, |u| ≤ n*K →
      ‖D (fun x => Complex.exp (Complex.I * (u:ℂ) * (x:ℂ)))‖ ≤ err) :
    ‖D (fun x => (∑ i ∈ S, coeff i * Complex.exp (Complex.I * (freq i:ℂ) * (x:ℂ)))^n)‖
      ≤ err*(∑ i ∈ S, ‖coeff i‖)^n := by
  let χ := fun (u x : ℝ) => Complex.exp (Complex.I * (u:ℂ) * (x:ℂ))
  have hχ (a b x : ℝ) : χ (a+b) x = χ a x * χ b x := by
    dsimp [χ]
    rw [← Complex.exp_add, Complex.ofReal_add]
    congr 1
    ring
  have h := shifted_power_transfer S χ hχ coeff freq D hK n 0 (by simpa [χ] using test)
  simpa [χ] using h

open MeasureTheory

private theorem integral_extension (μ : Measure ℝ) :
    ∃ T : (ℝ → ℂ) →ₗ[ℂ] ℂ, ∀ f, Integrable f μ → T f = ∫ x, f x ∂μ := by
  let V : Submodule ℂ (ℝ → ℂ) :=
    { carrier := {f | Integrable f μ}
      zero_mem' := integrable_zero _ _ _
      add_mem' := fun hf hg => Integrable.add hf hg
      smul_mem' := fun c _ hf => Integrable.smul c hf }
  let I : V →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f.val x ∂μ
      map_add' := fun f g => integral_add (show Integrable f.val μ from f.property)
        (show Integrable g.val μ from g.property)
      map_smul' := fun c f => integral_smul c f.val }
  obtain ⟨T,hT⟩ := I.exists_extend
  exact ⟨T, fun f hf => LinearMap.congr_fun hT (⟨f,hf⟩ : V)⟩

/-- The actual integrals of finite measures may be used, including a
restricted empirical measure and a restricted log-uniform reference law. -/
theorem measure_moment_transfer {ι : Type*} (S : Finset ι) (coeff : ι → ℂ) (freq : ι → ℝ)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {K err : ℝ} (hK : ∀ i ∈ S, |freq i| ≤ K) (n : ℕ)
    (test : ∀ u : ℝ, |u| ≤ n*K →
      ‖(∫ x : ℝ, Complex.exp (Complex.I * (u:ℂ) * (x:ℂ)) ∂μ) -
       (∫ x : ℝ, Complex.exp (Complex.I * (u:ℂ) * (x:ℂ)) ∂ν)‖ ≤ err) :
    let P := fun x : ℝ => ∑ i ∈ S, coeff i * Complex.exp (Complex.I * (freq i:ℂ) * (x:ℂ))
    ‖(∫ x, P x ^ n ∂μ) - (∫ x, P x ^ n ∂ν)‖ ≤ err*(∑ i ∈ S, ‖coeff i‖)^n := by
  let χ := fun (u x : ℝ) => Complex.exp (Complex.I * (u:ℂ) * (x:ℂ))
  let P := fun x => ∑ i ∈ S, coeff i * χ (freq i) x
  have cn (u x : ℝ) : ‖χ u x‖ = 1 := by
    dsimp [χ]
    rw [show Complex.I * (u:ℂ) * (x:ℂ) = ((u*x:ℝ):ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have cont (u : ℝ) : Continuous (χ u) := by dsimp [χ]; fun_prop
  have chi_int (ρ : Measure ℝ) [IsFiniteMeasure ρ] (u : ℝ) : Integrable (χ u) ρ := by
    apply (integrable_const (μ := ρ) (1:ℝ)).mono' (cont u).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => (cn u x).le
  have pc : Continuous P := by
    dsimp [P]
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul (cont (freq i)))
  have poly_int (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Integrable (fun x => P x ^ n) ρ := by
    apply (integrable_const (μ := ρ) ((∑ i ∈ S, ‖coeff i‖)^n)).mono'
      (pc.pow n).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc
      ‖P x‖ ≤ ∑ i ∈ S, ‖coeff i * χ (freq i) x‖ := norm_sum_le _ _
      _ = _ := by simp [norm_mul, cn]
  obtain ⟨A,hA⟩ := integral_extension μ
  obtain ⟨B,hB⟩ := integral_extension ν
  have bound := exponential_power_transfer S coeff freq (A-B) hK n (by
    intro u hu
    change ‖A (χ u)-B (χ u)‖ ≤ err
    rw [hA _ (chi_int μ u), hB _ (chi_int ν u)]
    exact test u hu)
  change ‖A (fun x => P x ^ n)-B (fun x => P x ^ n)‖ ≤ _ at bound
  rw [hA _ (poly_int μ), hB _ (poly_int ν)] at bound
  exact bound

theorem window_exponent {t : ℝ} (ht : 0 < t) (δ : ℝ) :
    t^(3:ℝ) / (t^(1+δ))^(2:ℝ) = t^(1-2*δ) := by
  rw [← Real.rpow_mul ht.le, ← Real.rpow_sub ht]
  congr 1
  ring

open Filter Topology

/-- The high-frequency saving at a log^(1+δ) window absorbs every fixed
log-power coefficient loss precisely in the claimed open range. -/
theorem superlog_saving (δ c A : ℝ) (hδ : δ < 1/2) (hc : 0 < c) :
    Tendsto (fun H : ℝ => (Real.log H)^A *
      Real.exp (-c * ((Real.log H)^(3:ℝ) / ((Real.log H)^(1+δ))^(2:ℝ))))
      atTop (𝓝 0) := by
  let p := 1-2*δ
  have hp : 0 < p := by dsimp [p]; linarith
  have main := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A/p) c hc).comp
    (tendsto_rpow_atTop hp)
  apply (main.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with H hH
  have ht := Real.log_pos hH
  dsimp only [Function.comp_apply]
  rw [window_exponent ht δ, ← Real.rpow_mul ht.le]
  have identity : p*(A/p)=A := by field_simp
  rw [identity]

end DecimalBlocks.FixedHSuperlogMoments
