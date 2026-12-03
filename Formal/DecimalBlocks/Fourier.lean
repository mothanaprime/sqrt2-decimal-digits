import DecimalBlocks.RealDigits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-! Finite exponential-sum and trigonometric-minorant criteria for a fixed
decimal shift orbit. The cancellation hypotheses are explicit. -/
namespace DecimalBlocks.Fourier

open Filter Finset
open scoped Topology

noncomputable section

def phase (x : ℝ) (h n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * h * (10 : ℝ)^n * x : ℝ) : ℂ) * Complex.I)

def average (x : ℝ) (h N : ℕ) : ℂ :=
  (∑ n ∈ range N, phase x h n) / (N : ℂ)

theorem phase_ten (x : ℝ) (h n : ℕ) : phase x (10*h) n = phase x h (n+1) := by
  unfold phase
  push_cast
  rw [pow_succ]
  ring_nf

theorem norm_phase (x : ℝ) (h n : ℕ) : ‖phase x h n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem telescope (x : ℝ) (h N : ℕ) :
    average x (10*h) N - average x h N = (phase x h N - phase x h 0)/(N : ℂ) := by
  unfold average
  simp_rw [phase_ten]
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; abel

theorem telescope_bound (x : ℝ) (h N : ℕ) :
    ‖average x (10*h) N - average x h N‖ ≤ 2/(N : ℝ) := by
  rw [telescope, norm_div]
  have hnorm : ‖(N : ℂ)‖ = (N : ℝ) := by simp
  rw [hnorm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (norm_sub_le _ _).trans (by rw [norm_phase, norm_phase]; norm_num)

/-- Iterating the endpoint identity costs at most 2j/N. -/
theorem telescope_power_bound (x : ℝ) (h j N : ℕ) :
    ‖average x (10^j*h) N - average x h N‖ ≤ (2*(j:ℝ))/(N:ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hz : 10^(j+1)*h = 10*(10^j*h) := by rw [pow_succ]; ring
    rw [hz]
    calc
      _ = ‖(average x (10*(10^j*h)) N - average x (10^j*h) N) +
            (average x (10^j*h) N - average x h N)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ 2/(N:ℝ) + (2*(j:ℝ))/(N:ℝ) :=
        add_le_add (telescope_bound x (10^j*h) N) ih
      _ = _ := by push_cast; ring

theorem telescope_tendsto (x : ℝ) (h : ℕ) :
    Tendsto (fun N => average x (10*h) N - average x h N) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ => norm_nonneg _) (telescope_bound x h)
      (tendsto_const_div_atTop_nhds_zero_nat 2)

/-- Only positive frequencies not divisible by ten need to be tested. -/
theorem cancellation_of_primitive (x : ℝ) (D : ℕ)
    (primitive : ∀ h : ℕ, 0 < h → h ≤ D → ¬10 ∣ h → Tendsto (average x h) atTop (𝓝 0))
    (h : ℕ) (hp : 0 < h) (hD : h ≤ D) : Tendsto (average x h) atTop (𝓝 0) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hd : 10 ∣ h
    · obtain ⟨r,rfl⟩ := hd
      have hr := ih r (by omega) (by omega) (by omega)
      simpa using (telescope_tendsto x r).add hr
    · exact primitive h hp hD hd

def indicator (hit : ℕ → Bool) (n : ℕ) : ℝ := if hit n then 1 else 0

def hitDensity (hit : ℕ → Bool) (N : ℕ) : ℝ :=
  (∑ n ∈ range N, indicator hit n)/(N : ℝ)

theorem hitDensity_eq_card (hit : ℕ → Bool) (N : ℕ) :
    hitDensity hit N = (((range N).filter (fun n => hit n)).card : ℝ) / N := by
  simp [hitDensity, indicator, Finset.sum_boole]

private theorem indicator_le_one (hit : ℕ → Bool) (n : ℕ) : indicator hit n ≤ 1 := by
  simp only [indicator]
  split <;> norm_num

theorem hitDensity_le_one (hit : ℕ → Bool) (N : ℕ) : hitDensity hit N ≤ 1 := by
  cases N with
  | zero => simp [hitDensity]
  | succ N =>
    apply (div_le_iff₀ (by positivity : 0 < ((N+1 : ℕ) : ℝ))).mpr
    calc
      _ ≤ ∑ _n ∈ range (N+1), (1:ℝ) := sum_le_sum (fun i _ => indicator_le_one hit i)
      _ = _ := by simp

/-- A pointwise trigonometric minorant with constant term A gives a finite
sample inequality without any assumption on x or the Fourier averages. -/
theorem finite_minorant (x A : ℝ) (H : Finset ℕ) (c : ℕ → ℂ) (hit : ℕ → Bool)
    (minorant : ∀ n, A + ∑ h ∈ H, (c h * phase x h n).re ≤ indicator hit n)
    (N : ℕ) (hN : 0 < N) :
    A + ∑ h ∈ H, (c h * average x h N).re ≤ hitDensity hit N := by
  have hav (h : ℕ) : (c h * average x h N).re =
      (∑ n ∈ range N, (c h * phase x h n).re)/(N : ℝ) := by
    unfold average
    rw [← mul_div_assoc, mul_sum, ← Complex.re_sum]
    exact Complex.div_ofReal_re _ _
  simp_rw [hav]
  rw [hitDensity, ← sum_div]
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  apply (le_div_iff₀ hp).mpr
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  have summed := Finset.sum_le_sum (s := range N) (fun n _ => minorant n)
  rw [sum_add_distrib, Finset.sum_comm (s := range N) (t := H)] at summed
  simpa [mul_comm] using summed

theorem finite_norm_bound (x A : ℝ) (H : Finset ℕ) (c : ℕ → ℂ) (hit : ℕ → Bool)
    (minorant : ∀ n, A + ∑ h ∈ H, (c h * phase x h n).re ≤ indicator hit n)
    (N : ℕ) (hN : 0 < N) :
    A - ∑ h ∈ H, ‖c h‖ * ‖average x h N‖ ≤ hitDensity hit N := by
  apply le_trans _ (finite_minorant x A H c hit minorant N hN)
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro h _
  rw [← norm_mul]
  exact (abs_le.mp (Complex.abs_re_le_norm _)).1

/-- A finite trigonometric minorant and cancellation on its support give its
constant term as a lower bound for the lower density of actual hits. -/
theorem minorant_liminf (x A : ℝ) (H : Finset ℕ) (c : ℕ → ℂ) (hit : ℕ → Bool)
    (minorant : ∀ n, A + ∑ h ∈ H, (c h * phase x h n).re ≤ indicator hit n)
    (cancel : ∀ h ∈ H, Tendsto (average x h) atTop (𝓝 0)) :
    A ≤ liminf (hitDensity hit) atTop := by
  have hm (h : ℕ) (hh : h ∈ H) :
      Tendsto (fun N => (c h * average x h N).re) atTop (𝓝 0) := by
    have hz := (tendsto_const_nhds (x := c h)).mul (cancel h hh)
    simpa using Complex.continuous_re.continuousAt.tendsto.comp hz
  have hsum : Tendsto (fun N => A + ∑ h ∈ H, (c h * average x h N).re) atTop (𝓝 A) := by
    simpa using (tendsto_const_nhds (x := A)).add (tendsto_finset_sum H hm)
  rw [← hsum.liminf_eq]
  apply liminf_le_liminf _ hsum.isBoundedUnder_ge
    (isCoboundedUnder_ge_of_le atTop (hitDensity_le_one hit))
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact finite_minorant x A H c hit minorant N hN

/-- A positive-mean minorant and finitely many primitive-frequency tests
suffice for strictly positive lower density. -/
theorem positive_density_of_primitive (x A : ℝ) (hA : 0 < A) (D : ℕ)
    (H : Finset ℕ) (support : ∀ h ∈ H, 0 < h ∧ h ≤ D) (c : ℕ → ℂ) (hit : ℕ → Bool)
    (minorant : ∀ n, A + ∑ h ∈ H, (c h * phase x h n).re ≤ indicator hit n)
    (primitive : ∀ h : ℕ, 0 < h → h ≤ D → ¬10 ∣ h → Tendsto (average x h) atTop (𝓝 0)) :
    0 < liminf (hitDensity hit) atTop :=
  hA.trans_le (minorant_liminf x A H c hit minorant (fun h hh =>
    cancellation_of_primitive x D primitive h (support h hh).1 (support h hh).2))

/-- The orbit hit used for a decimal cylinder [a/B,(a+1)/B). -/
def cylinderHit (x : ℝ) (a B n : ℕ) : Bool := by
  classical
  exact decide (Int.fract ((10:ℝ)^n*x) ∈ Set.Ico ((a:ℝ)/B) ((a+1:ℝ)/B))

/-- The interval hit agrees with the standard integer-valued block, including
the half-open endpoint convention and blocks with leading zeroes. -/
theorem cylinderHit_iff_block (x : ℝ) (a n k : ℕ) :
    cylinderHit x a (10^k) n = true ↔ radixBlock 10 n k x = (a : ℤ) := by
  classical
  simpa [cylinderHit, Set.mem_Ico] using
    (radixBlock_mul_eq_iff 10 n k (by decide) 1 (a:ℤ) x).symm

/-- On the complement of an arc of angular radius α, its companion cosine
is at most cos α. Using both sides of the circle handles wraparound. -/
private theorem cosine_outside_arc (t α : ℝ) (hα : 0 ≤ α)
    (lo : α ≤ |t|) (hi : |t| ≤ 2*Real.pi-α) : Real.cos t ≤ Real.cos α := by
  rw [← Real.cos_abs t]
  by_cases small : |t| ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hα small lo
  · rw [← Real.cos_two_pi_sub |t|]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hα (by linarith) (by linarith)

/-- For every decimal cylinder (including the first and last), the required
sign condition holds on its complement. -/
theorem cosine_outside_cylinder (x : ℝ) (a B n : ℕ) (ha : a < B)
    (miss : cylinderHit x a B n = false) :
    Real.cos (2*Real.pi*(Int.fract ((10:ℝ)^n*x) - ((a:ℝ)+1/2)/B)) ≤
      Real.cos (Real.pi/B) := by
  classical
  let u := Int.fract ((10:ℝ)^n*x)
  let v := ((a:ℝ)+1/2)/B
  let r := 1/(2*(B:ℝ))
  have hB : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have ha' : (a:ℝ)+1 ≤ B := by exact_mod_cast (show a+1≤B by omega)
  have hu₀ : 0 ≤ u := Int.fract_nonneg _
  have hu₁ : u < 1 := Int.fract_lt_one _
  have vl : v-r=(a:ℝ)/B := by dsimp [v,r]; field_simp; ring
  have vr : v+r=((a:ℝ)+1)/B := by dsimp [v,r]; field_simp; ring
  have v₀ : 0 ≤ v-r := by rw [vl]; positivity
  have v₁ : v+r ≤ 1 := by rw [vr,div_le_iff₀ hB]; linarith
  have out : ¬ (v-r ≤ u ∧ u < v+r) := by
    rw [vl,vr]
    simpa [cylinderHit,u,Set.mem_Ico] using miss
  have lo : r ≤ |u-v| := by
    by_cases h : 0 ≤ u-v
    · rw [abs_of_nonneg h]; by_contra! h'; exact out ⟨by linarith,by linarith⟩
    · rw [abs_of_neg (lt_of_not_ge h)]; by_contra! h'; exact out ⟨by linarith,by linarith⟩
  have hi : |u-v| ≤ 1-r := abs_le.mpr ⟨by linarith,by linarith⟩
  have twopi : 0 ≤ 2*Real.pi := by positivity
  have scaled : 2*Real.pi*r=Real.pi/B := by dsimp [r]; field_simp; ring
  apply cosine_outside_arc _ _ (by positivity)
  · change _ ≤ |2*Real.pi*(u-v)|
    rw [abs_mul,abs_of_nonneg twopi,← scaled]
    exact mul_le_mul_of_nonneg_left lo twopi
  · change |2*Real.pi*(u-v)| ≤ _
    rw [abs_mul,abs_of_nonneg twopi,← scaled]
    nlinarith [mul_le_mul_of_nonneg_left hi twopi]

/-- Normalize the real trigonometric sign polynomial (cos t-c)|z|².
The hypothesis on points outside the cylinder and an amplitude bound suffice. -/
theorem cosine_minorant (hit : ℕ → Bool) (n : ℕ) (t c V : ℝ) (z : ℂ)
    (hc : c < 1) (hV : 0 < V) (hz : ‖z‖ ≤ V)
    (outside : hit n = false → Real.cos t ≤ c) :
    ((Real.cos t-c)*‖z‖^2)/((1-c)*V^2) ≤ indicator hit n := by
  have hp : 0 < (1-c)*V^2 := mul_pos (sub_pos.mpr hc) (sq_pos_of_pos hV)
  cases he : hit n with
  | false =>
    simp only [indicator, he, Bool.false_eq_true, if_false]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (outside he)) (sq_nonneg _)) hp.le
  | true =>
    simp only [indicator, he, if_true]
    apply (div_le_iff₀ hp).mpr
    rw [one_mul]
    calc
      (Real.cos t-c)*‖z‖^2 ≤ (1-c)*‖z‖^2 :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right (Real.cos_le_one _) _) (sq_nonneg _)
      _ ≤ (1-c)*V^2 := mul_le_mul_of_nonneg_left
        (by nlinarith [norm_nonneg z, mul_nonneg (sub_nonneg.mpr hz) (add_nonneg hV.le (norm_nonneg z))])
        (sub_nonneg.mpr hc.le)

end
end DecimalBlocks.Fourier
