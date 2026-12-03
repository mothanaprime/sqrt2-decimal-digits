import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowIntervalScales

/-- Sum of the three local means before subtracting each one from its pair. -/
theorem local_means (c s a w₂ w₅ : ℝ) (weights : w₂+w₅=1) :
    (-(1-c)*s+(1+c*a*s))/2+(0-w₂)/2+(0-w₅)/2 = -(1-c-c*a)*s/2 := by
  linear_combination -weights/2

/-- Subtracting the local mean gives zero sum separately at each place. -/
theorem centered_pair (u v : ℝ) : (u-(u+v)/2)+(v-(u+v)/2)=0 := by ring

/-- A common multiplicative height interval gives the same factor between
physical times after taking the common positive power. -/
theorem time_from_height {Q M i j w : ℝ} (hQ : 0 ≤ Q) (hM : 0 < M) (hw : 0 ≤ w)
    (lo : Q ≤ (10:ℝ)^(M*i)) (hi : (10:ℝ)^(M*j) ≤ Q^w) : j ≤ w*i := by
  have h := hi.trans (Real.rpow_le_rpow hQ lo hw)
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 10)] at h
  have h' := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<10)).mp h
  exact le_of_mul_le_mul_left (by nlinarith only [h'] : M*j ≤ M*(w*i)) hM

/-- If two depths fall in the same slope band and height interval, the ratio
of their decimal scales is bounded independently of the common height. -/
theorem scale_factor {y i j t u s a w : ℝ} {k l : ℕ}
    (hy : 0 < y) (hi : 0 ≤ i) (hj : 0 ≤ j) (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hw : 0 ≤ w) (tlo : s ≤ t) (uhi : u ≤ a*s) (times : j ≤ w*i)
    (first : y*(10:ℝ)^k=i*t) (second : y*(10:ℝ)^l=j*u) :
    (10:ℝ)^l ≤ (a*w)*10^k := by
  apply le_of_mul_le_mul_left (a := y) _ hy
  calc
    y*10^l = j*u := second
    _ ≤ j*(a*s) := mul_le_mul_of_nonneg_left uhi hj
    _ ≤ (w*i)*(a*s) := mul_le_mul_of_nonneg_right times (mul_nonneg ha hs)
    _ = (a*w)*(i*s) := by ring
    _ ≤ (a*w)*(i*t) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left tlo hi) (mul_nonneg ha hw)
    _ = y*((a*w)*10^k) := by rw [← first]; ring

/-- The ratio estimate in ordinary real logarithms (the indices themselves
are natural numbers). -/
theorem log_scale_span {k l : ℕ} {factor : ℝ} (hf : 0 < factor)
    (ratio : (10:ℝ)^l ≤ factor*10^k) :
    ((l:ℝ)-k)*Real.log 10 ≤ Real.log factor := by
  have h := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<10) l) ratio
  rw [Real.log_pow, Real.log_mul hf.ne' (pow_ne_zero k (by norm_num)), Real.log_pow] at h
  linarith

/-- One interval contains at most `K` scale indices whenever its multiplicative
factor is strictly below 10^K. This includes an empty collection. -/
theorem interval_scale_count (scales : Finset ℕ) (K : ℕ) {factor : ℝ}
    (width : factor < (10:ℝ)^K)
    (pair : ∀ i ∈ scales, ∀ j ∈ scales, i ≤ j → (10:ℝ)^j ≤ factor*10^i) :
    scales.card ≤ K := by
  rcases scales.eq_empty_or_nonempty with h|h
  · simp [h]
  let i := scales.min' h
  have inside : scales ⊆ Finset.Ico i (i+K) := by
    intro j hj
    have ij : i ≤ j := Finset.min'_le _ _ hj
    have upper := pair i (Finset.min'_mem _ _) j hj ij
    have strict : (10:ℝ)^j < 10^(i+K) := by
      calc _ ≤ _ := upper
           _ < (10:ℝ)^K*10^i := mul_lt_mul_of_pos_right width (by positivity)
           _ = 10^(i+K) := by rw [pow_add, mul_comm]
    exact Finset.mem_Ico.mpr ⟨ij,(pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<10)).mp strict⟩
  simpa using Finset.card_le_card inside

/-- Rearranging the height inequality keeps its additive constant explicit. -/
theorem roth_rearrange {i L c f C : ℝ}
    (ineq : i+L ≤ (2+f)*(i+c*L)+C) :
    (1-(2+f)*c)*L ≤ (1+f)*i+C := by linarith only [ineq]

theorem roth_depth_bound {i L c f C : ℝ} (den : (2+f)*c < 1)
    (ineq : i+L ≤ (2+f)*(i+c*L)+C) : L ≤ ((1+f)*i+C)/(1-(2+f)*c) := by
  apply (le_div_iff₀ (sub_pos.mpr den)).mpr
  simpa [mul_comm L] using roth_rearrange ineq

/-- Failure at depth L and a large Dirichlet budget place the witness inside
the lower half-interval, strictly below its allowed denominator threshold. -/
theorem dirichlet_two_thresholds {l m z L : ℝ}
    (hl : 0 ≤ l) (hL : 0 ≤ L) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (budget : (1+z)*L/2 ≤ m) (miss : l+m < L) :
    l < (1-z)*L/2 ∧ (1+z)*l < (1-z)*m ∧
    l < (1-z)*(l+m)/2 ∧ L/2 ≤ l+m ∧ l+m < L := by
  have short : l < (1-z)*L/2 := by linarith only [budget,miss]
  have tilted : (1+z)*l < (1-z)*m := by
    calc
      (1+z)*l < (1+z)*((1-z)*L/2) := mul_lt_mul_of_pos_left short (by linarith)
      _ = (1-z)*((1+z)*L/2) := by ring
      _ ≤ (1-z)*m := mul_le_mul_of_nonneg_left budget (sub_nonneg.mpr hz')
  exact ⟨short,tilted,by linarith only [tilted],
    by nlinarith only [hl,budget,mul_nonneg hz hL],miss⟩

/-- A lower bound at all intermediate depths forces this very Dirichlet
witness to attain the final depth. -/
theorem witness_attains_depth {err l m z L : ℝ}
    (hl : 0 ≤ l) (hL : 0 ≤ L) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (budget : (1+z)*L/2 ≤ m) (approx : err ≤ (10:ℝ)^(-(l+m)))
    (lower : ∀ d ∈ Set.Ico (L/2) L, err ≤ (10:ℝ)^(-d) → (1-z)*d/2 ≤ l) :
    err ≤ (10:ℝ)^(-L) := by
  by_cases reached : L ≤ l+m
  · exact approx.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg reached))
  · have miss := lt_of_not_ge reached
    obtain ⟨_,_,tooSmall,lo,hi⟩ := dirichlet_two_thresholds hl hL hz hz' budget miss
    exact ((not_lt_of_ge (lower (l+m) ⟨lo,hi⟩ approx)) tooSmall).elim

/-- Simultaneous upper bounds for the individual tails. The witness may
differ with the tail. An arbitrary eligibility predicate preserves, for
example, coprimality of the rational approximation. -/
theorem every_tail_upper {Tail Witness : Type*} (den : Witness → ℕ)
    (err : Tail → Witness → ℝ) (eligible : Tail → Witness → Prop) {z L : ℝ} {B : ℕ}
    (hL : 0 ≤ L) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (budget : (10:ℝ)^((1+z)*L/2) ≤ (B:ℝ))
    (dirichlet : ∀ t, ∃ w, eligible t w ∧ 0 < den w ∧ den w ≤ B ∧
      err t w ≤ 1/((den w:ℝ)*(B:ℝ)))
    (lower : ∀ t w, eligible t w → 0 < den w → den w ≤ B → ∀ d ∈ Set.Ico (L/2) L,
      err t w ≤ (10:ℝ)^(-d) → (10:ℝ)^((1-z)*d/2) ≤ den w) :
    ∀ t, ∃ w, eligible t w ∧ 0 < den w ∧ den w ≤ B ∧ err t w ≤ (10:ℝ)^(-L) := by
  intro t
  obtain ⟨w,ok,hv,cap,approx⟩ := dirichlet t
  have vpos : 0 < (den w:ℝ) := by exact_mod_cast hv
  have Bpos : 0 < (B:ℝ) := by exact_mod_cast hv.trans_le cap
  have ten : (1:ℝ) < 10 := by norm_num
  have pos : (0:ℝ) < 10 := by norm_num
  let l := Real.logb 10 (den w)
  let m := Real.logb 10 B
  have hl : 0 ≤ l := (Real.le_logb_iff_rpow_le ten vpos).mpr (by
    rw [Real.rpow_zero]; exact_mod_cast hv)
  have hm : (1+z)*L/2 ≤ m := (Real.le_logb_iff_rpow_le ten Bpos).mpr budget
  refine ⟨w,ok,hv,cap,witness_attains_depth hl hL hz hz' hm ?_ ?_⟩
  · simpa only [l,m,Real.rpow_neg pos.le,Real.rpow_add pos,
      Real.rpow_logb pos ten.ne' vpos,Real.rpow_logb pos ten.ne' Bpos,one_div] using approx
  · intro d hd small
    exact (Real.le_logb_iff_rpow_le ten vpos).mpr (lower t w ok hv cap d hd small)

/-- Apply finite Dirichlet approximation in mathlib to each actual real
tail. The only number-theoretic input left is the intermediate lower bound. -/
theorem every_real_tail_upper {Tail : Type*} (tail : Tail → ℝ) {z L : ℝ}
    (hL : 0 ≤ L) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (lower : ∀ t (r : ℚ), r.den ≤ ⌈(10:ℝ)^((1+z)*L/2)⌉₊ →
      ∀ d ∈ Set.Ico (L/2) L, |tail t-r| ≤ (10:ℝ)^(-d) →
        (10:ℝ)^((1-z)*d/2) ≤ r.den) :
    ∀ t, ∃ r : ℚ, r.den ≤ ⌈(10:ℝ)^((1+z)*L/2)⌉₊ ∧ |tail t-r| ≤ (10:ℝ)^(-L) := by
  let B := ⌈(10:ℝ)^((1+z)*L/2)⌉₊
  have Bpos : 0 < B := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have BposR : (0:ℝ) < B := by exact_mod_cast Bpos
  have dirichlet (t : Tail) : ∃ r : ℚ, True ∧ 0 < r.den ∧ r.den ≤ B ∧
      |tail t-r| ≤ 1/((r.den:ℝ)*(B:ℝ)) := by
    obtain ⟨r,err,cap⟩ := Real.exists_rat_abs_sub_le_and_den_le (tail t) Bpos
    have denpos : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
    refine ⟨r,trivial,r.den_pos,cap,err.trans ?_⟩
    exact one_div_le_one_div_of_le (mul_pos denpos BposR) (by nlinarith)
  intro t
  obtain ⟨r,_,_,cap,err⟩ := every_tail_upper Rat.den (fun t (r : ℚ) => |tail t-r|)
    (fun _ _ => True) hL hz hz' (Nat.le_ceil _) dirichlet
    (fun t r _ _ cap => lower t r cap) t
  exact ⟨r,cap,err⟩

/-- For V=i+L the archimedean pair and the two finite pairs have exact
spreads V, iw₂, iw₅. The local means add to (2g−L)/2. -/
theorem additive_centering (V i L g w₂ w₅ : ℝ) (height : V=i+L)
    (weights : w₂+w₅=1) :
    ((g-L)+(i+g))/2 = (i+2*g-L)/2 ∧
    ((g-L)+(i+g))/2+(0-i*w₂)/2+(0-i*w₅)/2 = (2*g-L)/2 ∧
    (i+g)-(g-L)=V ∧ 0-(-i*w₂)=i*w₂ ∧ 0-(-i*w₅)=i*w₅ := by
  refine ⟨by ring,?_,by linarith,by ring,by ring⟩
  linear_combination -i*weights/2

/-- In either centered coordinate the absolute error at the place with
weight w is Vw|u−u₀|/2. Both places together have exactly this budget
with w=1. -/
theorem additive_bucket_cost (V i u u₀ w₂ w₅ : ℝ) (hV : 0 ≤ V) (time : i=V*u)
    (w₂pos : 0 ≤ w₂) (w₅pos : 0 ≤ w₅) (weights : w₂+w₅=1) :
    |i*w₂/2-V*u₀*w₂/2|+|i*w₅/2-V*u₀*w₅/2| = V*|u-u₀|/2 := by
  have localCost (w : ℝ) (hw : 0 ≤ w) :
      |i*w/2-V*u₀*w/2| = V*|u-u₀| * w/2 := by
    rw [time, show V*u*w/2-V*u₀*w/2=V*(u-u₀)*w/2 by ring]
    simp [abs_mul,abs_div,abs_of_nonneg hV,abs_of_nonneg hw]
  rw [localCost w₂ w₂pos,localCost w₅ w₅pos]
  linear_combination V*|u-u₀| * weights/2

/-- An additive denominator deficit A at intermediate real depths suffices
for a Dirichlet approximation with denominator at most ceil(10^((L+A)/2))
on each real tail. -/
theorem additive_real_tail_upper {Tail : Type*} (tail : Tail → ℝ) {A L : ℝ}
    (hA : 0 ≤ A)
    (lower : ∀ t (r : ℚ), r.den ≤ ⌈(10:ℝ)^((L+A)/2)⌉₊ →
      ∀ d ∈ Set.Ico (L/2) L, |tail t-r| ≤ (10:ℝ)^(-d) →
        (10:ℝ)^((d-A)/2) ≤ r.den) :
    ∀ t, ∃ r : ℚ, r.den ≤ ⌈(10:ℝ)^((L+A)/2)⌉₊ ∧ |tail t-r| ≤ (10:ℝ)^(-L) := by
  intro t
  let B := ⌈(10:ℝ)^((L+A)/2)⌉₊
  have hB : 0 < B := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨r,dir,cap⟩ := Real.exists_rat_abs_sub_le_and_den_le (tail t) hB
  refine ⟨r,cap,?_⟩
  have vpos : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have Bpos : (0:ℝ) < B := by exact_mod_cast hB
  have ten : (1:ℝ) < 10 := by norm_num
  have pos : (0:ℝ) < 10 := by norm_num
  let l := Real.logb 10 r.den
  let m := Real.logb 10 B
  have hl : 0 ≤ l := (Real.le_logb_iff_rpow_le ten vpos).mpr (by
    rw [Real.rpow_zero]; exact_mod_cast r.den_pos)
  have hm : (L+A)/2 ≤ m := (Real.le_logb_iff_rpow_le ten Bpos).mpr (Nat.le_ceil _)
  have approx : |tail t-r| ≤ (10:ℝ)^(-(l+m)) := by
    simp only [l,m,Real.rpow_neg pos.le,Real.rpow_add pos,
      Real.rpow_logb pos ten.ne' vpos,Real.rpow_logb pos ten.ne' Bpos]
    rw [← one_div]
    exact dir.trans (one_div_le_one_div_of_le (mul_pos vpos Bpos) (by nlinarith))
  by_cases reached : L ≤ l+m
  · exact approx.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg reached))
  · have miss := lt_of_not_ge reached
    have tooSmall : 2*l < (l+m)-A := by linarith
    have back := lower t r cap (l+m) ⟨by linarith,miss⟩ approx
    have forced : ((l+m)-A)/2 ≤ l := (Real.le_logb_iff_rpow_le ten vpos).mpr back
    linarith


/-- In dimension m the logarithms of the numerator and denominator of a
common S-unit cancel between the infinite and finite places, before taking
the local means. -/
theorem sunit_total_exponent {ι : Type*} (S : Finset ι) (m g L : ℝ)
    (num den : ι → ℝ) :
    m * (g + (∑ p ∈ S, den p) - L) + (g + ∑ p ∈ S, num p) +
        ∑ p ∈ S, (-(m * den p) - num p) = (m+1)*g - m*L := by
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- A simultaneous Dirichlet witness missing the requested depth already
violates the additive lower bound at its own precision. -/
theorem simultaneous_gap {m l h L A : ℝ} (enough : L + A ≤ (m+1)*h)
    (miss : l+h < L) : (m+1)*l < m*(l+h)-A := by
  nlinarith

end DecimalBlocks.PrimeWindowIntervalScales
