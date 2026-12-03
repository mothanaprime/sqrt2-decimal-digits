import DecimalBlocks.RidoutWindows
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

namespace DecimalBlocks

/-- Two identical length-k words separated by a shift g produce a repeated
piece of length k+g. Ridout's denominator bound limits the overlap k. -/
theorem ridout_repeated_block {x : ℝ} {t C : ℕ} (ht : 0<t)
    (ridout : RidoutDenominators x t C) (s g k : ℕ) (hg : 0<g)
    (same : radixBlock 10 s k x = radixBlock 10 (s+g) k x) :
    t*k < C+s+(t+1)*g := by
  let q := 10^g-1
  have powbig : 1 < (10:ℕ)^g := one_lt_pow₀ (by decide) hg.ne'
  have hq : 0<q := by dsimp [q]; omega
  have qreal : (q:ℝ) = (10:ℝ)^g-1 := by
    dsimp [q]; rw [Nat.cast_sub powbig.le]; push_cast; rfl
  let P := ⌊(10:ℝ)^(s+g)*x⌋-⌊(10:ℝ)^s*x⌋
  let e := decimalTail x (s+g)-decimalTail x s
  have err : (10:ℝ)^s*q*(x-(P:ℝ)/((10:ℝ)^s*q)) = e := by
    change _ = (((10:ℝ)^(s+g)*x)-↑⌊(10:ℝ)^(s+g)*x⌋)-(((10:ℝ)^s*x)-↑⌊(10:ℝ)^s*x⌋)
    dsimp only [P]
    rw [Int.cast_sub,mul_sub,mul_div_cancel₀ _ (by positivity),qreal,pow_add]
    ring
  have scale : (10:ℝ)^(s*t)*(q:ℝ)^t*|x-(P:ℝ)/((10:ℝ)^s*q)|^t = |e|^t := by
    rw [←err,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (10:ℝ)^s*q by positivity),
        mul_pow,mul_pow,←pow_mul]
  have raw := ridout s q hq P
  have norm : 1 ≤ (10:ℝ)^(C+s)*(q:ℝ)^(t+1)*|e|^t := by
    rw [←scale]
    convert raw using 1
    rw [show C+(t+1)*s=(C+s)+s*t by ring,pow_add,
        show 2*t+1=(t+1)+t by omega,pow_add]
    ring
  rw [radixBlock_eq_floor_fract,radixBlock_eq_floor_fract] at same
  change ⌊(10:ℝ)^k*decimalTail x s⌋=⌊(10:ℝ)^k*decimalTail x (s+g)⌋ at same
  have hcell := Int.floor_eq_iff.mp same
  have l := Int.floor_le ((10:ℝ)^k*decimalTail x (s+g))
  have u := Int.lt_floor_add_one ((10:ℝ)^k*decimalTail x (s+g))
  have cell : (10:ℝ)^k*|e|<1 := by
    rw [←abs_of_nonneg (show (0:ℝ)≤10^k by positivity),←abs_mul,abs_lt]
    dsimp only [e]
    constructor <;> linarith only [hcell.1,hcell.2,l,u]
  have small := pow_lt_pow_left₀ cell (show (0:ℝ)≤10^k*|e| by positivity) ht.ne'
  rw [one_pow,mul_pow,←pow_mul,Nat.mul_comm k] at small
  apply lt_of_not_ge
  intro bad
  have coarse : (10:ℝ)^(C+s)*(q:ℝ)^(t+1) ≤ (10:ℝ)^(t*k) := by
    calc _ ≤ (10:ℝ)^(C+s)*((10:ℝ)^g)^(t+1) := by
              gcongr; linarith only [qreal]
         _ = (10:ℝ)^(C+s+(t+1)*g) := by rw [←pow_mul,←pow_add, Nat.mul_comm (t+1) g]
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) bad
  exact (not_lt_of_ge (norm.trans (mul_le_mul_of_nonneg_right coarse (by positivity)))) small

/-- In a string of repeated gaps h, both the first run of zeros and the
entire repeated word approximate a periodic decimal. Their two inequalities
give a bound on its length L that is uniform in the common gap h. -/
theorem ridout_gap_plateau {x : ℝ} {t C : ℕ} (ht : 0<t)
    (ridout : RidoutDenominators x t C) (s h L : ℕ) (hh : 2 ≤ h) (hL : h ≤ L)
    (zeros : radixBlock 10 s (h-2) x = radixBlock 10 (s+1) (h-2) x)
    (repeated : radixBlock 10 s (L-h) x = radixBlock 10 (s+h) (L-h) x) :
    t^2*L ≤ (3*t+1)*(C+s)+(2*t+1)*(3*t+1) := by
  have first := ridout_repeated_block ht ridout s 1 (h-2) (by decide) zeros
  have second := ridout_repeated_block ht ridout s h (L-h) (by omega) repeated
  have gap : t*h ≤ C+s+3*t+1 := by
    have shift := congrArg (fun n : ℕ => t*n) (Nat.sub_add_cancel hh)
    dsimp only at shift
    nlinarith only [first,shift]
  have span : t*L ≤ C+s+(2*t+1)*h := by
    have shift := congrArg (fun n : ℕ => t*n) (Nat.sub_add_cancel hL)
    dsimp only at shift
    nlinarith only [second,shift]
  have a := Nat.mul_le_mul_left t span
  have b := Nat.mul_le_mul_left (2*t+1) gap
  nlinarith only [a,b]

private theorem block_eq_of_digits {x : ℝ} (hx : 0 ≤ x) (s d k : ℕ)
    (digits : ∀ i < k, realDigitStream x (s+i) = realDigitStream x (s+d+i)) :
    radixBlock 10 s k x = radixBlock 10 (s+d) k x := by
  rw [←wordValue_digits x hx,←wordValue_digits x hx]
  congr 2
  funext i
  exact digits i.val i.isLt

/-- A run of 2s at exactly spacing h is bounded in length directly from the
actual decimal digits. The offset i is zero-based within the segment. -/
theorem ridout_gap_plateau_digits {x : ℝ} (hx : 0 ≤ x) {t C : ℕ} (ht : 0<t)
    (ridout : RidoutDenominators x t C) (s h L : ℕ) (hh : 0 < h) (hL : h ≤ L)
    (digits : ∀ i < L, realDigitStream x (s+i) = if i % h = h-1 then 2 else 0) :
    t^2*L ≤ (3*t+1)*(C+s)+(2*t+1)*(3*t+1) := by
  by_cases unit : h=1
  · subst h
    have whole : radixBlock 10 s (L-1) x = radixBlock 10 (s+1) (L-1) x := by
      apply block_eq_of_digits hx
      intro i hi
      rw [Nat.add_assoc, digits i (by omega), digits (1+i) (by omega)]
      simp
    have cut := ridout_repeated_block ht ridout s 1 (L-1) (by decide) whole
    have back := congrArg (fun n : ℕ => t*n) (Nat.sub_add_cancel hL)
    dsimp only at back
    have span : t*L ≤ C+s+(2*t+1) := by nlinarith only [cut,back]
    calc t^2*L ≤ t*(C+s)+(2*t+1)*t := by nlinarith only [Nat.mul_le_mul_left t span]
         _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
                                 (Nat.mul_le_mul_left _ (by omega))
  apply ridout_gap_plateau ht ridout s h L (by omega) hL
  · apply block_eq_of_digits hx
    intro i hi
    rw [Nat.add_assoc, digits i (by omega), digits (1+i) (by omega)]
    rw [Nat.mod_eq_of_lt (by omega : i<h), Nat.mod_eq_of_lt (by omega : 1+i<h)]
    split <;> split <;> first | rfl | omega
  · apply block_eq_of_digits hx
    intro i hi
    rw [Nat.add_assoc, digits i (by omega), digits (h+i) (by omega), Nat.add_mod_left]

/-- Uniform o(s) for runs in the decimal digits, in an integer formulation. -/
theorem ridout_gap_plateau_sublinear {x : ℝ} (hx : 0 ≤ x)
    (rid : ∀ t : ℕ, 0 < t → ∃ C, RidoutDenominators x t C) (K : ℕ) :
    ∃ S : ℕ, ∀ (s h L : ℕ), S ≤ s → 0 < h → h ≤ L →
      (∀ i < L, realDigitStream x (s+i) = if i % h = h-1 then 2 else 0) →
      K*L ≤ s := by
  let t := 4*K+2
  have ht : 0<t := by dsimp [t]; omega
  obtain ⟨C, hC⟩ := rid t ht
  refine ⟨K*((3*t+1)*C+(2*t+1)*(3*t+1)),?_⟩
  intro s h L large hh hL digits
  have bound := ridout_gap_plateau_digits hx ht hC s h L hh hL digits
  have coeff : K*(3*t+1)+1 ≤ t^2 := by dsimp [t]; nlinarith
  have a := Nat.mul_le_mul_left K bound
  have b := Nat.mul_le_mul_right s coeff
  have prod : t^2*(K*L) ≤ t^2*s := by nlinarith only [a,b,large]
  exact Nat.le_of_mul_le_mul_left prod (pow_pos ht _)

open Filter
open scoped Topology

/-- For consecutive runs of equal gaps in the actual
decimal of x, the log position divided by the number of runs tends to zero. -/
theorem ridout_gap_plateau_starts {x : ℝ} (hx : 0 ≤ x)
    (rid : ∀ t : ℕ, 0 < t → ∃ C, RidoutDenominators x t C)
    (s h : ℕ → ℕ) (hs : StrictMono s) (positive : ∀ j, 0 < s j)
    (hh : ∀ j, 0 < h j) (len : ∀ j, h j ≤ s (j+1) - s j)
    (digits : ∀ j i, i < s (j+1) - s j →
      realDigitStream x (s j+i) = if i % h j = h j-1 then 2 else 0) :
    Tendsto (fun j : ℕ => Real.log (s j)/(j:ℝ)) atTop (𝓝 0) := by
  let slope (j : ℕ) := ((s (j+1):ℝ) - s j) / s j
  have small : Tendsto slope atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨K,largeK⟩ := exists_nat_gt (1/ε)
    have kpos : (0:ℝ)<K := (one_div_pos.mpr hε).trans largeK
    obtain ⟨S, bound⟩ := ridout_gap_plateau_sublinear hx rid K
    filter_upwards [eventually_ge_atTop S] with j hj
    have p : (0:ℝ) < s j := by exact_mod_cast positive j
    have inc := hs.monotone (Nat.le_succ j)
    have h := bound (s j) _ _ (hj.trans (hs.id_le j)) (hh j) (len j) (digits j)
    have h' : (K:ℝ)*((s (j+1):ℝ)-s j) ≤ s j := by
      rw [← Nat.cast_sub inc]
      exact_mod_cast h
    have ineff : 1 < (K:ℝ)*ε := (div_lt_iff₀ hε).mp largeK
    have eps := mul_lt_mul_of_pos_left ineff p
    rw [Real.dist_eq, sub_zero, abs_of_nonneg]
    · dsimp [slope]
      apply (div_lt_iff₀ p).mpr
      apply lt_of_mul_lt_mul_left (a := (K:ℝ)) _ kpos.le
      nlinarith only [h',eps]
    · dsimp [slope]
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast inc)) p.le
  have ratio : Tendsto (fun j : ℕ => (s (j+1):ℝ)/s j) atTop (𝓝 1) := by
    have c : Tendsto (fun j : ℕ => slope j+1) atTop (𝓝 1) := by
      simpa using small.add_const 1
    apply c.congr
    intro j
    dsimp [slope]
    field_simp [Nat.cast_ne_zero.mpr (positive j).ne']
  have diff : Tendsto (fun j : ℕ => Real.log (s (j+1))-Real.log (s j)) atTop (𝓝 0) := by
    have logged := (Real.continuousAt_log one_ne_zero).tendsto.comp ratio
    rw [Real.log_one] at logged
    apply logged.congr
    intro j
    exact Real.log_div (Nat.cast_ne_zero.mpr (positive _).ne') (Nat.cast_ne_zero.mpr (positive _).ne')
  have avg := diff.cesaro
  simp only [Finset.sum_range_sub (fun j => Real.log (s j))] at avg
  have off := tendsto_const_div_atTop_nhds_zero_nat (Real.log (s 0))
  have both := avg.add off
  rw [zero_add] at both
  apply both.congr
  intro j
  dsimp
  ring

end DecimalBlocks

