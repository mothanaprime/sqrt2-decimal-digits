import DecimalBlocks.PrimeStrideArithmetic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic

namespace DecimalBlocks.PrimeStrideOverlap

open Finset

/-- Any shared collection of congruence slots gives a divisor of this
difference, even when neither numerator is zero on those slots. -/
theorem overlap_divisor_lt {p p' c : ℤ} {u r : ℝ} {h : ℕ}
    (hc : 0<c) (dh : 0<h) (divides : c ∣ p'-(10:ℤ)^h*p)
    (canonical : ¬(10:ℤ) ∣ p') (hit : |u-p|<r) (hit' : |(10:ℝ)^h*u-p'|<r) :
    (c:ℝ)<((10:ℝ)^h+1)*r := by
  by_contra! bad
  exact PrimeStrideArithmetic.distinct_canonical_colors hc dh canonical hit hit' bad divides

/-- Every common positive divisor of the numerators is small at two
different canonical run starts. Specialize to gcd(G,p,p'). -/
theorem common_divisor_lt {p p' c : ℤ} {u r : ℝ} {h : ℕ}
    (hc : 0<c) (dh : 0<h) (h₁ : c ∣ p) (h₂ : c ∣ p')
    (canonical : ¬(10:ℤ) ∣ p') (hit : |u-p|<r) (hit' : |(10:ℝ)^h*u-p'|<r) :
    (c:ℝ)<((10:ℝ)^h+1)*r := by
  exact overlap_divisor_lt hc dh (dvd_sub h₂ (dvd_mul_of_dvd_right h₁ _))
    canonical hit hit'

/-- Weighted subset packing. The atoms can be the separate prime-power
layers of an integer with mass log(p) on every layer. -/
theorem weighted_overlap_packing {I A : Type*} [DecidableEq I] [DecidableEq A]
    (rows : Finset I) (atoms : Finset A) (layer : I → Finset A) (mass : A → ℝ)
    {q w : ℝ} (hq : 0<q) (hw : 0≤w)
    (positive : ∀ a ∈ atoms, 0≤mass a) (budget : ∑ a ∈ atoms, mass a ≤ q)
    (heavy : ∀ i ∈ rows, w ≤ ∑ a ∈ atoms, if a ∈ layer i then mass a else 0)
    (overlap : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j →
      (∑ a ∈ atoms, if a ∈ layer i ∧ a ∈ layer j then mass a else 0) ≤ w^2/(2*q)) :
    (rows.card : ℝ)*w ≤ 2*q := by
  classical
  let f (i : I) (a : A) : ℝ := if a ∈ layer i then 1 else 0
  let wt (i : I) := ∑ a ∈ atoms, mass a * f i a
  let gram (i j : I) := ∑ a ∈ atoms, mass a * (f i a * f j a)
  let S := ∑ i ∈ rows, wt i
  let n (a : A) := ∑ i ∈ rows, f i a
  let c := w^2/(2*q)
  have cpos : 0≤c := by dsimp [c]; positivity
  have gdiag (i : I) : gram i i=wt i := by
    apply sum_congr rfl
    intro a ha
    by_cases hi : a ∈ layer i <;> simp [f,hi]
  have off {i j : I} (hi : i∈rows) (hj : j∈rows) (hne : i ≠ j) : gram i j ≤ c := by
    refine le_trans (le_of_eq ?_) (overlap i hi j hj hne)
    apply sum_congr rfl
    intro a ha
    by_cases h₁ : a∈layer i <;> by_cases h₂ : a∈layer j <;> simp [f,h₁,h₂]
  have lower : (rows.card : ℝ)*w ≤ S := by
    calc
      _ = ∑ i ∈ rows, w := by simp
      _ ≤ S := by
        apply sum_le_sum
        intro i hi
        refine le_trans (heavy i hi) (le_of_eq ?_)
        apply sum_congr rfl
        intro a ha
        by_cases h : a∈layer i <;> simp [f,h]
  have nonneg : 0 ≤ S := le_trans (by positivity) lower
  have upper (i : I) (hi : i∈rows) : ∑ j ∈ rows, gram i j ≤ wt i + rows.card*c := by
    calc
      _ ≤ ∑ j ∈ rows, ((if j=i then wt i else 0)+c) := by
        apply sum_le_sum
        intro j hj
        by_cases h : j=i
        · subst j
          simp [gdiag,cpos]
        · simpa [h] using off hi hj (Ne.symm h)
      _ = _ := by simp [sum_add_distrib,hi]
  have total : ∑ i ∈ rows, ∑ j ∈ rows, gram i j ≤ S+(rows.card:ℝ)^2*c := by
    calc
      _ ≤ ∑ i ∈ rows, (wt i+rows.card*c) := sum_le_sum upper
      _ = _ := by simp [sum_add_distrib,S]; ring
  have ssum : S=∑ a ∈ atoms, mass a*n a := by
    dsimp [S,wt,n]
    rw [sum_comm]
    simp_rw [mul_sum]
  have esum : (∑ a ∈ atoms, mass a*(n a)^2) =
      ∑ i ∈ rows, ∑ j ∈ rows, gram i j := by
    dsimp [gram,n]
    simp_rw [pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    exact sum_comm
  have epos : 0 ≤ ∑ a ∈ atoms, mass a*(n a)^2 :=
    sum_nonneg (fun a ha => mul_nonneg (positive a ha) (sq_nonneg _))
  have cs : S^2 ≤ q*(S+(rows.card:ℝ)^2*c) := by
    calc
      S^2 = (∑ a ∈ atoms, mass a*n a)^2 := by rw [ssum]
      _ ≤ (∑ a ∈ atoms, mass a) * ∑ a ∈ atoms, mass a*(n a)^2 :=
        sum_sq_le_sum_mul_sum_of_sq_eq_mul atoms positive
          (fun a ha => mul_nonneg (positive a ha) (sq_nonneg _)) (fun a _ => by ring)
      _ ≤ q * ∑ a ∈ atoms, mass a*(n a)^2 := mul_le_mul_of_nonneg_right budget epos
      _ ≤ _ := by
        rw [esum]
        exact mul_le_mul_of_nonneg_left total hq.le
  have sqlo := mul_self_le_mul_self (show 0≤(rows.card:ℝ)*w by positivity) lower
  have prod : q*(rows.card:ℝ)^2*c=((rows.card:ℝ)*w)^2/2 := by
    dsimp [c]
    field_simp
    ring
  by_cases bad : 2*q<S
  · have spos : 0<S := lt_trans (by linarith : 0<2*q) bad
    nlinarith only [cs,prod,sqlo,mul_pos (sub_pos.mpr bad) spos]
  · exact lower.trans (le_of_not_gt bad)

/-- Pack all canonical starts in a finite observation prefix. The last
time block may be shorter and the real comparison radius may be below one.
Each start can carry any contribution bounded above by W. -/
theorem weighted_overlap_time_blocks {A : Type*} [DecidableEq A]
    (N : ℕ) (starts : Finset ℕ) (inside : ∀ i ∈ starts, i<N)
    (atoms : Finset A) (layer : ℕ → Finset A) (mass : A → ℝ)
    (cost : ℕ → ℝ) {q w W : ℝ} (hq : 0<q) (hw : 0<w) (hW : 0≤W)
    (cost_upper : ∀ i ∈ starts, cost i ≤ W)
    (positive : ∀ a ∈ atoms, 0≤mass a) (budget : ∑ a ∈ atoms, mass a ≤ q)
    (heavy : ∀ i ∈ starts, w ≤ ∑ a ∈ atoms, if a ∈ layer i then mass a else 0)
    (nearby : ∀ i ∈ starts, ∀ j ∈ starts, i ≠ j →
      |(i:ℝ)-j| < w^2/(2*q) →
      (∑ a ∈ atoms, if a ∈ layer i ∧ a ∈ layer j then mass a else 0) ≤ w^2/(2*q)) :
    (∑ i ∈ starts, cost i)*w ≤ 2*q*W*(N ⌈/⌉ ⌈w^2/(2*q)⌉₊ : ℕ) ∧
    (∑ i ∈ starts, cost i)*w ≤ 2*q*W*(1+2*N*q/w^2) := by
  classical
  let radius := w^2/(2*q)
  let B := ⌈radius⌉₊
  let blocks := range (N ⌈/⌉ B)
  let row (l : ℕ) := starts.filter (fun i => i/B = l)
  have radpos : 0<radius := by dsimp [radius]; positivity
  have hB : 0<B := by simpa [B,Nat.lt_ceil] using radpos
  have cover : N ≤ B*(N ⌈/⌉ B) := (ceilDiv_le_iff_le_mul hB).mp le_rfl
  have maps (i : ℕ) (hi : i∈starts) : i/B ∈ blocks := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hB).mpr
    simpa only [Nat.mul_comm] using (inside i hi).trans_le cover
  have gap {i j : ℕ} (same : i/B=j/B) : i≤j+(B-1) := by
    have lo := Nat.mul_div_le j B
    have up := Nat.lt_mul_div_succ i hB
    rw [same,Nat.mul_add,Nat.mul_one] at up
    omega
  have packed (l : ℕ) : ((row l).card : ℝ)*w ≤ 2*q := by
    apply weighted_overlap_packing (row l) atoms layer mass hq hw.le positive budget
    · intro i hi
      exact heavy i (mem_filter.mp hi).1
    · intro i hi j hj ne
      obtain ⟨hi,il⟩ := mem_filter.mp hi
      obtain ⟨hj,jl⟩ := mem_filter.mp hj
      have same := il.trans jl.symm
      apply nearby i hi j hj ne
      have h₁ : (i:ℝ) ≤ j+(B-1:ℕ) := by exact_mod_cast gap same
      have h₂ : (j:ℝ) ≤ i+(B-1:ℕ) := by exact_mod_cast gap same.symm
      have width : ((B-1:ℕ):ℝ)<radius := Nat.lt_ceil.mp (by change B-1<B; omega)
      rw [abs_lt]
      constructor <;> linarith
  have each (l : ℕ) : (∑ i ∈ row l, cost i)*w ≤ 2*q*W := by
    have z : ∑ i ∈ row l, cost i ≤ (row l).card*W := by
      exact (sum_le_sum (fun i hi => cost_upper i (mem_filter.mp hi).1)).trans_eq (by simp [row])
    calc
      _ ≤ ((row l).card*W)*w := mul_le_mul_of_nonneg_right z hw.le
      _ = ((row l).card*w)*W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (packed l) hW
  have exact_blocks : (∑ i ∈ starts, cost i)*w ≤ 2*q*W*(N ⌈/⌉ B : ℕ) := by
    have partition : (∑ l ∈ blocks, ∑ i ∈ row l, cost i) = ∑ i ∈ starts, cost i :=
      sum_fiberwise_of_maps_to maps cost
    rw [←partition,sum_mul]
    exact (sum_le_sum (fun l _ => each l)).trans_eq (by simp [blocks]; ring)
  refine ⟨exact_blocks,exact_blocks.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have bpos : 0<(B:ℝ) := by exact_mod_cast hB
  have realceil := Nat.le_ceil ((N:ℝ)/B)
  have bound : N ⌈/⌉ B ≤ ⌈(N:ℝ)/B⌉₊ := by
    apply (ceilDiv_le_iff_le_mul hB).mpr
    have hb := (div_le_iff₀ bpos).mp realceil
    rw [mul_comm] at hb
    exact_mod_cast hb
  have hratio : (N:ℝ)/B ≤ N/radius := by
    exact div_le_div_of_nonneg_left (by positivity) radpos (Nat.le_ceil radius)
  have close := Nat.ceil_lt_add_one (show 0≤(N:ℝ)/B by positivity)
  have frac : (N:ℝ)/radius = 2*N*q/w^2 := by
    dsimp [radius]
    field_simp
    ring
  exact (show ((N ⌈/⌉ B : ℕ):ℝ) ≤ (⌈(N:ℝ)/B⌉₊:ℕ) by exact_mod_cast bound).trans
    (by linarith)

end DecimalBlocks.PrimeStrideOverlap
