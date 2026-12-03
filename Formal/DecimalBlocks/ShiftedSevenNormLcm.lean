import DecimalBlocks.RealDigits
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic

namespace DecimalBlocks.ShiftedSevenNormLcm

section Vandermonde
variable {R : Type*} [CommRing R]

/-- Product of the pairwise differences, with signs set by the ordering. -/
def differences : List R → R
  | [] => 1
  | z :: zs => (zs.map (fun u => u-z)).prod * differences zs

theorem translated_product (z : R) (zs : List R) :
    z ∣ (zs.map (fun u => u-z)).prod - zs.prod := by
  induction zs with
  | nil => simp
  | cons u us ih =>
    obtain ⟨h,hh⟩ := ih
    refine ⟨u*h - (us.map (fun t => t-z)).prod, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    linear_combination u*hh

/-- A common multiple times the Vandermonde is divisible by the whole product.
This needs no unique factorization and applies to quadratic algebraic integers. -/
theorem product_dvd_common_mul_differences (zs : List R) (L : R)
    (common : ∀ z ∈ zs, z ∣ L) : zs.prod ∣ L * differences zs := by
  induction zs with
  | nil => simp
  | cons z us ih =>
    obtain ⟨d,hd⟩ := common z (by simp)
    obtain ⟨c,hc⟩ := ih (fun u hu => common u (List.mem_cons_of_mem z hu))
    obtain ⟨h,hh⟩ := translated_product z us
    refine ⟨d*differences us + c*h, ?_⟩
    simp only [List.prod_cons, differences]
    calc
      L * ((us.map (fun t => t-z)).prod * differences us) =
          us.prod * (L * differences us) +
          ((us.map (fun t => t-z)).prod - us.prod) * (L * differences us) := by ring
      _ = us.prod * (z*d*differences us) + (z*h)*(us.prod*c) := by rw [hh, ←hc, ←hd]
      _ = (z*us.prod)*(d*differences us+c*h) := by ring

end Vandermonde

noncomputable def num (x : ℝ) (n : ℕ) (s : ℤ) : ℤ :=
  99 * ⌊(10 : ℝ)^n*x⌋ + s

theorem numerator_difference (x : ℝ) (n d : ℕ) (s t : ℤ) :
    num x (n+d) t - 10^d * num x n s = 99*radixBlock 10 n d x + t - 10^d*s := by
  unfold num radixBlock
  norm_num
  ring

theorem one_step_seven (x : ℝ) (n : ℕ) :
    num x (n+1) 77 = 10*num x n 77 ↔ radixBlock 10 n 1 x = 7 := by
  have h := numerator_difference x n 1 77 77
  norm_num at h
  omega

theorem two_step_seventyfour (x : ℝ) (n : ℕ) :
    num x (n+2) 74 = 100*num x n 74 ↔ radixBlock 10 n 2 x = 74 := by
  have h := numerator_difference x n 2 74 74
  norm_num at h
  omega

noncomputable def chooseCenter (y : ℝ) : ℤ :=
  if |y-74/99| < 1/100 then 77 else 74

theorem chosen_center_far (y : ℝ) : 1/100 ≤ |y - (chooseCenter y : ℝ)/99| := by
  unfold chooseCenter
  split_ifs with h
  · rw [abs_lt] at h
    rw [le_abs]
    norm_num
    right
    linarith [h.2]
  · simpa using (not_lt.mp h)

theorem chosen_center_next (y : ℝ) (h : chooseCenter y = 77) :
    chooseCenter (Int.fract (10*y)) = 74 := by
  have hy : |y-74/99| < 1/100 := by
    by_contra k
    rw [chooseCenter,if_neg k] at h
    contradiction
  rw [abs_lt] at hy
  have digit : ⌊10*y⌋ = 7 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1],
    by norm_num; linarith [hy.2]⟩
  rw [chooseCenter, if_neg]
  rw [Int.fract, digit]
  norm_num
  rw [le_abs]
  right
  linarith [hy.2]

theorem one_step_residues (k s t : ℤ) (hs : s=74 ∨ s=77) (ht : t=74 ∨ t=77)
    (equal : 99*k+t=10*s) : s=77 ∧ t=77 ∧ k=7 := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> omega

/-- In each local root branch, multiplying the earlier denominator by a
natural number can only contract its error. -/
theorem same_local_root {K : Type*} [NormedField K] [IsUltrametricDist K]
    (a b q t : K) (m : ℕ) (r : ℝ)
    (earlier : ‖a-q*t‖ ≤ r) (later : ‖b-(m:K)*q*t‖ ≤ r) :
    ‖b-(m:K)*a‖ ≤ r := by
  have bound := dist_triangle_max b ((m:K)*q*t) ((m:K)*a)
  simp only [dist_eq_norm] at bound
  apply bound.trans
  apply max_le later
  rw [show (m:K)*q*t-m*a = m * (-(a-q*t)) by ring,norm_mul,norm_neg]
  calc
    ‖(m:K)‖ * ‖a-q*t‖ ≤ 1*‖a-q*t‖ :=
      mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one K m) (norm_nonneg _)
    _ ≤ r := by simpa using earlier

/-- Actual spacing inside each local root branch bounds the number of occupied times. -/
theorem root_branch_packing (rows : Finset ℕ) (N h D : ℕ) (hh : 0<h)
    (root : ℕ → Fin D) (bounded : ∀ i ∈ rows, i ≤ N)
    (gap : ∀ i ∈ rows, ∀ j ∈ rows, i < j → root i = root j → i+h ≤ j) :
    rows.card ≤ D*(N/h+1) := by
  let bucket (i : ℕ) := (root i, i / h)
  have inj : Set.InjOn bucket rows := by
    intro i hi j hj eq
    have r : root i = root j := congrArg Prod.fst eq
    have b : i/h = j/h := congrArg Prod.snd eq
    have ei := Nat.mod_add_div i h
    have ej := Nat.mod_add_div j h
    rw [b] at ei
    have ri := Nat.mod_lt i hh
    have rj := Nat.mod_lt j hh
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have sep := gap i hi j hj lt r
      omega
    · have sep := gap j hj i hi gt r.symm
      omega
  have sub : rows.image bucket ⊆ (Finset.univ : Finset (Fin D)) ×ˢ Finset.range (N/h+1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (bounded i hi)))⟩
  calc
    rows.card = (rows.image bucket).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ _ := (Finset.card_le_card sub).trans (by simp)

/-- Sum the weighted contributions of all prime-power layers using the harmonic bound. -/
theorem exponent_layer_sum (mass : ℕ → ℝ) (E : ℕ) (C N : ℝ) (pos : 0 ≤ N)
    (layer : ∀ i < E, mass i ≤ C + N*((i+1:ℕ):ℝ)⁻¹) :
    ∑ i ∈ Finset.range E, mass i ≤ E*C + N*(1+Real.log E) := by
  have weights : (∑ i ∈ Finset.range E, ((i+1:ℕ):ℝ)⁻¹) = (harmonic E : ℝ) := by
    simp [harmonic]
  calc
    _ ≤ ∑ i ∈ Finset.range E, (C + N*((i+1:ℕ):ℝ)⁻¹) :=
      Finset.sum_le_sum (fun i hi => layer i (Finset.mem_range.mp hi))
    _ = E*C + N*(harmonic E : ℝ) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, weights]; simp
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (harmonic_le_one_add_log E) pos]

end DecimalBlocks.ShiftedSevenNormLcm
