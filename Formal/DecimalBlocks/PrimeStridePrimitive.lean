import DecimalBlocks.PellLagSlopes

namespace DecimalBlocks.PrimeStridePrimitive

open PellLagSlopes

/-- A run of length l contains exactly (l+1-j)_+ windows of j hits.
The three window counts isolate all the mass in runs shorter than m. -/
theorem short_run_window_identity (l m : ℕ) :
    (l : ℤ) - (m : ℤ) * ((l+1-m : ℕ) : ℤ) +
      ((m : ℤ)-1) * ((l-m : ℕ) : ℤ) = if l < m then (l : ℤ) else 0 := by
  split_ifs with short
  · have h1 : l+1-m=0 := by omega
    have h2 : l-m=0 := by omega
    simp [h1,h2]
  · have h1 : ((l+1-m : ℕ) : ℤ) = (l:ℤ)+1-(m:ℤ) := by omega
    have h2 : ((l-m : ℕ) : ℤ) = (l:ℤ)-(m:ℤ) := by omega
    rw [h1,h2]
    ring

/-- Counting the final positions of each run needs only one deep-window count.
Its coefficient is one, uniformly in the depth parameter m. -/
theorem forward_short_window_identity (l m : ℕ) (hm : 0 < m) :
    l - (l+1-m) = min l (m-1) := by omega

/-- Comparison of the exact label multiplier with two adjacent decimal powers. -/
theorem period_ratio_bounds (g s : ℕ) (positive : 0 < g) :
    (10:ℝ)^s * (10^g-1) ≤ 10^(g+s)-1 ∧
    (10:ℝ)^(g+s)-1 < 10^(s+1) * (10^g-1) := by
  have hg := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
    (show 1 ≤ g by omega)
  have hs := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10) (n:=s)
  norm_num at hg
  have hs' : 0 < (10:ℝ)^s := by positivity
  have hx := mul_lt_mul_of_pos_right (show (10:ℝ)^g < 10*(10^g-1) by linarith) hs'
  rw [pow_add, pow_succ _ s]
  constructor <;> linarith

/-- When the copied hit has finite precision between two specified radii,
the primitive hit lies in the shifted precision band. The upper cap on the
gain is as important here as the lower one. -/
theorem copied_error_band {eG eD R : ℝ} {s m : ℕ}
    (source : 0 ≤ eG) (scale : eD=R*eG)
    (lo : (10:ℝ)^s ≤ R) (hi : R ≤ (10:ℝ)^(s+1))
    (hit : eD < 1) (cap : 1 ≤ (10:ℝ)^m*eD) :
    (10:ℝ)^s*eG < 1 ∧ 1 ≤ (10:ℝ)^(m+s+1)*eG := by
  subst eD
  constructor
  · exact (mul_le_mul_of_nonneg_right lo source).trans_lt hit
  · have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi source)
        (show 0 ≤ (10:ℝ)^m by positivity)
    simpa [←mul_assoc, ←pow_add, Nat.add_assoc] using cap.trans h

/-- Count the possible source positions in an actual collection of long
runs. Each long run contributes at most m+1 positions in the precision band,
and pays its full minimum length toward the total observed length. -/
theorem pack_shallow_copies {α : Type*} (runs : Finset α) (length count : α → ℕ)
    (s m : ℕ) (long : ∀ u ∈ runs, s ≤ length u)
    (few : ∀ u ∈ runs, count u ≤ m+1) :
    s*(∑ u ∈ runs, count u) ≤ (m+1)*(∑ u ∈ runs, length u) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun u hu =>
    calc
      s*count u ≤ s*(m+1) := Nat.mul_le_mul_left _ (few u hu)
      _ ≤ (m+1)*length u := by
        rw [Nat.mul_comm s]
        exact Nat.mul_le_mul_left _ (long u hu)

/-- Rectangle estimates from the two quadratic large-sieve bounds. This is
the mixed form used for phase intervals queried by two different time blocks. -/
theorem mixed_rectangle_sieve {α : Type*} (frequencies : Finset α)
    (left right : α → ℂ) {L U V : ℝ}
    (largeLeft : (∑ a ∈ frequencies, ‖left a‖^2) ≤ L*U)
    (largeRight : (∑ a ∈ frequencies, ‖right a‖^2) ≤ L*V) :
    2*(∑ a ∈ frequencies, ‖left a * star (right a)‖) ≤ L*(U+V) := by
  have h :
      (∑ a ∈ frequencies, 2*‖left a * star (right a)‖) ≤
      ∑ a ∈ frequencies, (‖left a‖^2+‖right a‖^2) := by
    apply Finset.sum_le_sum
    intro a ha
    rw [norm_mul, norm_star]
    nlinarith only [sq_nonneg (‖left a‖-‖right a‖)]
  rw [←Finset.mul_sum, Finset.sum_add_distrib] at h
  linarith

/-- Backward extension from a hit is exactly divisibility of its nearest
integer numerator by the corresponding power of ten. The lags and the depth
threshold do not enter this test. -/
theorem backward_run_iff_dvd {v radius : ℝ} {p : ℤ} (a : ℕ)
    (small : 11*radius ≤ 1) (hit : |(10:ℝ)^a*v-p| < radius) :
    (∀ j ≤ a, PellLagCounts.Near ((10:ℝ)^j*v) radius) ↔ (10:ℤ)^a ∣ p := by
  have pos : 0 < (10:ℝ)^a := by positivity
  constructor
  · intro h
    obtain ⟨q,hq⟩ := run_deep small h
    have narrow := (lt_div_iff₀ pos).mp hq
    have scaled : |(10:ℝ)^a*v - (10:ℝ)^a*q| < radius := by
      rw [←mul_sub, abs_mul, abs_of_pos pos, mul_comm]
      exact narrow
    have gap : |(p:ℝ)-(10:ℝ)^a*q| < 1 := by
      obtain ⟨hl,hu⟩ := abs_lt.mp hit
      obtain ⟨hl',hu'⟩ := abs_lt.mp scaled
      rw [abs_lt]
      constructor <;> linarith
    have zgap : |p-(10:ℤ)^a*q| < 1 := by exact_mod_cast gap
    refine ⟨q,?_⟩
    rw [abs_lt] at zgap
    omega
  · rintro ⟨q,rfl⟩ j hj
    refine ⟨(10:ℤ)^j*q,?_⟩
    push_cast at hit ⊢
    rw [←mul_sub,abs_mul,abs_of_pos pos] at hit
    rw [←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (10:ℝ)^j)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
      (abs_nonneg _)).trans_lt hit

/-- The exact multiplier of a repeated label is one modulo ten, so its
numerator has precisely the same backward extension at every depth. -/
theorem copied_numerator_dvd_iff (g n a : ℕ) (hg : 0 < g) (p : ℤ) :
    (10:ℤ)^a ∣ (copies g (n+1):ℤ)*p ↔ (10:ℤ)^a ∣ p := by
  have form : ∃ c : ℤ, (copies g (n+1):ℤ) = 1+10*c := by
    induction n with
    | zero => exact ⟨0,by simp [copies]⟩
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      have positive : 0 < g*(n+1) := Nat.mul_pos hg (by omega)
      obtain ⟨h,hh⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
      refine ⟨(10:ℤ)^h+c,?_⟩
      rw [copies, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, hc, hh, pow_succ]
      ring
  obtain ⟨c,hc⟩ := form
  have cop : IsCoprime (copies g (n+1):ℤ) 10 := ⟨1,-c,by rw [hc]; ring⟩
  exact ⟨(cop.pow_right.symm).dvd_of_dvd_mul_left,fun hp => hp.mul_left _⟩

/-- On the future side, a fixed hit numerator supplies the exact radius
for any contiguous run length. -/
theorem forward_run_iff_scaled {u radius : ℝ} {p : ℤ} (a : ℕ)
    (small : 11*radius ≤ 1) (hit : |u-p| < radius) :
    (∀ j ≤ a, PellLagCounts.Near ((10:ℝ)^j*u) radius) ↔
      |u-p| < radius / (10:ℝ)^a := by
  have pos : 0 < (10:ℝ)^a := by positivity
  constructor
  · intro h
    obtain ⟨q,hq⟩ := run_deep small h
    have bound : radius / (10:ℝ)^a ≤ radius :=
      div_le_self (le_trans (abs_nonneg _) hit.le) (one_le_pow₀ (by norm_num))
    obtain ⟨hl,hu⟩ := abs_lt.mp (hq.trans_le bound)
    obtain ⟨hl',hu'⟩ := abs_lt.mp hit
    have gap : |(q:ℝ)-p| < 1 := by rw [abs_lt]; constructor <;> linarith
    have zgap : |q-p| < 1 := by exact_mod_cast gap
    rw [abs_lt] at zgap
    exact (show q = p by omega) ▸ hq
  · intro h j hj
    have narrow := (lt_div_iff₀ pos).mp h
    refine ⟨(10:ℤ)^j*p,?_⟩
    push_cast
    rw [←mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (10:ℝ)^j)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
      (abs_nonneg _)).trans_lt (by simpa [mul_comm] using narrow)

end DecimalBlocks.PrimeStridePrimitive
