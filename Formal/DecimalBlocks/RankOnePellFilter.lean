import DecimalBlocks.PellResonanceDigits
import Mathlib.Data.Nat.ModEq

namespace DecimalBlocks.RankOnePellFilter

/-- All admissible multipliers give distinct residues when the additive
order of the cluster coefficient exceeds the length of the multiplier range. -/
theorem residue_injective {m a : ℕ} (hm : 0 < m) :
    Function.Injective (fun t : Fin (m / m.gcd a) => a*t.val % m) := by
  intro i j hij
  apply Fin.ext
  exact (Nat.ModEq.cancel_left_div_gcd hm hij).eq_of_lt_of_lt i.isLt j.isLt

/-- On a short positive range none of the selected residues equals zero. -/
theorem residue_ne_zero {m a t : ℕ} (hm : 0 < m)
    (ht : 0 < t) (hlt : t < m / m.gcd a) : a*t % m ≠ 0 := by
  intro h
  have hz : a*t ≡ a*0 [MOD m] := by simpa [Nat.ModEq] using h
  have he := (hz.cancel_left_div_gcd hm).eq_of_lt_of_lt hlt (lt_trans ht hlt)
  omega

/-- Staying in the central interval forces all successive nearest integers
to be related by multiplication by the base. -/
theorem locked_powers {B : ℕ} {x ε : ℝ} {n : ℕ} {r : ℕ → ℤ}
    (he : ((B : ℝ)+1)*ε < 1)
    (hnear : ∀ j ≤ n, |(B : ℝ)^j*x - r j| ≤ ε) :
    ∀ j ≤ n, r j = (B : ℤ)^j*r 0 := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hprev := hnear j (by omega)
    have hnext := hnear (j+1) hj
    rw [pow_succ', mul_assoc] at hnext
    have hstep := PellResonanceDigits.adjacent_roundings he hnext hprev
    rw [hstep, ih (by omega), pow_succ', mul_assoc]

/-- A surviving nonintegral rational with denominator h cannot shadow a
string of n small errors once base^n > h*epsilon. -/
theorem rational_break {B h : ℕ} {a : ℤ} {ε : ℝ} {n : ℕ} {r : ℕ → ℤ}
    (hh : 0 < h) (hdiv : ¬(h : ℤ) ∣ a) (he : ((B : ℝ)+1)*ε < 1)
    (hlarge : (h : ℝ)*ε < (B : ℝ)^n) :
    ¬ ∀ j ≤ n, |(B : ℝ)^j*((a : ℝ)/h) - r j| ≤ ε := by
  intro hs
  have hr := locked_powers he hs n (le_refl _)
  have hn := hs n (le_refl _)
  rw [hr] at hn
  have hz : a - (h : ℤ)*r 0 ≠ 0 := by
    intro hzero
    exact hdiv ⟨r 0, by omega⟩
  have habs : (1 : ℤ) ≤ |a - (h : ℤ)*r 0| := by
    rcases Int.lt_or_gt_of_ne hz with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hcast : (1 : ℝ) ≤ |(a : ℝ) - (h : ℝ)*(r 0 : ℝ)| := by exact_mod_cast habs
  have hm := mul_le_mul_of_nonneg_left hcast (pow_nonneg (Nat.cast_nonneg B) n)
  have hx := mul_le_mul_of_nonneg_right hn hh'.le
  push_cast at hx
  rw [← abs_of_nonneg hh'.le, ← abs_mul] at hx
  rw [abs_of_nonneg hh'.le] at hx
  have hfact : (((B : ℝ)^n*((a : ℝ)/h) - (B : ℝ)^n*(r 0 : ℝ))*(h : ℝ))
      = (B : ℝ)^n*((a : ℝ)-(h : ℝ)*(r 0 : ℝ)) := by
    field_simp; ring
  rw [hfact, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg B) n)] at hx
  linarith

/-- A finite digit string with no exceptional position is zero modulo
base^k, even when its terminal nearest integer is nonzero. -/
theorem zero_residue {B : ℕ} (hB : 0 < B) {x : ℤ} {k : ℕ} {ε : ℝ}
    {r : ℕ → ℤ} (he : ((B : ℝ)+1)*ε < 1) (hstart : r 0 = x)
    (hnear : ∀ j ≤ k, |(x : ℝ)/(B : ℝ)^j - r j| ≤ ε) :
    (B : ℤ)^k ∣ x := by
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hB)
  have hrec (j : ℕ) (hj : j < k) : r j = (B : ℤ)*r (j+1) := by
    apply PellResonanceDigits.adjacent_roundings he _ (hnear (j+1) (by omega))
    convert hnear j (by omega) using 2
    rw [pow_succ]
    field_simp
    ring
  have hval (j : ℕ) (hj : j ≤ k) : x = (B : ℤ)^j*r j := by
    induction j with
    | zero => simp [hstart]
    | succ j ih =>
      calc
        x = (B : ℤ)^j*r j := ih (by omega)
        _ = (B : ℤ)^(j+1)*r (j+1) := by rw [hrec j (by omega), pow_succ]; ring
  exact ⟨r k,hval k (le_refl _)⟩

/-- The signed carry digits alone determine the residue, including when
two choices of final nearest integer are different. -/
theorem digits_determine_residue (B : ℤ) (k : ℕ) (r s : ℕ → ℤ)
    (hd : ∀ j < k, r j - B*r (j+1) = s j - B*s (j+1)) :
    B^k ∣ r 0 - s 0 := by
  have hsum : (∑ j ∈ Finset.range k, B^j * (r j - B*r (j+1))) =
      ∑ j ∈ Finset.range k, B^j * (s j - B*s (j+1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hd j (Finset.mem_range.mp hj)]
  have hr := PellResonanceDigits.signed_expansion B r k
  have hs := PellResonanceDigits.signed_expansion B s k
  rw [hsum] at hr
  refine ⟨r k - s k, ?_⟩
  rw [mul_sub]
  linarith

end DecimalBlocks.RankOnePellFilter
