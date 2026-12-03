import Mathlib.Tactic

namespace DecimalBlocks.BinaryTailPhaseTests

/-- The constant-phase discrepancy before taking fractional parts. -/
theorem squareDiscrepancy (a y : ℝ) :
    (9*a+1)^2 / 27 + 2*(9*a+1)*y + 27*y^2 = 3*(a+1/9+3*y)^2 := by ring

/-- Two consecutive small errors must use compatible nearest integers. -/
theorem consecutive {x ε : ℝ} {p q : ℤ} (he : 11*ε < 1)
    (hp : |x-(p:ℝ)| ≤ ε) (hq : |10*x-(q:ℝ)| ≤ ε) : q = 10*p := by
  rw [abs_le] at hp hq
  have hl : (-1 : ℝ) < ((q - 10*p : ℤ) : ℝ) := by push_cast; linarith
  have hr : ((q - 10*p : ℤ) : ℝ) < (1 : ℝ) := by push_cast; linarith
  have hli : (-1 : ℤ) < q - 10*p := by exact_mod_cast hl
  have hri : q - 10*p < (1 : ℤ) := by exact_mod_cast hr
  omega

/-- A length m+1 window of errors reduces to one small initial error. -/
theorem block (x ε : ℝ) (m : ℕ) (he : 11*ε < 1) :
    (∃ p : ℕ → ℤ, ∀ j ≤ m, |(10:ℝ)^j*x - (p j:ℝ)| ≤ ε) ↔
    (∃ q : ℤ, (10:ℝ)^m * |x - (q:ℝ)| ≤ ε) := by
  constructor
  · rintro ⟨p,hp⟩
    have hrec : ∀ j ≤ m, p j = (10:ℤ)^j*p 0 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have hle : j ≤ m := by omega
        have hb := hp (j+1) hj
        rw [pow_succ] at hb
        have hc := consecutive he (hp j hle) (q := p (j+1)) (by
          convert hb using 2
          ring)
        rw [hc, ih hle, pow_succ]
        ring
    refine ⟨p 0, ?_⟩
    have hm := hp m (le_refl m)
    rw [hrec m (le_refl m)] at hm
    push_cast at hm
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (10:ℝ)^m)] at hm
    exact hm
  · rintro ⟨q,hq⟩
    refine ⟨fun j => (10:ℤ)^j*q, ?_⟩
    intro j hj
    push_cast
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (10:ℝ)^j)]
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hj) (abs_nonneg _)) hq

/-- With at least two phases per cut, the exponent windows of consecutive cuts
cover exactly one interval, including both endpoints. -/
theorem overlappingCuts (t m : ℕ) (ht : 0 < t) (hm : 2 ≤ m) (k : ℕ) :
    (∃ i < t, ∃ j < m, k = 2*i+j) ↔ k < 2*(t-1)+m := by
  constructor
  · rintro ⟨i, hi, j, hj, hk⟩
    omega
  · intro hk
    by_cases h : k < 2*(t-1)
    · exact ⟨k/2, by omega, k%2, by omega, by omega⟩
    · exact ⟨t-1, by omega, k-2*(t-1), by omega, by omega⟩

/-- Different beginnings of maximal small-error runs give different rational
lines in the quantitative subspace bound, even for composite B. -/
theorem distinctRunLines {B p q : ℤ} (hB : B ≠ 0) {a b : ℕ} (hab : a < b)
    (hq : ¬ B ∣ q) : p * B^b ≠ q * B^a := by
  intro heq
  obtain ⟨k,hk⟩ : ∃ k, b = a+k+1 := ⟨b-a-1, by omega⟩
  rw [hk, pow_succ, pow_add] at heq
  have hc : (p * B^k * B) * B^a = q * B^a := by
    calc
      _ = p * (B^a * B^k * B) := by ring
      _ = _ := heq
  have hline : p * B^k * B = q := mul_right_cancel₀ (pow_ne_zero _ hB) hc
  apply hq
  exact ⟨p * B^k, by rw [← hline]; ring⟩

/-- Entropy gap at 27/200 after clearing logs and denominators. -/
theorem gap : (200:ℕ)^200 * 9^27 < 2^200 * 27^27 * 173^173 := by decide

/-- An exact discrepancy of 1/20 survives two truncation allowances. -/
theorem truncationGap : (1:ℝ)/54 < 1/20 - 1/54 := by norm_num

/-- At the first differing digit the restricted continuation stays inside its cylinder. -/
theorem firstMismatchGap {d e : ℤ} (hne : d ≠ e) {u v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 1/9 ≤ v) (hv' : v ≤ 4/9) :
    (1/9 : ℝ) ≤ |((d : ℝ) + u) - ((e : ℝ) + v)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hc : (d : ℝ) + 1 ≤ e := by exact_mod_cast (show d+1 ≤ e by omega)
    rw [abs_of_nonpos (by linarith : (d : ℝ) + u - (e + v) ≤ 0)]
    linarith
  · have hc : (e : ℝ) + 1 ≤ d := by exact_mod_cast (show e+1 ≤ d by omega)
    rw [abs_of_nonneg (by linarith : 0 ≤ (d : ℝ) + u - (e + v))]
    linarith

/-- Keeping the specified square target also keeps the size of the real error. -/
theorem targetError (a z w : ℝ) (h : 0 ≤ 2*a+z+w) :
    |3*(a+z)^2 - 3*(a+w)^2| = 3 * |z-w| * (2*a+z+w) := by
  rw [show 3*(a+z)^2 - 3*(a+w)^2 = 3*(z-w)*(2*a+z+w) by ring,
      abs_mul, abs_mul, abs_of_nonneg h, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]

end DecimalBlocks.BinaryTailPhaseTests
