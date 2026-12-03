import Mathlib.Tactic

namespace DecimalBlocks.FoldedMonic

def eval (a c x : ℝ) := x^2 + a*x + c

theorem advance (a c x d : ℝ) :
    eval (10*a+2*d) (d^2+10*a*d+100*c) (10*x-d) = 100*eval a c x := by
  unfold eval
  ring

theorem derivative_step (a x d t : ℝ) :
    (10*a+2*d) + 2*(10*x-d) - 10*t = 10*(a+2*x-t) := by ring

/-- A propagated narrow coefficient lies in the wide test band. -/
theorem wide (a d t : ℝ) (h : t-2 < a ∧ a ≤ t) (hd : 0 ≤ d ∧ d ≤ 9) :
    |10*a+2*d-10*t| ≤ 50 := by
  rw [abs_le]
  constructor <;> linarith

/-- The integer discrepancy cannot absorb a seven in the first place. -/
theorem mask_small (k : ℤ) (e : ℝ) (he : 0 ≤ e ∧ e ≤ 1/9)
    (h : |(k:ℝ)-2*e| < 1/5) : e < 1/10 := by
  obtain ⟨l,u⟩ := abs_lt.mp h
  have kl : (-1:ℝ) < (k:ℝ) := by linarith
  have ku : (k:ℝ) < 1 := by linarith
  have kl' : (-1:ℤ) < k := by exact_mod_cast kl
  have ku' : k < (1:ℤ) := by exact_mod_cast ku
  have hk : k = 0 := by omega
  rw [hk, Int.cast_zero] at l
  linarith

/-- Once isolation identifies the propagated coefficient, the next digit
cannot be seven. Here t = 2*10^n*sqrt(2), p is the true integer prefix,
y the folded tail, e the deleted mask. -/
theorem consecutive (a p : ℤ) (t y e d : ℝ)
    (hm : 0 ≤ e ∧ e ≤ 1/9) (hy : y+e = t/2-(p:ℝ))
    (hn : 0 ≤ 10*y-d ∧ 10*y-d < 1)
    (ha : 10*t-2 < 10*(a:ℝ)+2*d ∧ 10*(a:ℝ)+2*d ≤ 10*t) :
    e < 1/10 := by
  apply mask_small (a-2*p) e hm
  push_cast
  rw [abs_lt]
  constructor <;> linarith

/-- If a seven was replaced by six, the true next coefficient exceeds
the transported coefficient by two. The integer constants disappear. -/
theorem residual_jump (p c c' y : ℝ) :
    eval (2*(10*p+7)) c' (10*y-6) - 100*eval (2*p) c y =
      2*(10*y-6) - (36+120*p+100*c-c') := by
  unfold eval
  ring

/-- Any prefix ending at the first rewritten position has last digit six.
Its closed cylinder stays at least one unit from any half integer in
the scale of that position (including the first decimal position). -/
theorem six_gap (j k m : ℤ) (h : j = 10*m+6) (hk : 5 ∣ k)
    (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) : 1 ≤ |(j:ℝ)+t-(k:ℝ)| := by
  obtain ⟨r,hr⟩ := hk
  have hcases : k ≤ j-1 ∨ j+2 ≤ k := by omega
  rcases hcases with hl | hu
  · have h' : (k:ℝ) ≤ (j:ℝ)-1 := by exact_mod_cast hl
    exact le_trans (by linarith : (1:ℝ) ≤ (j:ℝ)+t-(k:ℝ)) (le_abs_self _)
  · have h' : (j:ℝ)+2 ≤ (k:ℝ) := by exact_mod_cast hu
    exact le_trans (by linarith : (1:ℝ) ≤ -((j:ℝ)+t-(k:ℝ))) (neg_le_abs _)

/-- The mask is bounded by 10/9 times the distance to any half integer. -/
theorem transfer (x y k e : ℝ) (he : 0 ≤ e) (hx : x = y+e)
    (gap : e ≤ (10/9)*|y-k/2|) :
    9*|2*x-k| ≤ 19*|2*y-k| := by
  have h := abs_add_le (2*y-k) (2*e)
  rw [abs_of_nonneg (by linarith : 0 ≤ 2*e)] at h
  have h' : |2*y-k| = 2*|y-k/2| := by
    rw [show 2*y-k = 2*(y-k/2) by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  rw [show 2*x-k = 2*y-k+2*e by linarith]
  linarith

/-- Scaled at the first changed digit. The rest of the folded tail
contributes at least six times the rest of the deletion mask. -/
theorem sharp_six_gap (j k m : ℤ) (h : j = 10*m+6) (hk : 5 ∣ k)
    (t r : ℝ) (ht : t ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1/9) (htr : 6*r ≤ t) :
    1+r ≤ |(j:ℝ)+t-(k:ℝ)| := by
  obtain ⟨v,hv⟩ := hk
  have hcases : k ≤ j-1 ∨ j+4 ≤ k := by omega
  rcases hcases with hl | hu
  · have h' : (k:ℝ) ≤ (j:ℝ)-1 := by exact_mod_cast hl
    exact le_trans (by linarith : 1+r ≤ (j:ℝ)+t-(k:ℝ)) (le_abs_self _)
  · have h' : (j:ℝ)+4 ≤ (k:ℝ) := by exact_mod_cast hu
    exact le_trans (by linarith : 1+r ≤ -((j:ℝ)+t-(k:ℝ))) (neg_le_abs _)

theorem sharp_transfer (x y k e : ℝ) (he : 0 ≤ e) (hx : x = y+e)
    (gap : e ≤ |y-k/2|) : |2*x-k| ≤ 2*|2*y-k| := by
  have h := abs_add_le (2*y-k) (2*e)
  rw [abs_of_nonneg (by linarith : 0 ≤ 2*e)] at h
  have h' : |2*y-k| = 2*|y-k/2| := by
    rw [show 2*y-k = 2*(y-k/2) by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  rw [show 2*x-k = 2*y-k+2*e by linarith]
  linarith

/-- Integer determinant after subtracting two monic forms from a third. -/
theorem switch_det (a b c d e f x : ℝ) :
    (a-b)*(f-d) - (e-b)*(c-d) =
    (a-b)*(eval e f x-eval b d x) - (e-b)*(eval a c x-eval b d x) := by
  unfold eval
  ring

/-- Small values force collinearity, independently of constant terms. -/
theorem switch_zero (z : ℤ) (v w r s A B : ℝ)
    (hz : (z:ℝ) = v*r-w*s)
    (hv : |v| ≤ A) (hw : |w| ≤ A) (hr : |r| ≤ B) (hs : |s| ≤ B)
    (small : 2*A*B < 1) : z = 0 := by
  have ha : 0 ≤ A := le_trans (abs_nonneg _) hv
  have h1 := mul_le_mul hv hr (abs_nonneg _) ha
  have h2 := mul_le_mul hw hs (abs_nonneg _) ha
  have h : |(z:ℝ)| < 1 := by
    rw [hz]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul, abs_mul]
    linarith
  have h' : |z| < (1:ℤ) := by exact_mod_cast h
  obtain ⟨_,_⟩ := abs_lt.mp h'
  omega

/-- Resultant at the common linear crossing, without dividing by v. -/
theorem cross_residual (v p a c x : ℝ) :
    p^2+a*p*v+c*v^2 =
    v^2*eval a c x+(p-v*x)*(p+v*x+a*v) := by
  unfold eval
  ring

/-- In a log window of length g+w, one stream loses at most w+h:
either it meets one thickened interval or contains a gap of length g-h. -/
theorem one_stream_budget (g w h loss gap : ℝ)
    (cases : loss ≤ w+h ∨ (g-h ≤ gap ∧ loss+gap ≤ g+w)) :
    loss ≤ w+h := by
  rcases cases with a | a
  · exact a
  · linarith

theorem three_gaps (a b c w h : ℝ)
    (total : 3*h+2*w < a+b+c+2*w) :
    h < a ∨ h < b ∨ h < c := by
  by_contra! bad
  linarith

theorem critical_constants :
    (3/2:ℚ)^3 < 2^2 ∧ ((101/100:ℚ)*(6/5))^2 < 3/2 ∧
    (((3/2:ℚ)/(6/5)^2)-1)/(3/2-1) = 1/12 := by norm_num

end DecimalBlocks.FoldedMonic
