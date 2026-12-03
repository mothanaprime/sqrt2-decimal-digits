import Mathlib

namespace DecimalBlocks.CarryMirrorEnergy

/-- Inserting the true tail before estimating the convolution. -/
theorem insertTail (P G X S W C c E Y : ℂ)
    (hp : P ≠ 0) (hy : P*Y = X-G)
    (he : S*(S-c*C) = (E-4*G*W)/P-W^2) :
    S*(S-c*C) = 4*Y*W-W^2+(E-4*X*W)/P := by
  rw [he, show G = X-P*Y by linear_combination hy]
  field_simp
  ring

/-- Two estimates for the loss on the long and short arcs. -/
theorem arcLoss (S A : ℂ) :
    let Q := (S * star A).re
    0 ≤ ‖S*A‖ - Q ∧
    ‖S*A‖ - Q ≤ ‖S-A‖^2/2 ∧
    ‖S*A‖ - Q ≤ 2*‖S*A‖ := by
  dsimp only
  have h := Complex.abs_re_le_norm (S * star A)
  rw [norm_mul, norm_star, abs_le] at h
  have hs : ‖S-A‖^2 = ‖S‖^2 + ‖A‖^2 - 2*(S * star A).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]
    ring
  rw [norm_mul]
  constructor
  · linarith
  constructor
  · nlinarith [sq_nonneg (‖S‖ - ‖A‖)]
  · linarith

theorem crossLower (Y W : ℂ) :
    4 * (Y * star W).re - ‖W‖^2 ≤ ‖4*Y*W-W^2‖ := by
  have h := Complex.re_le_norm ((4*Y-W) * star W)
  rw [norm_mul, norm_star] at h
  rw [show 4*Y*W-W^2 = (4*Y-W)*W by ring, norm_mul]
  refine le_trans ?_ h
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  norm_num
  nlinarith

/-- The coefficient cancels exactly with the Parseval upper bound. -/
theorem outerDistance (u v y b : ℝ) (hu : u=0 ∨ u=1)
    (hv : v=0 ∨ v=1) (hd : u*v=0) :
    4*y*(v-u)-(v-u)^2 =
    (1-4*b)*(u+v)+2*(v-u)+4*(u*(b-y)+v*(y-(1-b))) := by
  rcases hu with h|h <;> rcases hv with g|g <;> subst u <;> subst v <;>
    norm_num at hd ⊢ <;> ring

/-- At a fixed outer endpoint, a change of half costs a definite distance. -/
theorem exitCost (b dist : ℝ) (B : ℝ) (hb : 0 < B)
    (h : ¬ B*dist < b) : b/B ≤ dist := by
  rw [div_le_iff₀ hb, mul_comm]
  exact le_of_not_gt h

/-- No empirical-frequency hypothesis is needed in the one-sided
Abel bound. Inputs are the limiting radial identity and energy estimates. -/
theorem singleAbel (p w y : ℝ)
    (hy : 0 < 4*y-w)
    (he : p*(p-16/99)=w*(4*y-w))
    (hup : 4*y-w ≤ 4-(2-8/99)*p+(1-8/99)*w)
    (hw : 4*w ≤ (9/10+(1-2*(16/99))/(9/10)-2*(1-16/99))*p
      +(16/99)^2/(9/10)) : p < 1/4 := by
  by_contra! hp
  have hl : 22/1000 < p*(p-16/99) := by nlinarith [sq_nonneg (p-1/4)]
  have hw0 : 0 < w := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hy.le]
  have hw1 : w < 571/100000 := by linarith
  have hy1 : 4*y-w < 353/100 := by linarith
  linarith [mul_lt_mul_of_pos_left hy1 hw0]

end DecimalBlocks.CarryMirrorEnergy
