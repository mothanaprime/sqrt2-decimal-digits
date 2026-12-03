import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowLagRatios

/-- Two near alignments of the same pair of strides have the same tag ratio.
Only the tags at the first stride need a size bound. The errors may have
either sign, and the endpoints of the error and tag bounds can be included. -/
theorem near_stride_ratios {q q' t t' u u' r D : ℤ}
    (ht : |t| ≤ r) (hu : |u| ≤ r) (hq' : 0 < q')
    (he : |q*t-q'*t'| ≤ D) (hf : |q*u-q'*u'| ≤ D)
    (small : 2*D*r < q') : t*u' = u*t' := by
  have det : q'*(t*u'-u*t') = u*(q*t-q'*t') - t*(q*u-q'*u') := by ring
  have bound :
      |q'*(t*u'-u*t')| ≤ 2*D*r := by
    rw [det]
    calc
      _ ≤ |u*(q*t-q'*t')| + |t*(q*u-q'*u')| := abs_sub _ _
      _ = |u| * |q*t-q'*t'| + |t| * |q*u-q'*u'| := by rw [abs_mul, abs_mul]
      _ ≤ r*D + r*D := add_le_add
        (mul_le_mul hu he (abs_nonneg _) (le_trans (abs_nonneg _) hu))
        (mul_le_mul ht hf (abs_nonneg _) (le_trans (abs_nonneg _) ht))
      _ = _ := by ring
  by_contra hn
  have hone := Int.one_le_abs (sub_ne_zero.mpr hn)
  rw [abs_mul, abs_of_pos hq'] at bound
  have lower : q' ≤ q' * |t*u'-u*t'| := by
    simpa using mul_le_mul_of_nonneg_left hone hq'.le
  omega

/-- Each point satisfying a short alignment with these two strides lies
on the same rational line as any chosen nonzero alignment. -/
theorem all_tags_on_one_line {q q' t t' r D : ℤ}
    (ht : |t| ≤ r) (hq' : 0 < q')
    (witness : |q*t-q'*t'| ≤ D) (small : 2*D*r < q') :
    ∀ u u' : ℤ, |u| ≤ r → |q*u-q'*u'| ≤ D → t*u' = u*t' := by
  intro u u' hu hnear
  exact near_stride_ratios ht hu hq' witness hnear small

/-- A fixed nonzero signed difference determines both tags within a
short alignment window. -/
theorem signed_difference_unique {q q' t t' u u' r D delta : ℤ}
    (ht : |t| ≤ r) (hu : |u| ≤ r) (hq' : 0 < q')
    (he : q*t-q'*t' = delta) (hf : q*u-q'*u' = delta)
    (within : |delta| ≤ D) (hne : delta ≠ 0) (small : 2*D*r < q') :
    t = u ∧ t' = u' := by
  have ray := near_stride_ratios ht hu hq' (he ▸ within) (hf ▸ within) small
  have cancel : (t-u)*delta = 0 := by linear_combination u*he-t*hf-q'*ray
  have tu := sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_right hne)
  subst u
  refine ⟨rfl, ?_⟩
  exact mul_left_cancel₀ hq'.ne' (show q'*t' = q'*u' by linarith)

/-- The four physical lags in a translated rectangle. -/
def rectangle_lags (d g h : ℤ) : Fin 4 → ℤ := ![d, d+g, d+h, d+g+h]

/-- An indexed pair of rectangle lags determines one of the four signed
linear combinations g, h, g+h, or h-g. The conclusion does not use any
ordering between the two time gaps. -/
theorem pair_locks_gap {a b : Fin 4} (hab : a < b)
    (d g h : ℤ) :
    let v := rectangle_lags d g h b - rectangle_lags d g h a
    v = g ∨ v = h ∨ v = g+h ∨ v = h-g := by
  fin_cases a <;> fin_cases b <;> norm_num [rectangle_lags] at *
  all_goals omega

/-- With the same ordered pair of labels in two configurations, the same
gap combination is locked in both. This gives an equality, even when the
base lag and both individual gaps can change. -/
theorem pair_locks_same_combination {a b : Fin 4} (hab : a < b)
    (d g h d' g' h' : ℤ)
    (same : rectangle_lags d g h b - rectangle_lags d g h a =
      rectangle_lags d' g' h' b - rectangle_lags d' g' h' a) :
    g = g' ∨ h = h' ∨ g+h=g'+h' ∨ h-g=h'-g' := by
  fin_cases a <;> fin_cases b <;> norm_num [rectangle_lags] at * <;> omega

end DecimalBlocks.PrimeWindowLagRatios
