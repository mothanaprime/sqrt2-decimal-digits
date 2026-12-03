import DecimalBlocks.UnitWindowPrimePhase

namespace DecimalBlocks.PrimeWindowBandwidth

/-- In a split residue algebra the two coordinates independently avoid two
distinct values. This is the local count for the two shifted norm forms. -/
theorem split_survivors {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]
    (a b : G) (ha : a ≠ 0) (hb : b ≠ 0) :
    (((Finset.univ.erase 0).erase (-a)) ×ˢ
      ((Finset.univ.erase 0).erase (-b))).card = (Fintype.card G - 2)^2 := by
  have cnt (x : G) (hx : x ≠ 0) :
      ((Finset.univ.erase 0).erase (-x)).card = Fintype.card G - 2 := by
    rw [Finset.card_erase_of_mem (by simp [hx])]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  rw [Finset.card_product, cnt a ha, cnt b hb, pow_two]

/-- For two true integer rows, the difference norm is an integer. Given
a nonzero norm, small errors in the two rows force distant denominators. -/
theorem difference_spacing {a b t D N : ℝ} (hD : 0 < D) (hN : 2*D ≤ N)
    (ht : 0 ≤ t) (err : |a-t*b| ≤ D/N)
    (norm : 1 ≤ |a^2-(t*b)^2|) : N ≤ 4*D*t*|b| := by
  have pn : 0 < N := by linarith
  have half : D/N ≤ 1/2 := (div_le_div_iff₀ pn (by norm_num)).2 (by linarith)
  have prod : |a^2-(t*b)^2| = |a-t*b| * |a+t*b| := by
    rw [← abs_mul]
    congr 1
    ring
  have upper : |a+t*b| ≤ D/N+2*t*|b| := by
    calc
      _ = |(a-t*b)+(2*t)*b| := by congr 1; ring
      _ ≤ |a-t*b|+|(2*t)*b| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*t)]; linarith
  rw [prod] at norm
  have bound := mul_le_mul err upper (abs_nonneg _) (div_nonneg hD.le pn.le)
  have ne : 0 < D/N := div_pos hD pn
  have sq := mul_le_mul_of_nonneg_left half ne.le
  have hn : 1/2 ≤ D/N*(2*t*|b|) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hn pn.le
  field_simp at hmul
  nlinarith

end DecimalBlocks.PrimeWindowBandwidth
