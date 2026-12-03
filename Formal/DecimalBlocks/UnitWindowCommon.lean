import DecimalBlocks.PrivatePrimeSieve
import Mathlib.GroupTheory.OrderOfElement

namespace DecimalBlocks.UnitWindowCommon

/-- All hits following one projective geometric progression give differences
in a common kernel. We use additive notation for this finite group. -/
theorem difference_in_kernel {G : Type*} [AddCommGroup G] (u v : G)
    {i j m n : ℤ} (h : i • v + m • u = j • v + n • u) :
    (i-j) • v + (m-n) • u = 0 := by
  rw [sub_smul, sub_smul]
  calc
    _ = (i • v + m • u) - (j • v + n • u) := by abel
    _ = 0 := sub_eq_zero.mpr h

/-- The order of the Pell unit divides each two by two minor,
without assuming that the full projective group is cyclic. -/
theorem period_dvd_det {G : Type*} [AddCommGroup G] (u v : G)
    (h n j p : ℤ) (one : h • v + n • u = 0) (two : j • v + p • u = 0) :
    (addOrderOf u : ℤ) ∣ j*n-h*p := by
  have a : (j*h) • v + (j*n) • u = 0 := by
    simpa [smul_add, smul_smul] using congrArg (fun z : G => j • z) one
  have b : (j*h) • v + (h*p) • u = 0 := by
    simpa [smul_add, smul_smul, mul_comm h j] using congrArg (fun z : G => h • z) two
  apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
  rw [sub_smul,sub_eq_zero]
  exact add_left_cancel (a.trans b.symm)

/-- Area of a triangle in a thin strip around an irrational line after
subtracting a reference point. The two errors are difference errors. -/
theorem strip_area {h n j p α C L : ℝ}
    (hh : |h| ≤ L) (hj : |j| ≤ L)
    (hn : |n-α*h| ≤ 2*C) (hp : |p-α*j| ≤ 2*C) : |j*n-h*p| ≤ 4*L*C := by
  have prod₁ := mul_le_mul hj hn (abs_nonneg _) ((abs_nonneg _).trans hj)
  have prod₂ := mul_le_mul hh hp (abs_nonneg _) ((abs_nonneg _).trans hh)
  calc
    _ = |j*(n-α*h)-h*(p-α*j)| := by congr 1; ring
    _ ≤ |j*(n-α*h)|+|h*(p-α*j)| := abs_sub _ _
    _ ≤ 4*L*C := by simpa only [abs_mul] using
        (show |j| * |n-α*h| + |h| * |p-α*j| ≤ 4*L*C by linarith)

/-- A nonzero denominator and an integer rational approximation to the strip
slope give a short interval containing the integer coordinate b*n-a*h. -/
theorem projection_width {h n α L C a b : ℝ}
    (hb : 0 < b) (hh : |h| ≤ L) (hn : |n-α*h| ≤ 2*C)
    (ha : |b*α-a| ≤ 1/b) : |b*n-a*h| ≤ 2*b*C+L/b := by
  have x := mul_le_mul_of_nonneg_left hn hb.le
  have y := mul_le_mul hh ha (abs_nonneg _) ((abs_nonneg _).trans hh)
  calc
    _ = |b*(n-α*h)+h*(b*α-a)| := by congr 1; ring
    _ ≤ |b*(n-α*h)|+|h*(b*α-a)| := abs_add_le _ _
    _ ≤ 2*b*C+L/b := by rw [abs_mul,abs_mul,abs_of_pos hb]; nlinarith [show L*(1/b)=L/b by ring]

/-- On a nonparallel line the rational projection records the abscissa
injectively. This identity also covers vertical and repeated points. -/
theorem projection_separates {a b h n j p : ℤ} (line : h*p=j*n)
    (not_parallel : b*n-a*h ≠ 0) (same : b*p-a*j=0) : j=0 := by
  have eq : j*(b*n-a*h)=h*(b*p-a*j) := by
    linear_combination -b*line
  rw [same,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_right not_parallel

/-- Points on the parallel line have abscissae in one residue class mod b. -/
theorem parallel_spacing {a b h n : ℤ} (reduced : IsCoprime b a)
    (same : b*n=a*h) : b ∣ h := by
  exact reduced.dvd_of_dvd_mul_left ⟨n,same.symm⟩

/-- Once a ratio is a rational scalar in the actual quadratic field, its
unit exponent produces a half-integral slope. The Archimedean exponent
window then allows only bounded time differences. -/
theorem half_integer_gap {h n z : ℤ} {α C : ℝ} (positive : 0 ≤ h)
    (lower : 5/8 ≤ α) (upper : α ≤ 3/4) (scalar : 2*n=z*h)
    (window : |(n:ℝ)-α*h| ≤ C) : (h:ℝ) ≤ 8*C := by
  have hz : (2:ℝ)*n=(z:ℝ)*h := by exact_mod_cast scalar
  have hh : 0 ≤ (h:ℝ) := by exact_mod_cast positive
  obtain ⟨lo,hi⟩ := abs_le.mp window
  by_cases small : z ≤ 1
  · have hz' : (z:ℝ) ≤ 1 := by exact_mod_cast small
    nlinarith only [mul_le_mul_of_nonneg_right hz' hh,
      mul_le_mul_of_nonneg_right lower hh,lo,hz]
  · have hz' : (2:ℝ) ≤ z := by exact_mod_cast (show 2 ≤ z by omega)
    nlinarith only [mul_le_mul_of_nonneg_right hz' hh,
      mul_le_mul_of_nonneg_right upper hh,hi,hz,hh]

/-- Distinct primitive lifts of a projective residue have height product at
least half the modulus. This is used on ratios of two balanced generators. -/
theorem projective_height_gap {G a b c d M U : ℤ}
    (positive : 0 < G) (div : G ∣ a*d-b*c) (ne : a*d-b*c ≠ 0)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ U) (hd : |d| ≤ U) :
    G ≤ 2*M*U := by
  obtain ⟨t,eq⟩ := div
  have ht : t ≠ 0 := by intro h; apply ne; simp [eq,h]
  have hp : 0 < |t| := abs_pos.mpr ht
  have ht' : (1:ℤ) ≤ |t| := by omega
  calc
    G ≤ |a*d-b*c| := by
      rw [eq,abs_mul,abs_of_pos positive]
      simpa using mul_le_mul_of_nonneg_left ht' positive.le
    _ ≤ |a*d|+|b*c| := abs_sub _ _
    _ ≤ 2*M*U := by
      rw [abs_mul,abs_mul]
      have hm := (abs_nonneg _).trans ha
      nlinarith only [mul_le_mul ha hd (abs_nonneg _) hm,
        mul_le_mul hb hc (abs_nonneg _) hm]

/-- Comparing conjugate embeddings eliminates the unknown rational scalar.
x,y are the positive absolute values of the embeddings of the first lift,
and x',y' those of the second. -/
theorem balanced_lifts {x y x' y' r T W : ℝ}
    (hx : 0 < x) (hr : 0 < r) (hT : 0 < T) (hW : 0 ≤ W)
    (xEq : x'=r*x*T) (yEq : y'*T=r*y) (balance₁ : y ≤ W*x)
    (balance₂ : x' ≤ W*y') : T ≤ W := by
  have cross := mul_le_mul_of_nonneg_right balance₂ hT.le
  have eq : W*y'*T=W*r*y := by linear_combination W*yEq
  rw [xEq,eq] at cross
  have h := mul_le_mul_of_nonneg_left balance₁ (mul_nonneg hW hr.le)
  have sq : (r*x)*T^2 ≤ (r*x)*W^2 := by nlinarith only [h,cross]
  exact (sq_le_sq₀ hT.le hW).mp ((mul_le_mul_iff_of_pos_left (mul_pos hr hx)).mp sq)

end DecimalBlocks.UnitWindowCommon
