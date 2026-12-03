import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowRectangleGap

/-- Affine interpolation between endpoint values in any convex set. -/
theorem interpolate_affine_mem {S : Set ℝ} (convex : Convex ℝ S)
    {p q G t : ℝ} (hG : 1 < G) (ht₁ : 1 ≤ t) (htG : t ≤ G)
    (h₁ : p+q ∈ S) (h₂ : p+G*q ∈ S) : p+t*q ∈ S := by
  let w := (t-1)/(G-1)
  have hn : 0 < G-1 := by linarith
  have w₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr ht₁) hn.le
  have w₁ : w ≤ 1 := (div_le_one hn).mpr (by linarith)
  have hw : w*(G-1) = t-1 := div_mul_cancel₀ _ hn.ne'
  have mix := convex h₁ h₂ (sub_nonneg.mpr w₁) w₀ (show 1-w+w=1 by ring)
  change (1-w)*(p+q) + w*(p+G*q) ∈ S at mix
  have id : (1-w)*(p+q) + w*(p+G*q) = p+t*q := by
    linear_combination q * hw
  rwa [id] at mix

/-- Any multiplier in both side intervals can be used, with the same
strict or non-strict endpoints as the given convex set. -/
theorem rectangle_convex {S : Set ℝ} (convex : Convex ℝ S) {D A B G H t : ℝ}
    (hG : 1 < G) (hH : 1 < H) (ht₁ : 1 ≤ t) (htG : t ≤ G) (htH : t ≤ H)
    (h₀₀ : D+A-B ∈ S) (h₁₀ : D+G*A-B ∈ S)
    (h₀₁ : D+A-H*B ∈ S) (h₁₁ : D+G*A-H*B ∈ S) : D+t*(A-B) ∈ S := by
  have atB := interpolate_affine_mem convex (p := D-B) (q := A) hG ht₁ htG
    (by convert h₀₀ using 1; ring) (by convert h₁₀ using 1; ring)
  have atHB := interpolate_affine_mem convex (p := D-H*B) (q := A) hG ht₁ htG
    (by convert h₀₁ using 1; ring) (by convert h₁₁ using 1; ring)
  have inside := interpolate_affine_mem convex (p := D+t*A) (q := -B) hH ht₁ htH
    (by convert atB using 1; ring) (by convert atHB using 1; ring)
  convert inside using 1; ring

/-- A rectangle in the open error band stays there after a common rescaling. -/
theorem rectangle_interpolate {D A B G H t e : ℝ}
    (hG : 1 < G) (hH : 1 < H) (ht₁ : 1 ≤ t) (htG : t ≤ G) (htH : t ≤ H)
    (h₀₀ : |D+A-B| < e) (h₁₀ : |D+G*A-B| < e)
    (h₀₁ : |D+A-H*B| < e) (h₁₁ : |D+G*A-H*B| < e) :
    |D+t*(A-B)| < e :=
  abs_lt.mpr (rectangle_convex (convex_Ioo (-e) e) hG hH ht₁ htG htH
    (abs_lt.mp h₀₀) (abs_lt.mp h₁₀) (abs_lt.mp h₀₁) (abs_lt.mp h₁₁))

/-- Nearby real values with sufficiently short errors have the same
nearest-integer lift. The three error bounds are strict. -/
theorem same_integer_lift {x y e : ℝ} {i j : ℤ} (small : 3*e ≤ 1)
    (hx : |x-i| < e) (hy : |y-j| < e) (near : |x-y| < e) : i=j := by
  by_contra h
  have integer : (1:ℝ) ≤ |(i:ℝ)-j| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  rw [abs_lt] at hx hy near
  have tiny : |(i:ℝ)-j| < 1 := abs_lt.mpr (by constructor <;> linarith)
  linarith

/-- A nonzero difference of rational phases, after subtracting any fixed
integer lift, has spacing at least the reciprocal of the denominator lcm. -/
theorem rational_lcm_gap (a b z : ℤ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (ne : (a:ℝ)/m - (b:ℝ)/n - z ≠ 0) :
    1 ≤ (m.lcm n : ℝ) * |(a:ℝ)/m - (b:ℝ)/n - z| := by
  obtain ⟨u, hu⟩ := Nat.dvd_lcm_left m n
  obtain ⟨v, hv⟩ := Nat.dvd_lcm_right m n
  have mr : (m:ℝ) ≠ 0 := by positivity
  have nr : (n:ℝ) ≠ 0 := by positivity
  have lu : (m.lcm n : ℝ) = m*(u:ℝ) := by exact_mod_cast hu
  have lv : (m.lcm n : ℝ) = n*(v:ℝ) := by exact_mod_cast hv
  have ma : (m.lcm n : ℝ)*((a:ℝ)/m) = u*a := by rw [lu]; field_simp; ring
  have nb : (m.lcm n : ℝ)*((b:ℝ)/n) = v*b := by rw [lv]; field_simp; ring
  let k : ℤ := u*a-v*b-(m.lcm n : ℤ)*z
  have scaled : (m.lcm n : ℝ)*((a:ℝ)/m - (b:ℝ)/n - z) = k := by
    rw [mul_sub, mul_sub, ma, nb]
    simp [k]
  have lpos : (0:ℝ) < m.lcm n := by exact_mod_cast Nat.lcm_pos hm hn
  have kn : k ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at scaled
    exact (mul_ne_zero lpos.ne' ne) scaled
  have ki : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs kn
  rwa [← scaled, abs_mul, abs_of_pos lpos] at ki

/-- A full decimal rectangle forces distinct phases. Its short sides
also bound their difference before clearing the two denominators. -/
theorem real_rectangle_gap {D A B G H e : ℝ} (hG : 10 ≤ G) (hH : 10 ≤ H)
    (aSide : |(G-1)*A| < e) (bSide : |(H-1)*B| < e)
    (inner : e ≤ 10*|D+A-B|)
    (h₀₀ : |D+A-B| < e) (h₁₀ : |D+G*A-B| < e)
    (h₀₁ : |D+A-H*B| < e) (h₁₁ : |D+G*A-H*B| < e) :
    D ≠ 0 ∧ 9*|D| < 11*e := by
  have ten := rectangle_interpolate (t := 10) (by linarith) (by linarith)
    (by norm_num) hG hH h₀₀ h₁₀ h₀₁ h₁₁
  constructor
  · intro zero
    subst D
    norm_num only [zero_add, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10)] at ten inner
    linarith
  · rw [abs_mul, abs_of_nonneg (show 0 ≤ G-1 by linarith)] at aSide
    rw [abs_mul, abs_of_nonneg (show 0 ≤ H-1 by linarith)] at bSide
    have a₉ : 9*|A| < e := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by linarith : 9 ≤ G-1) (abs_nonneg A)) aSide
    have b₉ : 9*|B| < e := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by linarith : 9 ≤ H-1) (abs_nonneg B)) bSide
    have tri : |D| ≤ |D+A-B| + |B| + |A| := by
      calc
        |D| = |(D+A-B+B)-A| := by ring_nf
        _ ≤ |D+A-B+B| + |A| := abs_sub _ _
        _ ≤ _ := by linarith [abs_add_le (D+A-B) B]
    linarith

/-- Full assembly with four a priori independent integer lifts. The
conclusions give distinct rational phases modulo one and a strict lower
bound for the least common multiple of their denominators. -/
theorem rational_rectangle_gap (a b : ℤ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    {d A B G H e : ℝ} (hd : d = (a:ℝ)/m - (b:ℝ)/n)
    (hG : 10 ≤ G) (hH : 10 ≤ H) (small : 3*e ≤ 1)
    (aSide : |(G-1)*A| < e) (bSide : |(H-1)*B| < e)
    (z₀₀ z₁₀ z₀₁ z₁₁ : ℤ)
    (inner : e ≤ 10*|d+A-B-z₀₀|)
    (h₀₀ : |d+A-B-z₀₀| < e) (h₁₀ : |d+G*A-B-z₁₀| < e)
    (h₀₁ : |d+A-H*B-z₀₁| < e) (h₁₁ : |d+G*A-H*B-z₁₁| < e) :
    (∀ u : ℤ, d ≠ (u:ℝ)) ∧ 9 < 11 * e * (m.lcm n : ℝ) := by
  have nearA (b₀ : ℝ) : |(d+A-b₀) - (d+G*A-b₀)| < e := by
    rw [show d+A-b₀ - (d+G*A-b₀) = -((G-1)*A) by ring, abs_neg]
    exact aSide
  have nearB : |(d+A-B) - (d+A-H*B)| < e := by
    rw [show d+A-B - (d+A-H*B) = (H-1)*B by ring]
    exact bSide
  have z₁ := same_integer_lift small h₀₀ h₁₀ (nearA B)
  have z₂ := same_integer_lift small h₀₀ h₀₁ nearB
  have z₃ := same_integer_lift small h₀₁ h₁₁ (nearA (H*B))
  subst z₁₁
  subst z₀₁
  subst z₁₀
  have move (x y : ℝ) : d+x-y-z₀₀ = (d-z₀₀)+x-y := by ring
  rw [move] at inner h₀₀ h₁₀ h₀₁ h₁₁
  obtain ⟨ne, upper⟩ := real_rectangle_gap hG hH aSide bSide inner h₀₀ h₁₀ h₀₁ h₁₁
  constructor
  · intro u hu
    have un : u-z₀₀ ≠ 0 := by
      intro eq
      apply ne
      rw [hu, sub_eq_zero.mp eq, sub_self]
    have lower : (1:ℝ) ≤ |(u:ℝ)-z₀₀| := by exact_mod_cast Int.one_le_abs un
    rw [← hu] at lower
    linarith
  · have lower : 1 ≤ (m.lcm n : ℝ)*|d-z₀₀| := by
      subst d
      exact rational_lcm_gap a b z₀₀ m n hm hn ne
    have pos : (0:ℝ) < m.lcm n := by exact_mod_cast Nat.lcm_pos hm hn
    nlinarith [mul_lt_mul_of_pos_left upper pos]

/-- The first and interpolated corner errors share a closed inner and an
open outer endpoint. Their common sign improves the constant to 11/10. -/
theorem same_sign_scalar_gap {c u v e : ℝ} (relation : 9*c=10*u-v)
    (bands : (u ∈ Set.Ico (e/10) e ∧ v ∈ Set.Ico (e/10) e) ∨
      (u ∈ Set.Ioc (-e) (-(e/10)) ∧ v ∈ Set.Ioc (-e) (-(e/10)))) :
    0 < |c| ∧ 10*|c| < 11*e := by
  rcases bands with ⟨⟨hu₁,hu₂⟩,⟨hv₁,hv₂⟩⟩ | ⟨⟨hu₁,hu₂⟩,⟨hv₁,hv₂⟩⟩
  · have hc : 0 < c := by linarith
    rw [abs_of_pos hc]
    exact ⟨hc, by linarith⟩
  · have hc : c < 0 := by linarith
    rw [abs_of_neg hc]
    constructor <;> linarith

/-- The improved lcm bound for a common lift of a full same-sign
rectangle. The rational phases may have non-reduced denominators. -/
theorem same_sign_rational_rectangle (a b z : ℤ) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) {c A B G H e : ℝ}
    (hc : c = (a:ℝ)/m - (b:ℝ)/n - z) (hG : 10 ≤ G) (hH : 10 ≤ H)
    (S : Set ℝ) (band : S=Set.Ico (e/10) e ∨ S=Set.Ioc (-e) (-(e/10)))
    (h₀₀ : c+A-B ∈ S) (h₁₀ : c+G*A-B ∈ S)
    (h₀₁ : c+A-H*B ∈ S) (h₁₁ : c+G*A-H*B ∈ S) :
    0 < |c| ∧ 10*|c| < 11*e ∧ 10 < 11*e*(m.lcm n : ℝ) := by
  have cv : Convex ℝ S := by
    rcases band with h | h
    · rw [h]; exact convex_Ico _ _
    · rw [h]; exact convex_Ioc _ _
  have ten := rectangle_convex cv (t := 10) (by linarith) (by linarith)
    (by norm_num) hG hH h₀₀ h₁₀ h₀₁ h₁₁
  have relation : 9*c=10*(c+A-B)-(c+10*(A-B)) := by ring
  have both := same_sign_scalar_gap relation (e := e) (by
    rcases band with h | h
    · exact Or.inl ⟨h ▸ h₀₀, h ▸ ten⟩
    · exact Or.inr ⟨h ▸ h₀₀, h ▸ ten⟩)
  have ne := abs_pos.mp both.1
  have lower : 1 ≤ (m.lcm n : ℝ)*|c| := by
    subst c
    exact rational_lcm_gap a b z m n hm hn ne
  have pos : (0:ℝ) < m.lcm n := by exact_mod_cast Nat.lcm_pos hm hn
  exact ⟨both.1,both.2,by nlinarith [mul_lt_mul_of_pos_left both.2 pos]⟩

/-- Clearing the two repunits U,V gives the gap numerator a. Their
common residue -1 also determines a from the far corner modulo M.
The multiplier L may come from the reduced phase denominators. -/
theorem far_corner_congruence {M U V L a pL pR p₀₀ p₁₁ : ℤ}
    (hU : M ∣ U+1) (hV : M ∣ V+1)
    (corners : p₁₁=p₀₀+pR-pL)
    (gap : a*U*V = L*(pR*U-pL*V-p₀₀*U*V)) :
    M ∣ a + L*p₁₁ := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv⟩ := hV
  have eu : U=M*u-1 := by linarith
  have ev : V=M*v-1 := by linarith
  refine ⟨(a+L*p₀₀)*(u+v-M*u*v) + L*(pR*u-pL*v), ?_⟩
  rw [corners]
  rw [eu, ev] at gap
  linear_combination gap

end DecimalBlocks.PrimeWindowRectangleGap
