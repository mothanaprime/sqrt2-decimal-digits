import Mathlib.Tactic

namespace DecimalBlocks.RegularGapEndpoints

open Set

/-- A closed interval shorter than a test gap cannot cross that gap if both
endpoints already avoid its interior. -/
theorem hull_avoids {a b u v : ℝ} (width : b-a < v-u)
    (ha : a ∉ Ioo u v) (hb : b ∉ Ioo u v) :
    Disjoint (Icc a b) (Ioo u v) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨hax,hxb⟩ ⟨hux,hxv⟩
  have hau : a ≤ u := by
    by_contra! h
    exact ha ⟨h, lt_of_le_of_lt hax hxv⟩
  have hvb : v ≤ b := by
    by_contra! h
    exact hb ⟨lt_of_lt_of_le hux hxb,h⟩
  linarith

/-- Replacing all pieces by their attained hulls keeps precisely the open
gaps longer than every piece. The index set can include all integer lifts. -/
theorem union_hull_gap_iff {ι : Type*} {pieces : ι → Set ℝ} {a b : ι → ℝ}
    (bounds : ∀ i, pieces i ⊆ Icc (a i) (b i))
    (left : ∀ i, a i ∈ pieces i) (right : ∀ i, b i ∈ pieces i)
    {u v : ℝ} (width : ∀ i, b i-a i < v-u) :
    Disjoint (⋃ i, pieces i) (Ioo u v) ↔
      Disjoint (⋃ i, Icc (a i) (b i)) (Ioo u v) := by
  simp only [Set.disjoint_iUnion_left]
  constructor
  · intro h i
    exact hull_avoids (width i) (Set.disjoint_left.mp (h i) (left i))
      (Set.disjoint_left.mp (h i) (right i))
  · intro h i
    exact (h i).mono_left (bounds i)

/-- At a complementary interval between attained hulls the two boundary
points really are a right endpoint and a left endpoint of individual pieces. -/
theorem gap_endpoints {ι : Type*} {a b : ι → ℝ} {u v : ℝ}
    (huv : u < v) (left : u ∈ ⋃ i, Icc (a i) (b i))
    (right : v ∈ ⋃ i, Icc (a i) (b i))
    (emptyGap : Disjoint (⋃ i, Icc (a i) (b i)) (Ioo u v)) :
    (∃ i, b i = u) ∧ ∃ j, a j = v := by
  obtain ⟨i,hai,hib⟩ := Set.mem_iUnion.mp left
  obtain ⟨j,haj,hjb⟩ := Set.mem_iUnion.mp right
  have disj := Set.disjoint_iUnion_left.mp emptyGap
  constructor
  · refine ⟨i, le_antisymm ?_ hib⟩
    by_contra! h
    let x := (u+min v (b i))/2
    have hmin : u < min v (b i) := lt_min huv h
    have hx : u < x := by dsimp [x]; linarith
    have hx' : x < min v (b i) := by dsimp [x]; linarith
    exact Set.disjoint_left.mp (disj i)
      ⟨hai.trans hx.le, hx'.le.trans (min_le_right _ _)⟩
      ⟨hx, hx'.trans_le (min_le_left _ _)⟩
  · refine ⟨j, le_antisymm haj ?_⟩
    by_contra! h
    let x := (max u (a j)+v)/2
    have hmax : max u (a j) < v := max_lt huv h
    have hx : x < v := by dsimp [x]; linarith
    have hx' : max u (a j) < x := by dsimp [x]; linarith
    exact Set.disjoint_left.mp (disj j)
      ⟨(le_max_right _ _).trans hx'.le, hx.le.trans hjb⟩
      ⟨(le_max_left _ _).trans_lt hx',hx⟩


/-- For a padded track read from a word of the form u v^n w, the block value
is affine in the total place value. L and R are the place values of u and w. -/
theorem repeated_block_affine (u v w L R step : ℚ) (n : ℕ)
    (hL : L ≠ 0) (hs : step ≠ 1) :
    u * step^n * R + v * (∑ i ∈ Finset.range n, step^i) * R + w =
      ((u + v/(step-1))/L) * (L * step^n * R) + (w - v*R/(step-1)) := by
  have hstep : step - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hsum : (∑ i ∈ Finset.range n, step^i) = (step^n-1)/(step-1) := by
    exact (eq_div_iff hstep).2 (geom_sum_mul step n)
  rw [hsum]
  field_simp
  ring

end DecimalBlocks.RegularGapEndpoints
