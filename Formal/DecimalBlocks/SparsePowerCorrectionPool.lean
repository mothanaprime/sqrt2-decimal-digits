import Mathlib.Tactic

/-! A finite decimal grid certificate implies hits in every translated rectangle.
The concrete table of square-root phases is checked separately in Python. -/

namespace DecimalBlocks.SparsePowerCorrectionPool

/-- The residue accumulated by decimal prefix long division is precisely the
index of the half-open grid cell containing the fractional part. -/
theorem grid_label (g : ℤ) (hg : 0 < g) (x : ℝ) :
    ⌊(g:ℝ)*x⌋ % g = ⌊(g:ℝ)*Int.fract x⌋ := by
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  have hx : (g:ℝ)*x = (g:ℝ)*Int.fract x + ((g*⌊x⌋:ℤ):ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  have hlo : 0 ≤ ⌊(g:ℝ)*Int.fract x⌋ := Int.floor_nonneg.mpr
    (mul_nonneg hg'.le (Int.fract_nonneg x))
  have hhi : ⌊(g:ℝ)*Int.fract x⌋ < g := Int.floor_lt.mpr
    (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hg')
  rw [hx, Int.floor_add_intCast, Int.add_emod]
  simp [Int.emod_eq_of_lt hlo hhi]

/-- Pick the grid boundary strictly to the right of a lifted left endpoint.
Every point in that same cell enters the open interval after translation. -/
theorem cell_in_translated_arc (g : ℤ) (hg : 0 < g)
    (s a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (width : 2 ≤ (g:ℝ)*(b-a)) :
    ∃ i : ℤ, 0 ≤ i ∧ i < g ∧ ∀ x : ℝ, ⌊(g:ℝ)*Int.fract x⌋ = i →
      Int.fract (s+x) ∈ Set.Ioo a b := by
  let k : ℤ := ⌊(g:ℝ)*(a-s)⌋ + 1
  refine ⟨k % g, Int.emod_nonneg _ (ne_of_gt hg), Int.emod_lt_of_pos _ hg, ?_⟩
  intro x label
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  have kl : (g:ℝ)*(a-s) < (k:ℝ) := by
    simp [k]
  have kr : (k:ℝ) ≤ (g:ℝ)*(a-s) + 1 := by
    simpa [k] using add_le_add_right (Int.floor_le ((g:ℝ)*(a-s))) 1
  have split : ((k % g:ℤ):ℝ) + (g:ℝ)*((k/g:ℤ):ℝ) = (k:ℝ) := by
    exact_mod_cast Int.emod_add_ediv k g
  have xl := Int.floor_le ((g:ℝ)*Int.fract x)
  have xr := Int.lt_floor_add_one ((g:ℝ)*Int.fract x)
  rw [label] at xl xr
  let y : ℝ := s + Int.fract x + ((k/g:ℤ):ℝ)
  have left : a < y := by
    apply lt_of_mul_lt_mul_left (a := (g:ℝ)) _ hg'.le
    dsimp [y]
    linarith only [xl, split, kl]
  have right : y < b := by
    apply lt_of_mul_lt_mul_left (a := (g:ℝ)) _ hg'.le
    dsimp [y]
    linarith only [xr, split, kr, width]
  have lift : s+x = y + ((⌊x⌋-k/g:ℤ):ℝ) := by
    dsimp [y]
    rw [Int.fract]
    push_cast
    ring
  rw [lift, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨ha.trans left.le, right.trans_le hb⟩]
  exact ⟨left, right⟩

/-- A common representative for each pair of grid indices suffices, even for
two independently chosen real translations of the two coordinates. -/
theorem translated_rectangle {ι : Type*} (u v : ι → ℝ)
    (g h : ℤ) (hg : 0 < g) (hh : 0 < h)
    (cover : ∀ i : ℤ, 0 ≤ i → i < g → ∀ l : ℤ, 0 ≤ l → l < h →
      ∃ j : ι, ⌊(g:ℝ)*Int.fract (u j)⌋ = i ∧ ⌊(h:ℝ)*Int.fract (v j)⌋ = l)
    (s₁ s₂ a₁ b₁ a₂ b₂ : ℝ)
    (a₁lo : 0 ≤ a₁) (b₁hi : b₁ ≤ 1) (w₁ : 2 ≤ (g:ℝ)*(b₁-a₁))
    (a₂lo : 0 ≤ a₂) (b₂hi : b₂ ≤ 1) (w₂ : 2 ≤ (h:ℝ)*(b₂-a₂)) :
    ∃ j : ι, Int.fract (s₁+u j) ∈ Set.Ioo a₁ b₁ ∧
      Int.fract (s₂+v j) ∈ Set.Ioo a₂ b₂ := by
  obtain ⟨i, il, ir, first⟩ := cell_in_translated_arc g hg s₁ a₁ b₁ a₁lo b₁hi w₁
  obtain ⟨l, ll, lr, second⟩ := cell_in_translated_arc h hh s₂ a₂ b₂ a₂lo b₂hi w₂
  obtain ⟨j, hj₁, hj₂⟩ := cover i il ir l ll lr
  exact ⟨j, first _ hj₁, second _ hj₂⟩

/-- The correction coefficient nine preserves the residue one modulo nine. -/
theorem correction_mod_nine (t j : ℕ) :
    ((10:ℤ)^t + 9*10^j) % 9 = 1 := by
  have power : (10:ℤ)^t % 9 = 1 := by
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
  rw [Int.add_emod, power]
  simp

/-- When the multiplier is one modulo nine, its shift by 7/9 is a fixed
translation of its unshifted fractional part. -/
theorem shifted_fraction (k : ℤ) (hk : k % 9 = 1) (y : ℝ) :
    Int.fract ((k:ℝ)*(y-7/9)) = Int.fract ((k:ℝ)*y-7/9) := by
  have split := Int.emod_add_ediv k 9
  rw [hk] at split
  have h : 1 + 9*((k/9:ℤ):ℝ) = (k:ℝ) := by exact_mod_cast split
  have lift : (k:ℝ)*(y-7/9) =
      (k:ℝ)*y-7/9 + ((-7*(k/9):ℤ):ℝ) := by
    push_cast
    linarith
  rw [lift, Int.fract_add_intCast]

end DecimalBlocks.SparsePowerCorrectionPool
