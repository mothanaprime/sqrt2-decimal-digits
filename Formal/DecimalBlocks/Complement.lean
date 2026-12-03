import DecimalBlocks.RealDigits

namespace DecimalBlocks

/-- At every starting position the positive integral multiples of x and of 1-x
have digitwise complementary blocks. No interval restriction on irrational x
is necessary when blocks are defined by floor differences. -/
theorem radixBlock_mul_one_sub {b : ℕ} (hb : 2 ≤ b) (n k m : ℕ)
    (hm : 0 < m) {x : ℝ} (hx : Irrational x) :
    radixBlock b n k ((m : ℝ) * (1-x)) =
      (b : ℤ)^k - 1 - radixBlock b n k ((m : ℝ)*x) := by
  have h := radixBlock_int_sub b n k hb (m : ℤ) ((m : ℝ)*x)
    (hx.natCast_mul (Nat.ne_of_gt hm))
  simpa only [Int.cast_natCast, mul_sub, mul_one] using h

/-- The same multiplier works at unboundedly many sliding starts. -/
def HasBlockMultiplier (b k M : ℕ) (w : ℤ) (x : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ M ∧
    ∀ N : ℕ, ∃ n ≥ N, radixBlock b n k ((m : ℝ)*x) = w

/-- At a fixed bound the complement exchanges x and 1-x, preserving the
positive multiplier and every occurrence's starting index. -/
theorem hasBlockMultiplier_one_sub_iff {b : ℕ} (hb : 2 ≤ b) (k M : ℕ)
    (w : ℤ) {x : ℝ} (hx : Irrational x) :
    HasBlockMultiplier b k M w (1-x) ↔
      HasBlockMultiplier b k M ((b : ℤ)^k-1-w) x := by
  constructor <;> rintro ⟨m,hm,hM,occurs⟩ <;> refine ⟨m,hm,hM,?_⟩ <;> intro N
  · obtain ⟨n,hn,h⟩ := occurs N
    rw [radixBlock_mul_one_sub hb n k m hm hx] at h
    exact ⟨n,hn,by omega⟩
  · obtain ⟨n,hn,h⟩ := occurs N
    exact ⟨n,hn,by rw [radixBlock_mul_one_sub hb n k m hm hx,h]; omega⟩

/-- Universal multiplier bound, with all irrational real inputs quantified. -/
def UniformBlockBound (b k : ℕ) (w : ℤ) (M : ℕ) : Prop :=
  ∀ x : ℝ, Irrational x → HasBlockMultiplier b k M w x

/-- Integer translation of the input preserves the blocks in each multiple. -/
theorem radixBlock_mul_fract_input (b n k m : ℕ) (x : ℝ) :
    radixBlock b n k ((m : ℝ)*x) = radixBlock b n k ((m : ℝ)*Int.fract x) := by
  have h : (b : ℝ)^n*((m : ℝ)*x) = (b : ℝ)^n*((m : ℝ)*Int.fract x) +
      (((b : ℤ)^n * (m : ℤ) * ⌊x⌋ : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    ring
  rw [radixBlock_eq_floor_fract, radixBlock_eq_floor_fract, h, Int.fract_add_intCast]

/-- Irrational inputs in the open unit interval suffice for the universal bound. -/
theorem uniformBlockBound_iff_unitInterval (b k : ℕ) (w : ℤ) (M : ℕ) :
    UniformBlockBound b k w M ↔
      ∀ x : ℝ, 0 < x → x < 1 → Irrational x → HasBlockMultiplier b k M w x := by
  refine ⟨fun h x _ _ hx => h x hx, ?_⟩
  intro h x hx
  have hfrac : Irrational (Int.fract x) := hx.sub_intCast ⌊x⌋
  obtain ⟨m,hm,hM,occurs⟩ := h (Int.fract x)
    (lt_of_le_of_ne (Int.fract_nonneg x) hfrac.ne_zero.symm) (Int.fract_lt_one x) hfrac
  refine ⟨m,hm,hM,?_⟩
  intro N
  obtain ⟨n,hn,heq⟩ := occurs N
  exact ⟨n,hn,(radixBlock_mul_fract_input b n k m x).trans heq⟩

private theorem uniformBlockBound_complement_imp {b : ℕ} (hb : 2 ≤ b) (k M : ℕ)
    (w : ℤ) (h : UniformBlockBound b k w M) :
    UniformBlockBound b k ((b : ℤ)^k-1-w) M := by
  intro x hx
  have irr : Irrational (1-x) := by simpa using hx.natCast_sub 1
  exact (hasBlockMultiplier_one_sub_iff hb k M w hx).mp (h (1-x) irr)

theorem uniformBlockBound_complement_iff {b : ℕ} (hb : 2 ≤ b) (k M : ℕ) (w : ℤ) :
    UniformBlockBound b k w M ↔ UniformBlockBound b k ((b : ℤ)^k-1-w) M := by
  refine ⟨uniformBlockBound_complement_imp hb k M w, fun h => ?_⟩
  have h' := uniformBlockBound_complement_imp hb k M ((b : ℤ)^k-1-w) h
  rwa [show (b : ℤ)^k-1-((b : ℤ)^k-1-w)=w by ring] at h'

/-- Equality of the full sets of admissible bounds implies equality of any
existing minimum without making any existence assumption. -/
theorem admissibleBlockBounds_complement {b : ℕ} (hb : 2 ≤ b) (k : ℕ) (w : ℤ) :
    {M : ℕ | UniformBlockBound b k w M} =
      {M : ℕ | UniformBlockBound b k ((b : ℤ)^k-1-w) M} := by
  ext M
  exact uniformBlockBound_complement_iff hb k M w

end DecimalBlocks
