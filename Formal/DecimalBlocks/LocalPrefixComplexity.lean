import DecimalBlocks.ShortLagShallow

namespace DecimalBlocks.LocalPrefixComplexity

open Finset

/-- A repeated block of an affine rational transform gives a two-term
sparse approximation to the original number. -/
theorem affine_repeat (x beta : ℝ) (a b c : ℤ) (hc : 0 < c)
    (model : (c:ℝ)*beta = a*x+b) (i d m : ℕ)
    (same : radixBlock 10 i m beta = radixBlock 10 (i+d) m beta) :
    ∃ z : ℤ, |(a:ℝ)*((10:ℝ)^i*((10:ℝ)^d-1))*x-z| < (c:ℝ)/10^m := by
  obtain ⟨t,hit⟩ := ShortLagShallow.hit_of_same_block beta i d m same
  refine ⟨c*t-((10:ℤ)^i*((10:ℤ)^d-1))*b,?_⟩
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  push_cast
  have eq : (a:ℝ)*(10^i*(10^d-1))*x - (c*t - (10^i*(10^d-1))*b) =
      c*(10^i*(10^d-1)*beta - t) := by
    linear_combination -(10^i*(10^d-1)) * model
  rw [eq,abs_mul,abs_of_pos hc']
  simpa only [mul_one_div] using mul_lt_mul_of_pos_left hit hc'

/-- If all the indicated sparse approximations are excluded, every one
of the first N starts gives a different word, even after the transform. -/
theorem all_prefix_blocks (x beta : ℝ) (a b c : ℤ) (hc : 0 < c)
    (model : (c:ℝ)*beta = a*x+b) (m N : ℕ)
    (sep : ∀ i d : ℕ, 0<d → i+d<N → ∀ z : ℤ,
      (c:ℝ)/10^m ≤ |(a:ℝ)*((10:ℝ)^i*((10:ℝ)^d-1))*x-z|) :
    ((range N).image fun i => radixBlock 10 i m beta).card = N := by
  have ordered {i j : ℕ} (ij : i<j) (jN : j<N)
      (same : radixBlock 10 i m beta = radixBlock 10 j m beta) : False := by
    have add : i+(j-i)=j := by omega
    obtain ⟨z,hz⟩ := affine_repeat x beta a b c hc model i (j-i) m (by simpa [add] using same)
    exact (not_lt_of_ge (sep i (j-i) (by omega) (by omega) z)) hz
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  rcases lt_trichotomy i j with h|h|h
  · exact (ordered h (mem_range.mp hj) eq).elim
  · exact h
  · exact (ordered h (mem_range.mp hi) eq.symm).elim

/-- Change in the floor at step n of a rotation with starting phase z. -/
noncomputable def mechanical (theta z : ℝ) (n : ℕ) : ℤ :=
  ⌊z + ((n+1:ℕ):ℝ)*theta⌋ - ⌊z + (n:ℝ)*theta⌋

/-- Counts up to j recover the threshold labels cutting out each rotation
cell, including phases at a half-open endpoint. -/
theorem rotation_prefix_sum (theta z : ℝ) (j : ℕ) :
    ∑ i ∈ range j, mechanical theta z i = ⌊z+(j:ℝ)*theta⌋-⌊z⌋ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih, mechanical]
    omega

theorem same_rotation_cuts (theta z z' : ℝ) (m : ℕ)
    (same : ∀ i<m, mechanical theta z i = mechanical theta z' i)
    (j : ℕ) (within : j≤m) :
    ⌊z+(j:ℝ)*theta⌋-⌊z⌋ = ⌊z'+(j:ℝ)*theta⌋-⌊z'⌋ := by
  rw [← rotation_prefix_sum, ← rotation_prefix_sum]
  exact sum_congr rfl (fun i hi => same i (lt_of_lt_of_le (mem_range.mp hi) within))

theorem two_bit_injective (a b c d : Fin 2) (same : 2*a.val+b.val=2*c.val+d.val) :
    a=c ∧ b=d := by
  have hb := b.isLt
  have hd := d.isLt
  constructor <;> apply Fin.ext <;> omega

end DecimalBlocks.LocalPrefixComplexity
