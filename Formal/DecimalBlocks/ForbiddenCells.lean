import DecimalBlocks.RealDigits
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DecimalBlocks

/-- Enclose the scaled hit interval numbered j by integer cell indices. -/
def oneHitPrefixCells (B v m j : ℕ) : Finset ℕ :=
  let P := B * (j*B+v)
  Finset.Icc (P/m) ((P+B)/m)

def multiplierPrefixCells (B v m : ℕ) : Finset ℕ :=
  (Finset.range m).biUnion (oneHitPrefixCells B v m)

/-- A finite overestimate of the unsafe prefix values for multipliers 1,...,M. -/
def forbiddenPrefixCells (B v : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | M+1 => forbiddenPrefixCells B v M ∪ multiplierPrefixCells B v (M+1)

theorem card_oneHitPrefixCells (B v m j : ℕ) (hm : 0 < m) :
    (oneHitPrefixCells B v m j).card ≤ B/m+2 := by
  let P := B*(j*B+v)
  change (Finset.Icc (P/m) ((P+B)/m)).card ≤ B/m+2
  rw [Nat.card_Icc, Nat.add_div hm]
  generalize P/m = a
  generalize B/m = b
  split <;> omega

theorem card_multiplierPrefixCells (B v m : ℕ) (hm : 0 < m) :
    (multiplierPrefixCells B v m).card ≤ B+2*m := by
  have h := Finset.card_biUnion_le_card_mul (Finset.range m) (oneHitPrefixCells B v m)
    (B/m+2) (fun j _ => card_oneHitPrefixCells B v m j hm)
  simp only [Finset.card_range] at h
  exact h.trans (by nlinarith only [Nat.div_mul_le_self B m])

theorem card_forbiddenPrefixCells (B v M : ℕ) :
    (forbiddenPrefixCells B v M).card ≤ B*M+M*(M+1) := by
  induction M with
  | zero => simp [forbiddenPrefixCells]
  | succ M ih =>
    apply (Finset.card_union_le _ _).trans
    have hm := card_multiplierPrefixCells B v (M+1) (by omega)
    nlinarith only [ih,hm]

theorem mem_forbiddenPrefixCells {B v m M c : ℕ} (hm : 0 < m) (hM : m ≤ M)
    (hc : c ∈ multiplierPrefixCells B v m) : c ∈ forbiddenPrefixCells B v M := by
  induction M with
  | zero => omega
  | succ M ih =>
    apply Finset.mem_union.mpr
    by_cases he : m = M+1
    · exact Or.inr (he ▸ hc)
    · exact Or.inl (ih (by omega))

/-- Every actual hit belongs to an interval counted above, including finite decimals
at left endpoints. Here B is the number of k-digit words, and B² the fine mesh. -/
theorem prefixCell_mem_of_hit {B v m M : ℕ} (hB : 0 < B) (hm : 0 < m) (hM : m ≤ M)
    {y : ℝ} (hy : y ∈ Set.Ico 0 1)
    (hit : (v : ℝ)/B ≤ Int.fract ((m : ℝ)*y) ∧
      Int.fract ((m : ℝ)*y) < ((v : ℝ)+1)/B) :
    ⌊(B : ℝ)^2*y⌋₊ ∈ forbiddenPrefixCells B v M := by
  let j := ⌊(m : ℝ)*y⌋₊
  let c := ⌊(B : ℝ)^2*y⌋₊
  let P := B*(j*B+v)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hmy : 0 ≤ (m : ℝ)*y := mul_nonneg hm'.le hy.1
  have hj : j < m := (Nat.floor_lt hmy).2 (by simpa using mul_lt_mul_of_pos_left hy.2 hm')
  have hj' : Int.fract ((m : ℝ)*y) = (m : ℝ)*y - (j : ℝ) := by
    rw [Int.fract, ← Int.natCast_floor_eq_floor hmy]
    rfl
  rw [hj', div_le_iff₀ hB', lt_div_iff₀ hB'] at hit
  have hlow := mul_le_mul_of_nonneg_left hit.1 hB'.le
  have hhigh := mul_lt_mul_of_pos_left hit.2 hB'
  have hcy : (c : ℝ) ≤ (B : ℝ)^2*y := Nat.floor_le (mul_nonneg (sq_nonneg _) hy.1)
  have hyc : (B : ℝ)^2*y < (c : ℝ)+1 := Nat.lt_floor_add_one _
  have hP : (P : ℝ) = (B : ℝ)*((j : ℝ)*B+v) := by dsimp [P]; push_cast; rfl
  have loR : (P : ℝ) < (↑(c+1 : ℕ) : ℝ) * m := by
    rw [hP, Nat.cast_add_one]; nlinarith only [hlow,mul_lt_mul_of_pos_left hyc hm']
  have hiR : (c : ℝ)*m ≤ (↑(P+B : ℕ) : ℝ) := by
    rw [Nat.cast_add,hP]; nlinarith only [hhigh,mul_le_mul_of_nonneg_left hcy hm'.le]
  have lo : P < (c+1)*m := by exact_mod_cast loR
  have hi : c*m ≤ P+B := by exact_mod_cast hiR
  apply mem_forbiddenPrefixCells hm hM
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_range.mpr hj, Finset.mem_Icc.mpr ⟨?_,?_⟩⟩
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr lo)
  · exact (Nat.le_div_iff_mul_le hm).mpr hi

/-- A k-digit hit in mx forces the aligned 2k-digit prefix of x into the finite set. -/
theorem radixBlock_mem_forbiddenPrefixCells_of_hit (x : ℝ) (n k v m M : ℕ)
    (hm : 0 < m) (hM : m ≤ M) (hit : radixBlock 10 n k ((m : ℝ)*x) = (v : ℤ)) :
    (radixBlock 10 n (2*k) x).toNat ∈ forbiddenPrefixCells (10^k) v M := by
  let y := Int.fract ((10 : ℝ)^n * x)
  have hy : y ∈ Set.Ico 0 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have h := (radixBlock_mul_eq_iff_tail 10 n k (by decide) (m : ℤ) (v : ℤ) x).mp
    (by exact_mod_cast hit)
  have hc := prefixCell_mem_of_hit (B := 10^k) (v := v) (by positivity) hm hM hy (by
    simpa [y] using h)
  have he : (10 : ℝ)^(2*k) = ((10^k : ℕ) : ℝ)^2 := by
    push_cast; rw [mul_comm 2 k, pow_mul]
  rw [radixBlock_eq_floor_fract]
  simp only [Nat.cast_ofNat]
  rw [he]
  exact hc

end DecimalBlocks
