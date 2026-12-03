import DecimalBlocks.Realization
import DecimalBlocks.ForbiddenCells
import DecimalBlocks.WordValue
import DecimalBlocks.UniformExistence

namespace DecimalBlocks

private theorem enough_windows (B k M : ℕ) (hB : 0<B) (hk : 0<k)
    (budget : 6*k*M ≤ B) : 2*(2*k)*(B*M+M*(M+1)) < B^2 := by
  by_cases hM : M=0
  · subst M; simpa using pow_pos hB 2
  have low : 6*M ≤ 6*k*M := Nat.mul_le_mul_right M (by omega)
  have gap : 2*(M+1) < B := by omega
  have hpos : 0 < 2*k*M := by positivity
  have strict := Nat.mul_lt_mul_of_pos_left gap hpos
  have cap := Nat.mul_le_mul_right B budget
  nlinarith only [strict,cap]

/-- Even for a preassigned word a uniformly small multiplier bound fails.
The witness avoids the word at every sliding position of every listed multiple. -/
theorem exists_avoider_of_cell_count (k v M : ℕ) (hk : 0<k)
    (count : 2*(2*k)*((10^k)*M+M*(M+1)) < (10^k)^2) :
    ∃ x : ℝ, 0<x ∧ x<1 ∧ Irrational x ∧
      ∀ m : ℕ, 0<m → m≤M → ∀ n : ℕ, radixBlock 10 n k ((m:ℝ)*x) ≠ (v:ℤ) := by
  classical
  let cells := forbiddenPrefixCells (10^k) v M
  let bad := forbiddenWords (2*k) cells
  have cap := (card_forbiddenWords_le (2*k) cells).trans (card_forbiddenPrefixCells (10^k) v M)
  have size : 2*(2*k)*bad.card < 10^(2*k) := by
    have he : (10:ℕ)^(2*k) = (10^k)^2 := by rw [mul_comm 2 k,pow_mul]
    rw [he]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (2*(2*k)) cap) count
  letI : NeZero (2*k) := ⟨by omega⟩
  obtain ⟨w,_,allSafe⟩ := Rotations.exists_all_choices_safe bad size
  obtain ⟨choices,x,hpos,hunit,irr,hstream⟩ := Rotations.exists_irrational_realization w
  refine ⟨x,hpos,hunit,irr,fun m hm hM n hit => ?_⟩
  have hw := radixBlock_mem_forbiddenPrefixCells_of_hit x n k v m M hm hM hit
  rw [← wordValue_digits x (le_of_lt hpos),Int.toNat_natCast] at hw
  have forbidden : wordAt (realDigitStream x) (2*k) n ∈ bad := by
    simpa [bad,forbiddenWords,cells] using hw
  rw [hstream] at forbidden
  exact allSafe choices n forbidden

theorem uniform_word_lower (k v M : ℕ) (hk : 0<k) (h : UniformBlockBound 10 k (v:ℤ) M) :
    10^k / (6*k) < M := by
  by_contra! hsmall
  have budget : 6*k*M ≤ 10^k := by
    rw [Nat.mul_comm (6*k) M]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp hsmall
  obtain ⟨x,_,_,irr,avoid⟩ := exists_avoider_of_cell_count k v M hk
    (enough_windows (10^k) k M (by positivity) hk budget)
  obtain ⟨m,hm,hM,occ⟩ := h x irr
  obtain ⟨n,_,hit⟩ := occ 0
  exact avoid m hm hM n hit

end DecimalBlocks
