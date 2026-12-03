import DecimalBlocks.RatioWitness
import DecimalBlocks.TwoPulseCriterion

namespace DecimalBlocks.RatioWitness
open Finset Filter
noncomputable section

private theorem value_as_remainder (y : ℝ) (hy : 0≤y) (n L : ℕ) :
    wordValue (wordAt (realDigitStream y) L n) = decimalPrefix y (n+L)%10^L := by
  have h := wordValue_digits y hy n L
  rw [radixBlock_eq_prefix_mod 10 n L (by decide) y hy] at h
  change ((wordValue (wordAt (realDigitStream y) L n):ℕ):ℤ)=((decimalPrefix y (n+L)%10^L:ℕ):ℤ) at h
  exact_mod_cast h

theorem mul_block_after_zeros (y : ℝ) (hy : 0≤y) (c n L t : ℕ)
    (hc : c<10^L) (prod : c*t<10^L)
    (head : wordValue (wordAt (realDigitStream y) L n)=t)
    (tail : ∀ i : ℕ, n+L ≤ i → i < n+L+L → decimalDigit y i=0) :
    wordValue (wordAt (realDigitStream ((c:ℝ)*y)) L n)=c*t := by
  rw [value_as_remainder _ (by positivity) n L,
    SparseCopies.prefix_mul_of_zeros y hy c (n+L) L hc tail]
  rw [value_as_remainder y hy n L] at head
  rw [←Nat.mul_mod_mod,head,Nat.mod_eq_of_lt prod]

theorem seven_in_word (L v : ℕ) (w : Fin L → Fin 10) (val : wordValue w=v)
    (hit : ¬SevenFree v) : ∃ i : Fin L, w i=7 := by
  obtain ⟨j,dig⟩ : ∃ j : ℕ, v/10^j%10=7 := by simpa [SevenFree] using hit
  have small : v<10^L := val ▸ wordValue_lt_ten_pow w
  have hj : j<L := by
    by_contra! rev
    have := Nat.pow_le_pow_right (by decide : 0<10) rev
    rw [Nat.div_eq_of_lt (small.trans_le this)] at dig
    contradiction
  let i : Fin L := ⟨L-1-j,by omega⟩
  have id : L-1-i.val=j := by dsimp [i]; omega
  have eq := wordValue_digit w i
  rw [val,id,dig] at eq
  exact ⟨i,Fin.ext eq.symm⟩

/-- A seven-free decimal block that forces a seven somewhere in the first half of the
corresponding product block, independent of all surrounding digits. -/
theorem exists_forcing_word (c : ℕ) (hc : 0<c) (nonshift : ∀ a : ℕ, c≠10^a) :
    ∃ (K : ℕ) (w : Fin K → Fin 10), 0<K ∧ (∀ i, w i≠7) ∧
      ∀ (y : ℝ), 0≤y → ∀ n, wordAt (realDigitStream y) K n=w →
        ∃ j<K, decimalDigit ((c:ℝ)*y) (n+j)=7 := by
  obtain ⟨t,free,hit⟩ := exists_witness c hc nonshift
  obtain ⟨L,hu⟩ := pow_unbounded_of_one_lt (max (max c t) (c*t)) (by decide : (1:ℕ)<10)
  have hb : c<10^L ∧ t<10^L ∧ c*t<10^L := by omega
  have pos : 0<L := by by_contra! h; simp [show L=0 by omega] at hb; omega
  let v := TwoMarkers.suffixWord L t
  have val : wordValue v=t := by simp only [v,TwoMarkers.suffixWord_value,Nat.mod_eq_of_lt hb.2.1]
  let w := Fin.append v (fun _ : Fin L => (0:Fin 10))
  refine ⟨L+L,w,by omega,?_,?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · change Fin.append v _ (Fin.castAdd L i)≠7
      rw [Fin.append_left]
      intro fail
      have h := wordValue_digit v i
      rw [val,fail] at h
      exact free _ h
    · change Fin.append v _ (Fin.natAdd L i) ≠ 7
      rw [Fin.append_right]
      decide
  · intro y hy n h
    have front : wordAt (realDigitStream y) L n=v := by
      funext i
      have z := congrFun h (Fin.castAdd L i)
      change _ = Fin.append v _ (Fin.castAdd L i) at z
      rw [Fin.append_left] at z
      exact z
    have zeros (s : ℕ) (lo : n+L≤s) (hi : s<n+L+L) : decimalDigit y s=0 := by
      let i : Fin L := ⟨s-(n+L),by omega⟩
      have z := congrFun h (Fin.natAdd L i)
      change _ = Fin.append v _ (Fin.natAdd L i) at z
      rw [Fin.append_right] at z
      have h' := congrArg Fin.val z
      have idx : n+(L+i.val)=s := by dsimp [i]; omega
      change decimalDigit y (n+(L+i.val))=0 at h'
      rwa [idx] at h'
    obtain ⟨i,seven⟩ := seven_in_word L (c*t) _
      (mul_block_after_zeros y hy c n L t hb.1 hb.2.2 (front ▸ val) zeros) hit
    exact ⟨i.val,by have := i.isLt; omega,congrArg Fin.val seven⟩

end
end DecimalBlocks.RatioWitness
