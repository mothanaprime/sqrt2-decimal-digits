import DecimalBlocks.ExceptionalWindows

namespace DecimalBlocks
noncomputable section

/-- A core u surrounded by k copies of c on both sides and zeros elsewhere.
The first core digit has integer index zero. -/
def guardedDigit {r : ℕ} (u : Fin r → Fin 10) (c : Fin 10) (k : ℕ) (i : ℤ) : Fin 10 :=
  if h : 0 ≤ i ∧ i < (r:ℤ) then u ⟨i.toNat,by omega⟩
  else if -(k:ℤ) ≤ i ∧ i < (r:ℤ)+k then c else 0

/-- Every window in the zero-padded guarded block avoids the target, including
windows crossing either boundary. -/
theorem guarded_avoids {r k : ℕ} (hk : 0 < k) (w : Fin k → Fin 10)
    (nonzero : ∃ j, w j ≠ 0) (c : Fin 10)
    (first : w ⟨0,hk⟩ ≠ c) (last : w ⟨k-1,by omega⟩ ≠ c)
    (u : Fin r → Fin 10) (clean : u ∈ avoidingWords r k w) (s : ℤ) :
    (fun j : Fin k => guardedDigit u c k (s+j.val)) ≠ w := by
  classical
  intro eq
  let e := s+(k:ℤ)-1
  have startEq : guardedDigit u c k s=w ⟨0,hk⟩ := by
    simpa using congrFun eq ⟨0,hk⟩
  have endEq : guardedDigit u c k e=w ⟨k-1,by omega⟩ := by
    have endPos : s+((k-1:ℕ):ℤ)=e := by dsimp [e]; omega
    simpa only [endPos] using congrFun eq ⟨k-1,by omega⟩
  have guard (i : ℤ) (ht : -(k:ℤ) ≤ i ∧ i < (r:ℤ)+k)
      (outside : ¬(0 ≤ i ∧ i < (r:ℤ))) : guardedDigit u c k i = c := by
    simp [guardedDigit,outside,ht]
  have within : s ≤ e := by dsimp [e]; omega
  by_cases disj : e < -(k:ℤ) ∨ (r:ℤ)+k ≤ s
  · obtain ⟨j,hj⟩ := nonzero
    have jlt := j.isLt
    have hout : ¬(0 ≤ s+j.val ∧ s+j.val < (r:ℤ)) := by dsimp [e] at disj; omega
    have hguard : ¬(-(k:ℤ) ≤ s+j.val ∧ s+j.val < (r:ℤ)+k) := by dsimp [e] at disj; omega
    exact hj ((congrFun eq j).symm.trans (by simp [guardedDigit,hout,hguard]))
  by_cases left : s < 0
  · by_cases before : s < -(k:ℤ)
    · exact last (endEq.symm.trans (guard e (by dsimp [e] at *; omega) (by dsimp [e]; omega)))
    · exact first (startEq.symm.trans (guard s (by omega) (by omega)))
  by_cases right : (r:ℤ) ≤ e
  · by_cases afterCore : (r:ℤ) ≤ s
    · exact first (startEq.symm.trans (guard s (by omega) (by omega)))
    · exact last (endEq.symm.trans (guard e (by dsimp [e] at *; omega) (by omega)))
  have room : s.toNat+k ≤ r := by dsimp [e] at right; omega
  have hclean := (Finset.mem_filter.mp clean).2 s.toNat room
  apply hclean
  funext j
  have bound := j.isLt
  have inside : 0 ≤ s+j.val ∧ s+j.val < (r:ℤ) := by dsimp [e] at right; omega
  have coord : s.toNat+j.val=(s+j.val).toNat := by omega
  simpa [guardedDigit,inside,coord] using congrFun eq j

/-- Guarding preserves the exact number of distinct finite cores. -/
theorem card_guarded_words {r k : ℕ} (c : Fin 10) (S : Finset (Fin r → Fin 10)) :
    (S.image (fun u (j : Fin (r+2*k)) => guardedDigit u c k ((j.val:ℤ)-k))).card = S.card := by
  classical
  apply Finset.card_image_of_injective
  intro u v h
  funext i
  have bound := i.isLt
  let j : Fin (r+2*k) := ⟨k+i.val,by omega⟩
  have atCore : ((j.val:ℤ)-k)=(i.val:ℤ) := by dsimp [j]; omega
  have inside : 0 ≤ (i.val:ℤ) ∧ (i.val:ℤ) < r := by omega
  simpa [atCore,guardedDigit,inside] using congrFun h j

end
end DecimalBlocks
