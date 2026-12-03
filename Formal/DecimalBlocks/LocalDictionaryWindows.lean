import DecimalBlocks.WeakDigitArithmetic

namespace DecimalBlocks.LocalDictionaryWindows

open Finset WeakDigitArithmetic

private theorem prefix_word {α : Type*} (x : ℕ → α) {j k : ℕ} (hj : j ≤ k) (i : ℕ) :
    (word x i k).take j = word x i j := by
  induction j generalizing i k with
  | zero => simp [word]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => simp [word, ih (Nat.le_of_succ_le_succ hj)]

/-- A clean interval of length m+2k contains two equal m-windows whose
starting points are at distance at most k. -/
theorem short_repeat {α : Type*} [DecidableEq α] (x : ℕ → α) (S : Finset (List α))
    {k m : ℕ} (small : S.card ≤ k)
    (clean : ∀ i ≤ m+k, word x i k ∈ S) :
    ∃ u v, u < v ∧ v ≤ k ∧ ∀ t < m, x (u+t) = x (v+t) := by
  obtain ⟨j, hj, uniq⟩ := deterministic_prefix S k ⟨_, clean 0 (by omega)⟩ small
  let state := fun n => word x n j
  let P := S.image (List.take j)
  have advance (a b : ℕ) (ha : a ≤ m+k) (hb : b ≤ m+k) (eq : state a = state b) :
      x a = x b ∧ state (a+1) = state (b+1) := by
    have h := uniq _ (clean a ha) _ (clean b hb)
    simp only [prefix_word x (Nat.le_of_lt hj), prefix_word x (Nat.succ_le_of_lt hj)] at h
    exact List.cons.inj (h eq)
  have inside (i : ℕ) (hi : i ∈ range (k+1)) : state i ∈ P := by
    have := mem_range.mp hi
    exact mem_image.mpr ⟨_, clean i (by omega), prefix_word x (Nat.le_of_lt hj) _⟩
  obtain ⟨a, ha, b, hb, ne, same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (k+1)) (t := P) (f := state)
    (by rw [card_range]; exact Nat.lt_succ_of_le (card_image_le.trans small)) inside
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have ordered : ∃ u v, u < v ∧ v ≤ k ∧ state u = state v := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨a,b,h,by omega,same⟩
    · exact ⟨b,a,h,by omega,same.symm⟩
  obtain ⟨u,v,uv,vk,huv⟩ := ordered
  have sync (t : ℕ) (ht : t ≤ m) : state (u+t) = state (v+t) := by
    induction t with
    | zero => simpa using huv
    | succ t ih => exact (advance (u+t) (v+t) (by omega) (by omega) (ih (by omega))).2
  exact ⟨u,v,uv,vk,fun t ht => (advance _ _ (by omega) (by omega) (sync t ht.le)).1⟩

/-- One outside word in each disjoint chunk gives distinct actual starts. -/
theorem disjoint_witnesses (bad : Finset ℕ) {B J : ℕ}
    (hit : ∀ j < J, ∃ t ∈ bad, j*B ≤ t ∧ t < (j+1)*B) : J ≤ bad.card := by
  classical
  choose loc mem lo hi using hit
  let f : Fin J → ℕ := fun j => loc j.val j.isLt
  have inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have sep (a b : Fin J) (hab : a.val < b.val) : f a < f b :=
      (hi a.val a.isLt).trans_le ((Nat.mul_le_mul_right B hab).trans (lo b.val b.isLt))
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact False.elim ((sep i j h).ne hij)
    · exact h
    · exact False.elim ((sep j i h).ne hij.symm)
  have sub : Finset.univ.image f ⊆ bad := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact mem j.val j.isLt
  simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card sub

/-- A fixed choice of weights: first correct the two archimedean exponents,
then add the two finite-place contributions. -/
theorem fixed_weight_bound {i L g y : ℝ} (depth : y*i ≤ L) (size : g ≤ y*i/4) :
    max (g-L+(1+y)*i/2) (g+i-(1+y)*i/2) - i/2 ≤ -(y*i)/4 := by
  rw [max_eq_right (by linarith only [depth] : g-L+(1+y)*i/2 ≤ g+i-(1+y)*i/2)]
  linarith only [size]

end DecimalBlocks.LocalDictionaryWindows
