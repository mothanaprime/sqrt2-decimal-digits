import DecimalBlocks.RepeatedNines

namespace DecimalBlocks.PowerMultipliers

/-- A nested family of closed invariant sets stabilizes once its intersection
has a forward-isolating open neighborhood. This is the compactness step that
makes the exponent bound independent of the irrational point. -/
theorem finite_strip_of_isolation {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X → X) (A : ℕ → Set X) (closed : ∀ k, IsClosed (A k))
    (decr : Antitone A) (inv : ∀ k, Set.MapsTo T (A k) (A k))
    (V : Set X) (hV : IsOpen V) (incl : (⋂ k, A k) ⊆ V)
    (isolate : ∀ x, (∀ n : ℕ, T^[n] x ∈ V) → x ∈ ⋂ k, A k) :
    ∃ K, A K = ⋂ k, A k := by
  have disj : Vᶜ ∩ (⋂ k, A k) = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    exact hx.1 (incl hx.2)
  obtain ⟨K,hK⟩ := hV.isClosed_compl.isCompact.elim_directed_family_closed
    A closed disj (fun i j => ⟨max i j,decr (le_max_left ..),decr (le_max_right ..)⟩)
  have near : A K ⊆ V := by
    intro x hx
    by_contra hn
    exact (Set.eq_empty_iff_forall_not_mem.mp hK) x ⟨hn,hx⟩
  refine ⟨K, Set.Subset.antisymm ?_ (Set.iInter_subset _ _)⟩
  intro x hx
  exact isolate x (fun n => near ((inv K).iterate n hx))

private def chunk : ℕ := 13013 * 5^9

private theorem chunk_digits (k : Fin 26) (j : Fin 18) :
    (2^k.val * chunk / 10^j.val) % 10 ≠ 7 := by
  have h : ∀ k : Fin 26, ∀ j : Fin 18,
      (2^k.val * chunk / 10^j.val) % 10 ≠ 7 := by decide +kernel
  exact h k j

/-- A single positive irrational whose first 26 dyadic multiples have no
decimal seven at any fractional position. -/
theorem irrational_avoids_first_26 :
    ∃ x : ℝ, 0 < x ∧ Irrational x ∧ ∀ k : Fin 26, ∀ n : ℕ,
      decimalDigit ((2:ℝ)^k.val * x) n ≠ 7 := by
  let x := (chunk:ℝ) * squareTail (10^18) 0
  have hb : 3 ≤ 10^18 := by decide
  have hp : 0 < chunk := by decide
  refine ⟨x, mul_pos (by exact_mod_cast hp) (squareTail_pos _ _ hb),
    (squareTail_irrational _ hb).natCast_mul hp.ne', ?_⟩
  intro k n
  let t := 2^k.val * chunk
  have ht : t < 10^18 - 1 := by
    have bounds : ∀ i : Fin 26, 2^i.val * chunk < 10^18-1 := by decide +kernel
    exact bounds k
  let s := n/18
  let j := 17 - n%18
  have hj : j < 18 := by dsimp [j]; omega
  have idx : n+1+j = 18*(s+1) := by dsimp [j,s]; omega
  have realEq : (2:ℝ)^k.val * x = (t:ℝ) * squareTail (10^18) 0 := by
    dsimp [x,t]; push_cast; ring
  rw [realEq]
  obtain ⟨q,blockEq⟩ := squareBlock_prefix 18 t s hb ht
  unfold decimalDigit
  rw [←decimalPrefix_dropPlaces _ (n+1) j,idx,blockEq]
  have split : (10:ℕ)^18 = 10^j*(10*10^(17-j)) := by
    rw [←pow_succ',←pow_add]
    congr 1; omega
  rw [split, Nat.mul_assoc, Nat.mul_add_div (by positivity : 0<(10:ℕ)^j)]
  rw [Nat.mul_assoc, Nat.mul_add_mod_self_left]
  have bit : LowerReal.squareBit s = 0 ∨ LowerReal.squareBit s = 1 := by
    classical
    unfold LowerReal.squareBit
    split <;> simp
  rcases bit with h|h
  · simp [h]
  · simpa [h,t] using chunk_digits k ⟨j,hj⟩

end DecimalBlocks.PowerMultipliers
