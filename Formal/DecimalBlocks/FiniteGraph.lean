import Std

namespace DecimalBlocks

/-- One cutoff works for finitely many eventual assertions. -/
private theorem uniformCutoff {m : Nat} (P : Fin m → Nat → Prop)
    (h : ∀ i, ∃ N, ∀ t, N ≤ t → P i t) :
    ∃ N, ∀ i t, N ≤ t → P i t := by
  induction m with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨L, hh⟩ := ih (fun i => P i.castSucc) (fun i => h i.castSucc)
    obtain ⟨K, hk⟩ := h (Fin.last m)
    refine ⟨max L K, ?_⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · intro t ht
      exact hk t (Nat.le_trans (Nat.le_max_right ..) ht)
    · intro j t ht
      exact hh j t (Nat.le_trans (Nat.le_max_left ..) ht)

/-- Every state visited after one cutoff is visited again arbitrarily late. -/
private theorem recurrentTail {m : Nat} (state : Nat → Fin m) :
    ∃ N, ∀ n, N ≤ n → ∀ t, ∃ j, t ≤ j ∧ state j = state n := by
  let recurs := fun v : Fin m => ∀ t, ∃ j, t ≤ j ∧ state j = v
  have separate (v : Fin m) : ∃ N, ∀ n, N ≤ n → state n = v → recurs v := by
    by_cases hv : recurs v
    · exact ⟨0, fun _ _ _ => hv⟩
    · obtain ⟨N, hN⟩ := Classical.not_forall.mp hv
      exact ⟨N, fun n hn hn' => False.elim (hN ⟨n, hn, hn'⟩)⟩
  obtain ⟨N, hN⟩ := uniformCutoff (fun v n => state n = v → recurs v) separate
  exact ⟨N, fun n hn => hN (state n) n hn rfl⟩

/-- A finite labeled graph whose returnable outgoing edges are unique has
eventually periodic states and labels along every infinite path. A reflexive
relation closed under adjoining an edge suffices as the reachability certificate. -/
theorem eventuallyPeriodicOfReturnCertificate {m : Nat} {Label : Type}
    (E : Fin m → Label → Fin m → Prop) (R : Fin m → Fin m → Prop)
    (self : ∀ v, R v v)
    (extend : ∀ {u v w a}, R u v → E v a w → R u w)
    (unique : ∀ {u a v b w}, E u a v → E u b w → R v u → R w u →
      v = w ∧ a = b)
    (state : Nat → Fin m) (digit : Nat → Label)
    (path : ∀ n, E (state n) (digit n) (state (n+1))) :
    ∃ N p, 0 < p ∧ ∀ n, N ≤ n →
      state (n+p) = state n ∧ digit (n+p) = digit n := by
  have follows (s k : Nat) : R (state s) (state (s+k)) := by
    induction k with
    | zero => exact self (state s)
    | succ k ih => exact extend ih (path (s+k))
  have forward (s t : Nat) (hst : s ≤ t) : R (state s) (state t) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
    exact follows s k
  obtain ⟨N, recurs⟩ := recurrentTail state
  have nextPair {n j : Nat} (hn : N ≤ n) (eq : state j = state n) :
      state (j+1) = state (n+1) ∧ digit j = digit n := by
    have back (t : Nat) : R (state t) (state n) := by
      obtain ⟨s, hs, heq⟩ := recurs n hn t
      exact heq ▸ forward t s hs
    have ej := path j
    rw [eq] at ej
    exact unique ej (path n) (back (j+1)) (back (n+1))
  obtain ⟨j, hj, hjN⟩ := recurs N (Nat.le_refl _) (N+1)
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (show N ≤ j by omega)
  have same (k : Nat) : state (N+k+p) = state (N+k) := by
    induction k with
    | zero => simpa [hp] using hjN
    | succ k ih =>
      have step := (nextPair (n := N+k) (j := N+k+p) (by omega) ih).1
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step
  refine ⟨N, p, by omega, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨same k, (nextPair (by omega) (same k)).2⟩

/-- Exact reflexive, transitive reachability in a labeled graph. -/
inductive LabeledReach {Vertex Label : Type} (E : Vertex → Label → Vertex → Prop)
    (source : Vertex) : Vertex → Prop where
  | refl : LabeledReach E source source
  | step {v w a} : LabeledReach E source v → E v a w → LabeledReach E source w

/-- The SCC version: an edge belongs to its source's strongly connected component
exactly when its target can return to its source. -/
theorem eventuallyPeriodicOfNonbranchingComponents {m : Nat} {Label : Type}
    (E : Fin m → Label → Fin m → Prop)
    (unique : ∀ {u a v b w}, E u a v → E u b w →
      LabeledReach E v u → LabeledReach E w u → v = w ∧ a = b)
    (state : Nat → Fin m) (digit : Nat → Label)
    (path : ∀ n, E (state n) (digit n) (state (n+1))) :
    ∃ N p, 0 < p ∧ ∀ n, N ≤ n →
      state (n+p) = state n ∧ digit (n+p) = digit n :=
  eventuallyPeriodicOfReturnCertificate E (LabeledReach E)
    (fun _ => .refl) (fun h e => .step h e) unique state digit path

end DecimalBlocks
