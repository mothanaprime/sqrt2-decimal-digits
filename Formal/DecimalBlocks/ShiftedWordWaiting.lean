import Mathlib.Tactic

namespace DecimalBlocks.ShiftedWordWaiting

/-- A tag at time `t` reserves `duration tag` places on its center, starting
at `t`. The gap hypothesis only compares the beginnings of actual hits. -/
theorem finite_occupancy {Tag : Type*} [Fintype Tag] {K M A : ℕ}
    (duration : Tag → ℕ) (owner : Fin K → Tag → Fin M)
    (sameTime : ∀ t, Function.Injective (owner t))
    (gap : ∀ t s : Fin K, t.val < s.val → ∀ u v,
      owner t u = owner s v → t.val + duration u ≤ s.val)
    (cap : ∀ u, duration u ≤ A) :
    K * (∑ u, duration u) ≤ M * (K + A) := by
  classical
  let slot : Fin K × (Σ u, Fin (duration u)) → Fin M × Fin (K+A) :=
    fun ⟨t, ⟨u, i⟩⟩ => ⟨owner t u, ⟨t.val+i.val, by
      have ht := t.isLt
      have hi := i.isLt
      have hu := cap u
      omega⟩⟩
  have inj : Function.Injective slot := by
    rintro ⟨t, ⟨u, i⟩⟩ ⟨s, ⟨v, j⟩⟩ eq
    have center : owner t u = owner s v := congrArg Prod.fst eq
    have time : t.val + i.val = s.val + j.val :=
      congrArg (fun x : Fin M × Fin (K+A) => x.2.val) eq
    have starts : t = s := by
      apply Fin.ext
      by_contra ne
      rcases lt_or_gt_of_ne ne with h | h
      · have sep := gap t s h u v center
        have hi := i.isLt
        omega
      · have sep := gap s t h v u center.symm
        have hj := j.isLt
        omega
    subst s
    have tags : u = v := sameTime t center
    subst v
    have offsets : i = j := Fin.ext (by omega)
    subst j
    rfl
  simpa [Fintype.card_sigma] using Fintype.card_le_of_injective slot inj

/-- Eliminate the two end effects of the finite interval by choosing a
window longer than the entire possible loss. -/
theorem remove_boundary {rate M A : ℕ}
    (windows : ∀ K : ℕ, K*rate ≤ M*(K+A)) : rate ≤ M := by
  by_contra denied
  have next : M+1 ≤ rate := by omega
  have test := (Nat.mul_le_mul_left (M*A+1) next).trans (windows (M*A+1))
  nlinarith only [test]

/-- The two half-cylinder centers are distinct at the same time. Each hit
prevents every later hit of that center, of either type, for its waiting time. -/
theorem two_waiting_times {gL gR M : ℕ} (owner : ℕ → Bool → Fin M)
    (different : ∀ t, owner t false ≠ owner t true)
    (gap : ∀ t s : ℕ, t < s → ∀ u v : Bool, owner t u = owner s v →
      t + (if u then gR else gL) ≤ s) : gL+gR ≤ M := by
  apply remove_boundary (A := max gL gR)
  intro K
  have tags (t : Fin K) : Function.Injective (owner t.val) := by
    intro u v same
    cases u <;> cases v
    · rfl
    · exact False.elim (different t.val same)
    · exact False.elim (different t.val same.symm)
    · rfl
  have bound := finite_occupancy (K := K) (M := M) (A := max gL gR)
    (fun u : Bool => if u then gR else gL) (fun t u => owner t.val u)
    tags (fun t s h u v same => gap t.val s.val h u v same)
    (fun u => by cases u <;> simp)
  simpa [Fintype.sum_bool, Nat.add_comm] using bound

end DecimalBlocks.ShiftedWordWaiting
