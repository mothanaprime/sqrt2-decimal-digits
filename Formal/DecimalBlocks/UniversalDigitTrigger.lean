import Mathlib.Tactic

namespace DecimalBlocks.UniversalDigitTrigger

/-- In base D+1 the choice between the old state and its successor is one carry. -/
theorem division_step (D r e : ℕ) (hD : 0 < D) (hr : r < D) (he : e ≤ D) :
    ((D+1)*r+e)/D = if r+e<D then r else r+1 := by
  have eqn : (D+1)*r+e = (r+e)+D*r := by ring
  rw [eqn, Nat.add_mul_div_left _ _ hD]
  split_ifs with h
  · rw [Nat.div_eq_of_lt h, zero_add]
  · have ht : (r+e-D)/D = 0 := Nat.div_eq_of_lt (by omega)
    have hrw : (r+e)/D = 1 := by
      calc
        (r+e)/D = ((r+e-D)+D)/D := by congr 1; omega
        _ = 1 := by rw [Nat.add_div_right _ hD, ht]
    omega

/-- The input either lies below the target's cut at the matching state
or above the cut at its predecessor; equality is precisely the missing output. -/
theorem target_iff (D r e w : ℕ) (hD : 0 < D) (hr : r < D)
    (he : e ≤ D) :
    ((D+1)*r+e)/D = w ↔ (r=w ∧ e<D-w) ∨ (r+1=w ∧ D-w<e) := by
  rw [division_step D r e hD hr he]
  split_ifs <;> omega

/-- A state contributes its own small inputs and its predecessor's large
inputs. Covering every cut is equivalent to one strictly ordered pair. -/
theorem cover_cuts_iff {D : ℕ} (small large : Finset ℕ)
    (hs : ∀ x ∈ small, x ≤ D) (hl : ∀ x ∈ large, x ≤ D) :
    (∀ k ≤ D, (∃ a ∈ small, a < k) ∨ (∃ b ∈ large, k < b)) ↔
      ∃ a ∈ small, ∃ b ∈ large, a < b := by
  constructor
  · intro h
    have hne : small.Nonempty := by
      rcases h D le_rfl with ⟨a,ha,_⟩|⟨b,hb,hb'⟩
      · exact ⟨a,ha⟩
      · exact False.elim ((Nat.not_lt_of_ge (hl b hb)) hb')
    let a := small.min' hne
    have ha : a ∈ small := Finset.min'_mem _ _
    rcases h a (hs a ha) with ⟨t,ht,ht'⟩|⟨b,hb,hab⟩
    · exact False.elim ((Nat.not_lt_of_ge (small.min'_le t ht)) ht')
    · exact ⟨a,ha,b,hb,hab⟩
  · rintro ⟨a,ha,b,hb,hab⟩ k _
    by_cases h : a < k
    · exact Or.inl ⟨a,ha,h⟩
    · exact Or.inr ⟨b,hb,by omega⟩

/-- A descending list of D+1 digits in the base D+1 has no gaps. -/
theorem descending_rigidity (D : ℕ) (e : ℕ → ℤ) (htop : e 0 ≤ (D:ℤ))
    (hbot : 0 ≤ e D) (hstep : ∀ i < D, e (i+1) < e i) :
    ∀ j ≤ D, e j = (D:ℤ)-(j:ℤ) := by
  have span : ∀ k u : ℕ, u+k ≤ D → e (u+k)+(k:ℤ) ≤ e u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro u hk
      have ha := ih u (by omega)
      have hb := hstep (u+k) (by omega)
      push_cast
      rw [Nat.add_succ]
      linarith
  intro j hj
  have h₁ := span j 0 (by omega)
  have h₂ := span (D-j) j (by omega)
  rw [Nat.add_sub_of_le hj, Nat.cast_sub hj] at h₂
  simp only [Nat.zero_add] at h₁
  linarith

end DecimalBlocks.UniversalDigitTrigger
