import Mathlib.Tactic

namespace DecimalBlocks.BinaryPowerWindows

/-- The Thue–Morse substitution, iterated on a finite binary word. -/
def expand : ℕ → List Bool → List Bool
  | 0, w => w
  | j+1, w => expand j (w.flatMap fun a => [a, !a])

theorem expand_append (j : ℕ) (u v : List Bool) :
    expand j (u ++ v) = expand j u ++ expand j v := by
  induction j generalizing u v with
  | zero => rfl
  | succ j ih => simp [expand, ih]

theorem expand_length (j : ℕ) (w : List Bool) :
    (expand j w).length = 2^j * w.length := by
  have double (v : List Bool) : (v.flatMap fun a => [a, !a]).length = 2 * v.length := by
    induction v with
    | nil => simp
    | cons a xs ih => simp [ih]; omega
  induction j generalizing w with
  | zero => simp [expand]
  | succ j ih => simp [expand, ih, double, pow_succ, Nat.mul_assoc]

/-- A single-step boundary bound suffices to control both boundaries after j steps. -/
theorem peel (G : List Bool → Prop)
    (step : ∀ w, G w → ∃ u y v : List Bool,
      G y ∧ w = u ++ expand 1 y ++ v ∧ u.length ≤ 2 ∧ v.length ≤ 2)
    (w : List Bool) (hw : G w) (j : ℕ) :
    ∃ u y v : List Bool, G y ∧ w = u ++ expand j y ++ v ∧
      u.length + 2 ≤ 2 * 2^j ∧ v.length + 2 ≤ 2 * 2^j := by
  induction j with
  | zero => exact ⟨[], w, [], hw, by simp [expand], by simp, by simp⟩
  | succ j ih =>
    obtain ⟨u, y, v, hy, he, hu, hv⟩ := ih
    obtain ⟨a, z, b, hz, hd, ha, hb⟩ := step y hy
    refine ⟨u ++ expand j a, z, expand j b ++ v, hz, ?_, ?_, ?_⟩
    · rw [he, hd]
      simp [expand_append, List.append_assoc, expand]
    · have := Nat.mul_le_mul_left (2^j) ha
      simp only [List.length_append, expand_length, pow_succ]
      omega
    · have := Nat.mul_le_mul_left (2^j) hb
      simp only [List.length_append, expand_length, pow_succ]
      omega

private theorem expand_cons (j : ℕ) (a : Bool) (w : List Bool) :
    expand j (a :: w) = expand j [a] ++ expand j w :=
  expand_append j [a] w

/-- A long word admitting the Karhumäki–Shallit one-step decomposition contains
two disjoint identical blocks of length 2^j. The literature input is explicit. -/
theorem disjoint_repeat (G : List Bool → Prop)
    (step : ∀ w, G w → ∃ u y v : List Bool,
      G y ∧ w = u ++ expand 1 y ++ v ∧ u.length ≤ 2 ∧ v.length ≤ 2)
    (w : List Bool) (hw : G w) (j : ℕ) (long : 7 * 2^j ≤ w.length) :
    ∃ p block gap t : List Bool, block.length = 2^j ∧
      w = p ++ block ++ gap ++ block ++ t := by
  obtain ⟨u, y, v, _, eq, hu, hv⟩ := peel G step w hw j
  have hy : 3 ≤ y.length := by
    by_contra! small
    have hy2 := Nat.mul_le_mul_left (2^j) (show y.length ≤ 2 by omega)
    rw [eq] at long
    simp only [List.length_append, expand_length] at long
    omega
  obtain _ | ⟨a, y⟩ := y
  · simp at hy
  obtain _ | ⟨b, y⟩ := y
  · simp at hy
  obtain _ | ⟨c, y⟩ := y
  · simp at hy
  rw [expand_cons j a (b :: c :: y), expand_cons j b (c :: y), expand_cons j c y] at eq
  by_cases e : a = b
  · subst b
    exact ⟨u, expand j [a], [], expand j [c] ++ expand j y ++ v,
      by simp [expand_length], by simpa only [List.nil_append, List.append_assoc] using eq⟩
  by_cases f : a = c
  · subst c
    exact ⟨u, expand j [a], expand j [b], expand j y ++ v,
      by simp [expand_length], by simpa only [List.append_assoc] using eq⟩
  have bc : b = c := by cases a <;> cases b <;> cases c <;> simp_all
  subst c
  exact ⟨u ++ expand j [a], expand j [b], [], expand j y ++ v,
    by simp [expand_length], by simpa only [List.nil_append, List.append_assoc] using eq⟩

end DecimalBlocks.BinaryPowerWindows
