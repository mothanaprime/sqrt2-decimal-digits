import Mathlib.Tactic

namespace DecimalBlocks.PeriodicColourBases

/-- Two disjoint sets of residues in Z/11; each alone covers every sum. -/
def red (v : Fin 11) : Bool := [1, 2, 3, 4, 8].contains v.val
def blue (v : Fin 11) : Bool := [5, 6, 7, 9, 10].contains v.val

theorem mod_eleven :
    (∀ v, ¬ (red v = true ∧ blue v = true)) ∧
    (∀ z : Fin 11, ∃ u v : Fin 11, red u = true ∧ red v = true ∧ u + v = z) ∧
    (∀ z : Fin 11, ∃ u v : Fin 11, blue u = true ∧ blue v = true ∧ u + v = z) := by
  decide

/-- A pair of eligible residue classes gives one strict representation per full block
    in the lower half of the interval.  Here r is the first positive representative. -/
theorem many_pairs {M r s t : ℕ} (hM : 0 < M) (hr : 0 < r) (hrM : r ≤ M)
    (hsize : 2 * (M*t) < s) (good : ℕ → Prop)
    (hleft : ∀ i, 0 < i → i % M = r % M → good i)
    (hright : ∀ i, 0 < i → i % M = r % M → i < s → good (s-i)) :
    ∃ f : Fin t → ℕ, Function.Injective f ∧
      ∀ j, 0 < f j ∧ f j < s - f j ∧ good (f j) ∧ good (s-f j) := by
  refine ⟨fun j => r + M*j.val, ?_, ?_⟩
  · intro a b h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel h)
  · intro j
    dsimp only
    have hle : r + M*j.val ≤ M*t := calc
      r + M*j.val ≤ M*(j.val+1) := by rw [Nat.mul_succ]; omega
      _ ≤ M*t := Nat.mul_le_mul_left _ j.isLt
    have hp : 0 < r + M*j.val := by omega
    have he : (r + M*j.val) % M = r % M := by simp
    exact ⟨hp, by omega, hleft _ hp he, hright _ hp he (by omega)⟩

end DecimalBlocks.PeriodicColourBases
