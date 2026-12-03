import Mathlib.Tactic

namespace DecimalBlocks.ReflectedSevenAlphabet

/-- Ordered choices of two digits for the specified sum in one carry column. -/
def rows (mask target : ℕ) : ℕ :=
  ((List.range 10).filter fun a =>
    a ≤ target && target - a < 10 && mask.testBit a && mask.testBit (target - a)).length

/-- A two-state component supports infinitely many aperiodic paths when it
has two loop labels, or both directions between the states are present.
The 1-to-0 edge has sum 17 and always comes in two distinct orders. -/
def branching (mask : ℕ) : Bool :=
  2 ≤ rows mask 7 || 2 ≤ rows mask 16 || (0 < rows mask 6 && 0 < rows mask 17)

def families : List (List ℕ) :=
  [[0,7], [1,6], [2,5], [3,4], [7,9], [3,8,9],
    [0,6,8,9], [1,5,8,9], [2,4,8,9]]

theorem branching_iff_family :
    ∀ mask : Fin 1024, branching mask.val =
      families.any (fun ds => ds.all mask.val.testBit) := by native_decide

def hitsAll (mask : ℕ) : Bool :=
  families.all (fun ds => ds.any mask.testBit)

def countHitting (size : ℕ) : ℕ :=
  ((List.range 1024).filter fun mask =>
    ((List.range 10).filter mask.testBit).length == size && hitsAll mask).length

theorem minimal_hitting_counts : (List.range 6).map countHitting = [0,0,0,0,0,28] := by
  native_decide

/-- The two successive reflected residue classes give a translation of the
first class. This holds directly in any additive commutative group. -/
theorem two_reflections {G : Type*} [AddCommGroup G] (S U : Set G) (θ ψ : G)
    (toNext : ∀ z ∈ S, θ - z ∈ U) (toFirst : ∀ z ∈ U, ψ - z ∈ S)
    (z : G) (hz : z ∈ S) : z + (ψ - θ) ∈ S := by
  have eq : z + (ψ - θ) = ψ - (θ - z) := by abel
  rw [eq]
  exact toFirst _ (toNext z hz)

/-- Changing the final seven of the length-2v repeating block to eight gives
numerator P = 7(10^(2v)-1)/9+1, coprime to the grid order 10^v+1.
The subtraction-free equality also covers v = 0. -/
theorem perturbed_sevens_grid (v : ℕ) :
    ∃ P : ℕ, 9 * P + 7 = 7 * 10 ^ (2 * v) + 9 ∧ Nat.Coprime P (10 ^ v + 1) := by
  have rep (n : ℕ) : ∃ a : ℕ, 10 ^ n = 9*a + 1 := by
    induction n with
    | zero => exact ⟨0, by decide⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨10*a+1, by rw [pow_succ, ha]; ring⟩
  obtain ⟨a, ha⟩ := rep v
  refine ⟨7*a*(10^v+1)+1, ?_, ?_⟩
  · rw [show 2*v = v+v by omega, pow_add, ha]
    ring
  · apply Nat.Coprime.symm
    rw [Nat.coprime_mul_right_add_right]
    simp

end DecimalBlocks.ReflectedSevenAlphabet
