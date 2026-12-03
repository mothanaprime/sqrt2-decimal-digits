import DecimalBlocks.AvoidanceMassRecurrence
import Mathlib.Tactic

namespace DecimalBlocks.ShortWindowAvoidance

open DecimalBlocks.AvoidanceMassRecurrence.Weighted

/-- In the recurrent component, state 1 announces that the next digit is 2. -/
theorem core_edges (i j : Fin 17)
    (hi : i = 0 ∨ i = 1 ∨ i = 4) (hj : j = 0 ∨ j = 1 ∨ j = 4) :
    (i ∈ pred j ↔ ((i = 0 ∨ i = 4) ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ j = 4)) ∧
    (i ∈ pred j → (mark i = true ↔ j = 4)) := by
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide

/-- If both adjacent marked phases are close to integers, their difference is close too. -/
theorem adjacent_difference {x t ε : ℝ} {m n : ℤ}
    (hu : |10*x+t-m| ≤ ε) (hv : |x+t-n| ≤ ε) :
    |9*x-((m-n : ℤ) : ℝ)| ≤ 2*ε := by
  rw [abs_le] at hu hv ⊢
  push_cast
  constructor <;> linarith

/-- A second linear combination detects the marking frequency, independently of x. -/
theorem adjacent_mark {x t ε : ℝ} {m n : ℤ}
    (hu : |10*x+t-m| ≤ ε) (hv : |x+t-n| ≤ ε) :
    |9*t-((10*n-m : ℤ) : ℝ)| ≤ 11*ε := by
  rw [abs_le] at hu hv ⊢
  push_cast
  constructor <;> linarith

/-- Given even occupied neighbours on either side, both cancelling triples remain possible. -/
def legalTriple (left right : Bool) (w : Bool × Bool × Bool) : Bool :=
  !(left && w.1 || w.1 && w.2.1 || w.2.1 && w.2.2 || w.2.2 && right)

theorem triple_choices (left right : Bool) :
    legalTriple left right (false,false,false) = true ∧
    legalTriple left right (false,true,false) = true ∧
    (Finset.univ.filter (legalTriple left right · = true)).card ≤ 5 := by
  cases left <;> cases right <;> decide

/-- Cancelling the chosen pair before summing the remaining unit-modulus terms
retains the whole chord deficit regardless of the phases of those other terms. -/
theorem pair_saving (z w : ℂ) (rest : List ℂ)
    (hrest : ∀ x ∈ rest, ‖x‖ ≤ 1) :
    ‖z+w+rest.sum‖ ≤ ‖z+w‖ + rest.length := by
  have h : ‖rest.sum‖ ≤ (rest.length : ℝ) := by
    induction rest with
    | nil => simp
    | cons a l ih =>
      have ha := hrest a (by simp)
      have hl := ih (fun x hx => hrest x (by simp [hx]))
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [norm_add_le a l.sum]
  exact (norm_add_le _ _).trans (add_le_add_left h _)

/-- Picking the largest residue class modulo four leaves noninteracting triples. -/
theorem spaced_centres (s : Finset ℕ) :
    ∃ t ⊆ s, s.card ≤ 4*t.card ∧
        ∀ i ∈ t, ∀ j ∈ t, i < j → i+4 ≤ j := by
  classical
  let block (r : ℕ) := s.filter (fun i => i % 4 = r)
  have hsum : ∑ r ∈ Finset.range 4, (block r).card = s.card := by
    simp only [block, Finset.card_filter]
    rw [Finset.sum_comm]
    simp [Nat.mod_lt _ (by decide : 0 < 4)]
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (Finset.range 4) (fun r => (block r).card)
    (by decide)
  refine ⟨block r, Finset.filter_subset .., ?_, ?_⟩
  · calc
      s.card = ∑ a ∈ Finset.range 4, (block a).card := hsum.symm
      _ ≤ ∑ _a ∈ Finset.range 4, (block r).card := Finset.sum_le_sum hmax
      _ = 4*(block r).card := by simp
  · intro i hi j hj hij
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    omega

end DecimalBlocks.ShortWindowAvoidance
