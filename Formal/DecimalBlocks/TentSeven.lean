import Mathlib.Tactic

namespace DecimalBlocks.TentSeven

def tent (x : ℝ) := max 0 (min (9*x-6) (8-9*x))

/-- Both candidate distances include any numerical error. -/
def escape (a b : ℝ) := 8/10000 < a ∧ 8/10000 < b

theorem no_false_positive (a b : ℝ) (ha : |a-0| ≤ 729/999000+1/20000) :
    ¬ escape a b := by
  intro h
  linarith [(abs_le.mp ha).2, h.1]

theorem other_zero (x : ℝ) (l : 7/10 ≤ x) (u : x < 8/10) :
    tent (x-1/2) = 0 := by
  unfold tent
  exact max_eq_left (le_trans (min_le_left _ _) (by linarith))

def fits (x y a b : ℝ) :=
  729/1000 ≤ y ∧ y ≤ 729/999 ∧
  |a-y| ≤ 1/20000 ∧ |b - (|tent x-y|)| ≤ 1/20000

theorem missed (x y a b : ℝ) (l : 7/10 ≤ x) (u : x < 8/10)
    (h : fits x y a b) (bad : ¬ escape a b) :
    74756/100000 < x ∧ x < 74786/100000 := by
  obtain ⟨yl,yu,ha,hb⟩ := h
  have aa : 8/10000 < a := by linarith [(abs_le.mp ha).1]
  have bb : b ≤ 8/10000 := le_of_not_gt fun t => bad ⟨aa,t⟩
  have t : |tent x-y| ≤ 9/10000 := by linarith [(abs_le.mp hb).1]
  obtain ⟨tl,tu⟩ := abs_le.mp t
  have eq : tent x = min (9*x-6) (8-9*x) := max_eq_right (le_min (by linarith) (by linarith))
  rw [eq] at tl tu
  rcases le_total (9*x-6) (8-9*x) with h | h
  · rw [min_eq_left h] at tl tu
    constructor <;> linarith
  · rw [min_eq_right h] at tl tu
    exfalso
    linarith

/-- A miss forces digits 74 followed by another seven. -/
theorem next_seven (x y a b : ℝ) (l : 7/10 ≤ x) (u : x < 8/10)
    (h : fits x y a b) (bad : ¬ escape a b) :
    756/1000 < 100*x-74 ∧ 100*x-74 < 786/1000 := by
  obtain ⟨hl,hu⟩ := missed x y a b l u h bad
  constructor <;> linarith

theorem forced_escape (z y a b : ℝ) (l : 756/1000 < z) (u : z < 786/1000)
    (h : fits z y a b) : escape a b := by
  by_contra bad
  have t := missed z y a b (by linarith) (by linarith) h bad
  linarith [t.2]

/-- Two observed digits suffice for unrestricted lookup. -/
theorem lookup_unique : ∀ d e : Fin 10, ∀ i j : Fin 2,
    d.val % 5 = e.val % 5 →
    (d.val+1+i.val)%10 = (e.val+1+j.val)%10 → d=e := by decide

end DecimalBlocks.TentSeven
