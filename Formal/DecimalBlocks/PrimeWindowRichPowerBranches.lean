import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowRichPowerBranches

open Finset Polynomial

/-- The two original strip errors bound the slope of every secant. -/
theorem secant_error {slope target intercept q₁ q₂ ε : ℝ}
    (h₁ : |slope * q₁ + intercept - target * q₁| ≤ ε)
    (h₂ : |slope * q₂ + intercept - target * q₂| ≤ ε) :
    |slope - target| * |q₁ - q₂| ≤ 2 * ε := by
  rw [← abs_mul, show (slope - target) * (q₁ - q₂) =
    (slope * q₁ + intercept - target * q₁) -
      (slope * q₂ + intercept - target * q₂) by ring]
  linarith [abs_sub (slope * q₁ + intercept - target * q₁)
    (slope * q₂ + intercept - target * q₂)]

/-- Integral coordinate change for the branch n = v + h m. -/
theorem integral_branch {x y z : ℤ} (v h : ℕ)
    (hy : 1 + (x - 1) * y = x ^ v) :
    1 + (x - 1) *
      (y + x ^ v * z * ∑ i ∈ range h, (1 + (x - 1) * z) ^ i) =
    x ^ v * (1 + (x - 1) * z) ^ h := by
  have hg := geom_sum_mul (1 + (x - 1) * z) h
  rw [show 1 + (x - 1) * z - 1 = (x - 1) * z by ring] at hg
  linear_combination hy + x ^ v * hg

/-- A nonconstant integer polynomial takes a given value at most deg times. -/
theorem card_eval_eq (f : ℤ[X]) (t : ℤ) (s : Finset ℤ)
    (hf : 0 < f.natDegree) (hs : ∀ x ∈ s, f.eval x = t) :
    s.card ≤ f.natDegree := by
  have hn : f - C t ≠ 0 := by
    intro h
    have hz := congrArg natDegree h
    rw [natDegree_sub_C, natDegree_zero] at hz
    omega
  rw [← natDegree_sub_C (p := f) (a := t)]
  apply card_le_degree_of_subset_roots
  intro x hx
  apply (mem_roots hn).mpr
  simp [hs x hx]

/-- Counting the two unit values needs no spacing restriction on the arguments. -/
theorem card_unit_values (f : ℤ[X]) (s : Finset ℤ) (hf : 0 < f.natDegree)
    (hs : ∀ x ∈ s, f.eval x = 1 ∨ f.eval x = -1) :
    s.card ≤ 2 * f.natDegree := by
  let a := s.filter fun x => f.eval x = 1
  let b := s.filter fun x => f.eval x = -1
  have hab : s ⊆ a ∪ b := by
    intro x hx
    rcases hs x hx with h | h <;> simp [a, b, hx, h]
  have ha := card_eval_eq f 1 a hf (fun _ hx => (mem_filter.mp hx).2)
  have hb := card_eval_eq f (-1) b hf (fun _ hx => (mem_filter.mp hx).2)
  have hc := (card_le_card hab).trans (card_union_le a b)
  omega

end DecimalBlocks.PrimeWindowRichPowerBranches
