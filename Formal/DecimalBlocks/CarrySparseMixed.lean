import Mathlib.Tactic

namespace DecimalBlocks.CarrySparseMixed

/-- k pairs of low-to-high binary digits in x,y, interleaved as
    base-nine digits 0 and 4. Padding by leading zeroes is allowed. -/
inductive Code : ℕ → ℤ → ℤ → ℤ → Prop
| nil : Code 0 0 0 0
| step {k : ℕ} {c x y a b : ℤ} (h : Code k c x y)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    Code (k+1) (81*c+4*a+36*b) (2*x+a) (2*y+b)

/-- A sum of two codes determines both ordinary sums. -/
theorem readPair {k : ℕ} {c d e f x y u v r s t w : ℤ}
    (hc : Code k c x y) (hd : Code k d u v)
    (he : Code k e r s) (hf : Code k f t w)
    (h : c+d=e+f) : x+u=r+t ∧ y+v=s+w := by
  induction k generalizing c d e f x y u v r s t w with
  | zero => cases hc; cases hd; cases he; cases hf; omega
  | succ k ih =>
    cases hc with | step hc a b =>
     cases hd with | step hd i j =>
      cases he with | step he m n =>
       cases hf with | step hf p q =>
        have recPair := ih hc hd he hf (by omega)
        omega

theorem sidon {k : ℕ} {c d e f x u r t : ℤ}
    (hc : Code k c x (x^2)) (hd : Code k d u (u^2))
    (he : Code k e r (r^2)) (hf : Code k f t (t^2))
    (h : c+d=e+f) : (x=r ∧ u=t) ∨ (x=t ∧ u=r) := by
  obtain ⟨hs,hq⟩ := readPair hc hd he hf h
  have hu : u = r+t-x := by omega
  rw [hu] at hq
  have prod : (x-r)*(x-t)=0 := by nlinarith
  rcases mul_eq_zero.mp prod with hxr | hxt <;> omega

/-- A code digit in {0,4} and a Cantor digit of either type are
    jointly determined by their sum modulo 9. -/
theorem oneDigit (a b i j m n : ℤ)
    (ha : a=0 ∨ a=4) (hb : b=0 ∨ b=4)
    (hij : (0 ≤ i ∧ i ≤ 2 ∧ 0 ≤ j ∧ j ≤ 2) ∨
           ((i=0 ∨ i=3 ∨ i=6) ∧ (j=0 ∨ j=3 ∨ j=6)))
    (h : 9*m+a+i=9*n+b+j) : m=n ∧ a=b ∧ i=j := by omega

theorem amplitude (ub u r prev : ℤ)
    (hb : 0 ≤ ub ∧ ub ≤ 22) (hu : 0 ≤ u ∧ u ≤ 1)
    (hr : 0 ≤ r ∧ r ≤ 2) (hp : 0 ≤ prev ∧ prev ≤ 2) :
    |99*(-198*ub+40*u+99*r-9108*prev)| < 116*19602 := by
  rw [abs_lt]
  omega

end DecimalBlocks.CarrySparseMixed
