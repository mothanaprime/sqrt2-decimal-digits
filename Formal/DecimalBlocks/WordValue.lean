import DecimalBlocks.RecurrentWords
import Mathlib.Data.Fin.VecNotation

namespace DecimalBlocks

/-- Value of a fixed-length decimal word, evaluated from left to right. -/
def wordValue : {k : ℕ} → (Fin k → Fin 10) → ℕ
  | 0, _ => 0
  | k+1, w => 10 * wordValue (fun j => w j.castSucc) + (w (Fin.last k)).val

theorem wordValue_injective (k : ℕ) : Function.Injective (@wordValue k) := by
  induction k with
  | zero => intro u v _; funext j; exact Fin.elim0 j
  | succ k ih =>
    intro u v eq
    simp only [wordValue] at eq
    have hu := (u (Fin.last k)).isLt
    have hv := (v (Fin.last k)).isLt
    have front := ih (show wordValue (fun j => u j.castSucc) =
        wordValue (fun j => v j.castSucc) by omega)
    funext j
    refine Fin.lastCases ?_ (fun i => congrFun front i) j
    exact Fin.ext (by omega)

theorem wordValue_digits (x : ℝ) (hx : 0 ≤ x) (n k : ℕ) :
    (wordValue (wordAt (realDigitStream x) k n) : ℤ) = radixBlock 10 n k x := by
  induction k with
  | zero => simp [wordValue,radixBlock]
  | succ k ih =>
    have last : radixBlock 10 (n+k) 1 x = (decimalDigit x (n+k) : ℤ) := by
      simpa [decimalDigit,decimalPrefix] using radixBlock_eq_prefix_mod 10 (n+k) 1 (by decide) x hx
    have split : radixBlock 10 n (k+1) x =
        10*radixBlock 10 n k x + radixBlock 10 (n+k) 1 x := by
      unfold radixBlock
      rw [pow_succ]; simp only [Nat.add_assoc,pow_one,Nat.cast_ofNat]
      ring
    rw [split,last,← ih]
    simp only [wordValue,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rfl

/-- Pulling forbidden integer cells back to words creates no extra labels. -/
noncomputable def forbiddenWords (k : ℕ) (cells : Finset ℕ) : Finset (Fin k → Fin 10) := by
  classical
  exact Finset.univ.filter (fun w => wordValue w ∈ cells)

theorem card_forbiddenWords_le (k : ℕ) (cells : Finset ℕ) :
    (forbiddenWords k cells).card ≤ cells.card := by
  classical
  exact Finset.card_le_card_of_injOn wordValue (by simp [forbiddenWords])
    (wordValue_injective k).injOn

end DecimalBlocks
