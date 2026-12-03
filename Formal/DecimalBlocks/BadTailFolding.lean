import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic

namespace DecimalBlocks.BadTail

open Matrix

abbrev TwoMatrix := Matrix (Fin 2) (Fin 2) ℤ

/-- A simple continued-fraction digit acts by this symmetric matrix. -/
def digitMatrix (a : ℤ) : TwoMatrix := !![a, 1; 1, 0]

def wordMatrix (w : List ℤ) : TwoMatrix := (w.map digitMatrix).prod

private theorem app (v w : List ℤ) : wordMatrix (v++w)=wordMatrix v*wordMatrix w := by
  simp [wordMatrix]

private theorem rev (w : List ℤ) : wordMatrix w.reverse=(wordMatrix w).transpose := by
  induction w with
  | nil => simp [wordMatrix]
  | cons a w ih =>
    rw [List.reverse_cons, app, ih]
    have symm : (digitMatrix a).transpose=digitMatrix a := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    simp [wordMatrix, transpose_mul, symm]

def middle : TwoMatrix := !![10,-1;1,0]

private theorem three (a : ℤ) : wordMatrix [9,1,a-1] = middle * digitMatrix a := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wordMatrix,middle,digitMatrix,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals ring

/-- Appending the positive folded word is equivalent to multiplying by the
transpose across the fixed middle matrix. -/
theorem fold_matrix (v : List ℤ) (a : ℤ) :
    wordMatrix (((v++[a])++[9,1,a-1])++v.reverse) =
      wordMatrix (v++[a]) * middle * (wordMatrix (v++[a])).transpose := by
  rw [app,app,three,rev,app,transpose_mul]
  have s : (wordMatrix [a]).transpose = digitMatrix a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [wordMatrix,digitMatrix,Matrix.transpose_apply]
  rw [s]
  simp [mul_assoc]

/-- When the denominator and numerator are read from the first column and
the determinant is one, folding changes p/q to p/q + 1/(10 q²). -/
theorem fold_entries (M : TwoMatrix) (h : M 0 0*M 1 1-M 1 0*M 0 1=1) :
    (M*middle*M.transpose) 0 0 = 10*(M 0 0)^2 ∧
      (M*middle*M.transpose) 1 0 = 10*M 1 0*M 0 0+1 := by
  simp [middle,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]
  constructor <;> nlinarith

/-- Initial approximation with legal decimal digits at positions 2 and 4. -/
theorem seed : wordMatrix [99,101] = !![10000,99;101,1] := by decide

/-- The middle entries between the fixed first digit 99 and the last digit. -/
structure FoldWord where
  inner : List ℤ
  last : ℤ

def FoldWord.digits (w : FoldWord) : List ℤ := 99 :: (w.inner ++ [w.last])

def FoldWord.next (w : FoldWord) : FoldWord :=
  ⟨w.inner ++ [w.last,9,1,w.last-1] ++ w.inner.reverse, 99⟩

def approximant : ℕ → FoldWord
  | 0 => ⟨[],101⟩
  | n+1 => (approximant n).next

/-- All the positive partial quotients at every stage lie between 1 and 101. -/
theorem approximant_bounded (n : ℕ) :
    (∀ a ∈ (approximant n).digits, 1≤a ∧ a≤101) ∧ 2≤(approximant n).last := by
  induction n with
  | zero => norm_num [approximant,FoldWord.digits]
  | succ n ih =>
    let w := approximant n
    have inner (a : ℤ) (ha : a∈w.inner) := ih.1 a
      (show a ∈ w.digits by simp [FoldWord.digits,ha])
    have last := ih.1 w.last (by change w.last ∈ w.digits; simp [FoldWord.digits])
    have lower : 2≤w.last := ih.2
    have pred : 1≤w.last-1 ∧ w.last-1≤101 := by omega
    change (∀ a ∈ w.next.digits, 1≤a ∧ a≤101) ∧ 2≤w.next.last
    constructor
    · intro a ha
      simp [FoldWord.digits,FoldWord.next] at ha
      rcases ha with h|h|h|h|h|h|h|h
      · subst a; norm_num
      · exact inner _ h
      · subst a; exact last
      · subst a; norm_num
      · subst a; norm_num
      · subst a; exact pred
      · exact inner _ h
      · subst a; norm_num
    · norm_num [FoldWord.next]

private theorem next_word (w : FoldWord) : wordMatrix w.next.digits =
    wordMatrix w.digits * middle * (wordMatrix w.digits).transpose := by
  simpa [FoldWord.digits,FoldWord.next,List.append_assoc] using
    fold_matrix (99::w.inner) w.last

private theorem det_preserved (M : TwoMatrix) (h : M 0 0*M 1 1-M 1 0*M 0 1=1) :
    let T := M*middle*M.transpose
    T 0 0*T 1 1-T 1 0*T 0 1=1 := by
  dsimp only
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  norm_num [middle]
  calc
    _ = (M 0 0*M 1 1-M 1 0*M 0 1)^2 := by ring
    _ = 1 := by rw [h]; norm_num

def decimalPosition (n : ℕ) := 5*2^n-1

theorem decimalPosition_succ (n : ℕ) : decimalPosition (n+1)=2*decimalPosition n+1 := by
  unfold decimalPosition
  rw [pow_succ]
  have h : 0<2^n := by positivity
  omega

/-- Numerator of the next finite decimal when a single 1 is appended
at position 2r+1, starting from 0.0101. -/
def numerator : ℕ → ℤ
  | 0 => 101
  | n+1 => 10*numerator n*10^(decimalPosition n)+1

/-- The continued fractions are exactly the terminating decimals at
positions 2,4,9,19,... through the specified finite stage. -/
theorem approximant_column (n : ℕ) :
    let M := wordMatrix (approximant n).digits
    M 0 0 = 10^(decimalPosition n) ∧ M 1 0 = numerator n ∧
      M 0 0*M 1 1-M 1 0*M 0 1=1 := by
  induction n with
  | zero =>
    change (wordMatrix [99,101]) 0 0 = _ ∧ _
    rw [seed]
    norm_num [approximant,FoldWord.digits,numerator,decimalPosition,seed]
  | succ n ih =>
    let M := wordMatrix (approximant n).digits
    obtain ⟨hq,hp,hd⟩ := ih
    change M 0 0 = _ at hq
    change M 1 0 = _ at hp
    have hcol := fold_entries M hd
    have hdet := det_preserved M hd
    change (wordMatrix (approximant n).next.digits) 0 0 = _ ∧ _
    simp only [approximant, next_word]
    refine ⟨?_,?_,hdet⟩
    · rw [hcol.1,hq,decimalPosition_succ,pow_add,pow_one, mul_comm 2, pow_mul]
      ring
    · rw [hcol.2,hp,hq,numerator]

end DecimalBlocks.BadTail
