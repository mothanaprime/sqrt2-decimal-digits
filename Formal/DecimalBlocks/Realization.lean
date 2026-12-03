import DecimalBlocks.RecurrentWords
import DecimalBlocks.ForbiddenRotations
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace DecimalBlocks.Rotations

noncomputable section

/-- The actual real value of a digit stream from position s onward. -/
def digitTail (f : DigitStream) (s : ℕ) : ℝ :=
  ∑' i : ℕ, ((f (s+i)).val : ℝ) * (1/10:ℝ)^(i+1)

private theorem nine_geom : Summable (fun i : ℕ => 9*(1/10:ℝ)^(i+1)) := by
  simp_rw [pow_succ]
  exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _).mul_left _

private theorem digit_le (f : DigitStream) (s i : ℕ) :
    ((f (s+i)).val : ℝ) * (1/10:ℝ)^(i+1) ≤ 9*(1/10:ℝ)^(i+1) := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show (f (s+i)).val ≤ 9 by have := (f (s+i)).isLt; omega)

private theorem digit_summable (f : DigitStream) (s : ℕ) :
    Summable (fun i : ℕ => ((f (s+i)).val : ℝ) * (1/10:ℝ)^(i+1)) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (digit_le f s) nine_geom

private theorem digitTail_nonneg (f : DigitStream) (s : ℕ) : 0 ≤ digitTail f s := by
  apply tsum_nonneg; intro _; positivity

private theorem digitTail_lt_one (f : DigitStream) (s : ℕ)
    (not_nines : ∀ N, ∃ n ≥ N, (f n).val < 9) : digitTail f s < 1 := by
  obtain ⟨n,hn,hn9⟩ := not_nines s
  calc
    digitTail f s < ∑' i : ℕ, 9*(1/10:ℝ)^(i+1) := by
      apply Summable.tsum_lt_tsum (i := n-s) (digit_le f s) _ (digit_summable f s) nine_geom
      apply mul_lt_mul_of_pos_right _ (by positivity)
      rw [show s+(n-s)=n by omega]
      exact_mod_cast hn9
    _ = 1 := by
      simp_rw [pow_succ]
      rw [tsum_mul_left,tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

private theorem digitTail_step (f : DigitStream) (s : ℕ) :
    10*digitTail f s = (f s).val + digitTail f (s+1) := by
  rw [digitTail,(digit_summable f s).tsum_eq_zero_add]
  simp only [Nat.add_zero,zero_add,pow_one,mul_add]
  have sh : 10*(∑' i : ℕ, ((f (s+(i+1))).val:ℝ)*(1/10:ℝ)^((i+1)+1)) = digitTail f (s+1) := by
    rw [←tsum_mul_left]
    apply tsum_congr
    intro i
    rw [show s+(i+1)=(s+1)+i by omega,pow_succ]
    ring
  rw [sh]
  ring

private theorem prefix_split (f : DigitStream) (n : ℕ) :
    ∃ q : ℕ, (10:ℝ)^n * digitTail f 0 = q + digitTail f n := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨10*q+(f n).val,?_⟩
    push_cast
    calc _ = 10*((10:ℝ)^n * digitTail f 0) := by rw [pow_succ]; ring
         _ = _ := by rw [hq,mul_add,digitTail_step]; ring

/-- Realization of all infinite decimals in the canonical not-eventually-nine convention. -/
theorem realDigitStream_digitTail (f : DigitStream)
    (not_nines : ∀ N, ∃ n ≥ N, (f n).val < 9) :
    realDigitStream (digitTail f 0) = f := by
  funext n
  apply Fin.ext
  change decimalPrefix (digitTail f 0) (n+1)%10 = (f n).val
  obtain ⟨q,hq⟩ := prefix_split f n
  have split : (10:ℝ)^(n+1)*digitTail f 0 =
      digitTail f (n+1) + ((10*q+(f n).val:ℕ):ℝ) := by
    push_cast
    calc _ = 10*((10:ℝ)^n * digitTail f 0) := by rw [pow_succ]; ring
         _ = _ := by rw [hq,mul_add,digitTail_step]; ring
  have hz : ⌊digitTail f (n+1)⌋₊ = 0 :=
    (Nat.floor_eq_iff (digitTail_nonneg ..)).mpr
      ⟨by simpa using digitTail_nonneg f (n+1),by simpa using digitTail_lt_one f (n+1) not_nines⟩
  rw [decimalPrefix,split,Nat.floor_add_natCast (digitTail_nonneg ..),hz]
  have bound := (f n).isLt
  omega

private theorem at_block_start {L : ℕ} [NeZero L] (w : Word L) (c : ℕ → Bool) (b : ℕ) :
    stream w c (b*L) = if c b then alter w 0 else w 0 := by
  have hL : 0 < L := NeZero.pos _
  have idx : Fin.ofNat' L (b*L) = 0 := by apply Fin.ext; simp [Fin.ofNat']
  simp [stream,idx,Nat.mul_div_cancel _ hL]

private theorem altered_first_ne {L : ℕ} [NeZero L] (w : Word L) : alter w 0 ≠ w 0 := by
  intro eq
  simp [alter] at eq

/-- Even blocks force a digit below 9; odd blocks diagonalize against the
enumeration of the rationals. Thus a variant consisting entirely of 9s is allowed. -/
theorem exists_irrational_realization {L : ℕ} [NeZero L] (w : Word L) :
    ∃ (choice : ℕ → Bool) (x : ℝ), 0 < x ∧ x < 1 ∧ Irrational x ∧
      realDigitStream x = stream w choice := by
  classical
  let rat (i : ℕ) : ℚ := (Encodable.decode (α:=ℚ) i).getD 0
  let choice (b : ℕ) : Bool := if b%2=0 then decide ((w 0).val=9)
    else decide (realDigitStream ((rat (b/2)):ℝ) (b*L) = w 0)
  let digits := stream w choice
  have non_nines (N : ℕ) : ∃ n ≥ N, (digits n).val < 9 := by
    refine ⟨(2*N)*L, le_trans (by omega : N≤2*N) (Nat.le_mul_of_pos_right _ (NeZero.pos L)),?_⟩
    change (stream w choice ((2*N)*L)).val < 9
    rw [at_block_start]
    have parity : (2*N)%2=0 := by omega
    by_cases h : (w 0).val=9
    · simp [choice,parity,h,alter,Fin.val_add]
    · have := (w 0).isLt
      simp [choice,parity,h]
      omega
  let x := digitTail digits 0
  have decoded : realDigitStream x = digits := realDigitStream_digitTail digits non_nines
  have irr : Irrational x := by
    rintro ⟨r,hr⟩
    let i := Encodable.encode r
    let b := 2*i+1
    have odd : b%2≠0 := by dsimp [b]; omega
    have half : b/2=i := by dsimp [b]; omega
    have ratI : rat i = r := by simp [rat,i]
    have atStart := congrFun decoded (b*L)
    change realDigitStream x (b*L) = stream w choice (b*L) at atStart
    rw [at_block_start, ← hr] at atStart
    by_cases different : realDigitStream (r:ℝ) (b*L) = w 0
    · simp [choice,odd,half,ratI,different] at atStart
      exact (altered_first_ne w) atStart.symm
    · simp [choice,odd,half,ratI,different] at atStart
  exact ⟨choice,x,lt_of_le_of_ne (digitTail_nonneg digits 0) irr.ne_zero.symm,
    digitTail_lt_one digits 0 non_nines,irr,decoded⟩

end
end DecimalBlocks.Rotations
