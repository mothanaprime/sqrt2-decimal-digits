import DecimalBlocks.UniformDigitCoupling

namespace DecimalBlocks.UniformDigitCoupling

/-- A cumulative interval length for the missing probabilities. -/
private noncomputable def intervalPrefix (h : Digit → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Digit, if i.val<n then h i else 0

private theorem intervalPrefix_succ (h : Digit → ℝ) (a : Digit) :
    intervalPrefix h (a.val+1) = intervalPrefix h a.val + h a := by
  have eq (i : Digit) : (if i.val<a.val+1 then h i else 0) =
      (if i.val<a.val then h i else 0)+(if i=a then h a else 0) := by
    by_cases z : i=a
    · simp [z]
    · have ne : i.val≠a.val := fun e => z (ZMod.val_injective 10 e)
      by_cases lt : i.val<a.val
      · simp [z,lt,Nat.lt_succ_of_lt lt]
      · have nl : ¬i.val<a.val+1 := by omega
        simp [z,lt,nl]
  simp [intervalPrefix,eq,Finset.sum_add_distrib]

private theorem telescopes (f : ℕ → ℝ) :
    (∑ i : Digit, (f (i.val+1)-f i.val)) = f 10-f 0 := by
  change (∑ i : Fin 10, (f (i.val+1)-f i.val)) = f 10-f 0
  simp [Fin.sum_univ_succ]
  ring

/-- A rectangle increment of min is the length of the overlap of its two
intervals. Its expression telescopes in either argument. -/
private noncomputable def overlap (a b c d : ℝ) : ℝ :=
  (min b d - min a d) - (min b c - min a c)

private theorem overlap_pos {a b c d : ℝ} (h : a≤b) (h' : c≤d) : 0≤overlap a b c d := by
  unfold overlap
  simp only [min_def]
  split_ifs <;> linarith

private theorem overlap_symm (a b c d : ℝ) : overlap a b c d=overlap c d a b := by
  simp only [overlap, min_comm c b, min_comm c a, min_comm d b, min_comm d a]
  ring

private theorem overlap_disjoint {a b c d : ℝ} (h : a≤b) (h' : c≤d) (sep : d≤a) :
    overlap a b c d=0 := by
  simp [overlap, min_eq_right sep, min_eq_right (sep.trans h),
    min_eq_right (h'.trans sep), min_eq_right ((h'.trans sep).trans h)]

private theorem overlap_row (A B : ℕ → ℝ) (j : Digit)
    (b0 : B 0=0) (b10 : B 10=1)
    (a0 : ∀ n, 0≤A n) (a1 : ∀ n, A n≤1) :
    (∑ i : Digit, overlap (A j.val) (A (j.val+1)) (B i.val) (B (i.val+1))) =
       A (j.val+1)-A j.val := by
  rw [show (∑ i : Digit, overlap (A j.val) (A (j.val+1)) (B i.val) (B (i.val+1))) =
    (min (A (j.val+1)) (B 10)-min (A j.val) (B 10))-
    (min (A (j.val+1)) (B 0)-min (A j.val) (B 0)) from
      telescopes (fun n => min (A (j.val+1)) (B n)-min (A j.val) (B n))]
  simp [b0,b10,min_eq_left (a1 _), min_eq_right (a0 _)]

/-- Weight of the ordered pair of intervals containing t and t+1 for
uniform t in [0,1). The two indices are distinct whenever each interval
has length at most one. -/
theorem missing_pair_weights (h : Digit → ℝ) (lo : ∀ a, 0≤h a) (hi : ∀ a, h a≤1)
    (tot : ∑ a, h a = 2) :
    ∃ W : Digit → Digit → ℝ, (∀ a b, 0≤W a b) ∧ (∀ a, W a a=0) ∧
      (∑ a, ∑ b, W a b)=1 ∧ ∀ a, (∑ b, W a b)+(∑ b, W b a)=h a := by
  let A := fun n => min 1 (intervalPrefix h n)
  let B := fun n => max 0 (intervalPrefix h n-1)
  have prlo (n : ℕ) : 0 ≤ intervalPrefix h n := by
    unfold intervalPrefix
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> simp [lo]
  have prhi (n : ℕ) : intervalPrefix h n ≤ 2 := by
    rw [←tot]
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> simp [lo]
  have end0 : intervalPrefix h 0=0 := by simp [intervalPrefix]
  have end10 : intervalPrefix h 10=2 := by
    have val (i : Digit) : i.val<10 := i.val_lt
    simpa [intervalPrefix,val] using tot
  have a0 : ∀ n, 0≤A n := fun n => le_min (by norm_num) (prlo n)
  have a1 : ∀ n, A n≤1 := fun n => min_le_left _ _
  have b0 : ∀ n, 0≤B n := fun n => le_max_left _ _
  have b1 : ∀ n, B n≤1 := fun n => max_le (by norm_num) (by linarith [prhi n])
  have am (i : Digit) : A i.val≤A (i.val+1) := by
    exact min_le_min_left _ (by rw [intervalPrefix_succ]; linarith [lo i])
  have bm (i : Digit) : B i.val≤B (i.val+1) := by
    exact max_le_max_left _ (by rw [intervalPrefix_succ]; linarith [lo i])
  have astart : A 0=0 := by simp [A,end0]
  have bstart : B 0=0 := by norm_num [B,end0]
  have afin : A 10=1 := by norm_num [A,end10]
  have bfin : B 10=1 := by norm_num [B,end10]
  let W := fun i j : Digit => overlap (A i.val) (A (i.val+1)) (B j.val) (B (j.val+1))
  have row (i : Digit) : (∑ j, W i j)=A (i.val+1)-A i.val :=
    overlap_row A B i bstart bfin a0 a1
  have col (i : Digit) : (∑ j, W j i)=B (i.val+1)-B i.val := by
    change (∑ j : Digit, overlap (A j.val) (A (j.val+1)) (B i.val) (B (i.val+1)))=_
    simp_rw [overlap_symm _ _ (B i.val) (B (i.val+1))]
    exact overlap_row B A i astart afin b0 b1
  have combine (n : ℕ) : A n+B n=intervalPrefix h n := by
    unfold A B
    simp only [min_def,max_def]
    split_ifs <;> linarith
  refine ⟨W, fun i j => overlap_pos (am i) (bm j), ?_, ?_, ?_⟩
  · intro i
    apply overlap_disjoint (am i) (bm i)
    apply le_min (b1 _)
    apply max_le (prlo _)
    rw [intervalPrefix_succ]
    linarith [hi i]
  · simp_rw [row]
    rw [telescopes,afin,astart]
    norm_num
  · intro i
    rw [row,col]
    linarith [combine (i.val+1), combine i.val, intervalPrefix_succ h i]

end DecimalBlocks.UniformDigitCoupling
