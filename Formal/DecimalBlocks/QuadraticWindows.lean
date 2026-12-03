import DecimalBlocks.ExceptionalWindows

namespace DecimalBlocks

/-- An integral norm lower bound in the quadratic field of √2. -/
private theorem sqrt_two_norm (b : ℕ) (hb : 0<b) (P : ℤ) :
    1 ≤ |(b:ℝ)*Real.sqrt 2-P| * |(b:ℝ)*Real.sqrt 2+P| := by
  have irr := irrational_sqrt_two.natCast_mul (m:=b) hb.ne'
  have hsq : ((b:ℝ)*Real.sqrt 2)^2 = 2*(b:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),mul_comm]
  have nonzero : (2*(b:ℤ)^2-P^2) ≠ 0 := by
    intro zero
    have eq : 2*(b:ℝ)^2-(P:ℝ)^2 = 0 := by exact_mod_cast zero
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (sub_eq_zero.mp eq)) with pos | neg
    · exact irr.ne_int P pos
    · exact irr.ne_int (-P) (by simpa using neg)
  have bound : (1:ℝ) ≤ |2*(b:ℝ)^2-(P:ℝ)^2| := by exact_mod_cast Int.one_le_abs nonzero
  rwa [←abs_mul,mul_comm (_ - _) (_ + _),←sq_sub_sq,hsq]

/-- A uniform elementary separation bound for every bounded-denominator rational
at a specified decimal shift of √2. -/
theorem sqrt_two_tail_separation (N : ℕ) (s : ℚ) :
    1 ≤ 5 * (10:ℝ)^N * (s.den:ℝ)^2 * |decimalTail (Real.sqrt 2) N - s| := by
  let B : ℕ := 10^N
  let L : ℤ := ⌊(B:ℝ)*Real.sqrt 2⌋
  let P : ℤ := L*(s.den:ℤ)+s.num
  let e := decimalTail (Real.sqrt 2) N - (s:ℝ)
  have hB : 1 ≤ B := by exact Nat.one_le_pow _ _ (by decide)
  have castB : (B:ℝ) = (10:ℝ)^N := by simp [B]
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hq : (1:ℝ) ≤ s.den := by exact_mod_cast s.den_pos
  have hnum : (s:ℝ)*s.den = s.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (by positivity)]
  have err : ((B*s.den:ℕ):ℝ)*Real.sqrt 2 - P = (s.den:ℝ)*e := by
    dsimp only [e,decimalTail,Int.fract]
    rw [←castB]
    change _ = (s.den:ℝ)*(((B:ℝ)*Real.sqrt 2-L)-(s:ℝ))
    dsimp [P]
    push_cast
    linarith only [hnum]
  rw [←castB]
  change 1 ≤ 5*(B:ℝ)*(s.den:ℝ)^2*|e|
  have weights : (1:ℝ) ≤ 5*(B:ℝ)*(s.den:ℝ)^2 := by
    have h2 : (1:ℝ) ≤ (s.den:ℝ)^2 := one_le_pow₀ hq
    nlinarith only [hBr,h2,mul_le_mul hBr h2 (by norm_num : (0:ℝ)≤1) (by positivity)]
  by_cases small : |e| ≤ 1
  · have norm := sqrt_two_norm (B*s.den) (Nat.mul_pos (by omega) s.den_pos) P
    have root : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    have sign := Real.sqrt_nonneg 2
    have es := abs_le.mp small
    have conj : |((B*s.den:ℕ):ℝ)*Real.sqrt 2+P| ≤ 5*(B:ℝ)*s.den := by
      push_cast at err ⊢
      have broot := mul_le_mul_of_nonneg_left root
        (show (0:ℝ) ≤ (B:ℝ)*s.den by positivity)
      have brpos := mul_nonneg (show (0:ℝ) ≤ (B:ℝ)*s.den by positivity) sign
      have qB := mul_le_mul_of_nonneg_right hBr (show (0:ℝ) ≤ s.den by positivity)
      have up := mul_le_mul_of_nonneg_left es.2 (show (0:ℝ) ≤ s.den by positivity)
      have dn := mul_le_mul_of_nonneg_left es.1 (show (0:ℝ) ≤ s.den by positivity)
      apply abs_le.mpr
      constructor <;> linarith only [err,broot,brpos,qB,up,dn,hq]
    rw [err,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at norm
    calc 1 ≤ _ := norm
         _ ≤ ((s.den:ℝ)*|e|)*(5*(B:ℝ)*s.den) :=
           mul_le_mul_of_nonneg_left conj (by positivity)
         _ = _ := by ring
  · exact one_le_mul_of_one_le_of_one_le weights (le_of_not_ge small)

/-- There is one common decimal window, with a quadratic deadline, simultaneously
valid for every interval of multipliers and every family of allowed words. -/
theorem sqrt_two_word_window (N k : ℕ) :
    ∃ n ≥ N, n ≤ 2*N+k ∧ ∀ (a : ℕ) (W : Finset (Fin k → Fin 10)) (S : Finset ℕ),
      (∀ i ∈ S, i < 10^k) →
      (∀ i ∈ S, wordAt (realDigitStream (((a+i:ℕ):ℝ)*Real.sqrt 2)) k n ∈ W) →
      S.card ≤ 11*W.card := by
  let D := 10^k
  have hd : 0 < D := by dsimp [D]; positivity
  obtain ⟨n,hn,ht,s,lo,hi,close⟩ :=
    decimalTail_approximation_between D hd (Real.sqrt 2) N (N+k) (by
      intro s hs
      have base := sqrt_two_tail_separation N s
      have le : (s.den:ℝ)^2 ≤ (D:ℝ)^2 := by
        gcongr
      have bound : 1 ≤ 5*(10:ℝ)^N*(D:ℝ)^2*|decimalTail (Real.sqrt 2) N-s| := by
        refine base.trans ?_
        gcongr
      dsimp [D] at bound ⊢
      push_cast at bound ⊢
      rw [pow_add]
      linarith only [bound])
  exact ⟨n,hn,by omega,word_windows_at _ (Real.sqrt_nonneg _) n k s lo hi close⟩

/-- All multiplier starts and all target digits share the same finite window. -/
theorem sqrt_two_digit_window (N k : ℕ) :
    ∃ n ≥ N, n ≤ 2*N+k ∧ ∀ (a : ℕ) (d : Fin 10) (S : Finset ℕ),
      (∀ i ∈ S, i < 10^k) →
      (∀ i ∈ S, ∀ j : Fin k,
        realDigitStream (((a+i:ℕ):ℝ)*Real.sqrt 2) (n+j.val) ≠ d) →
      S.card ≤ 11*9^k := by
  obtain ⟨n,hn,bound,cap⟩ := sqrt_two_word_window N k
  refine ⟨n,hn,bound,fun a d S short avoid => ?_⟩
  rw [←digitFreeWords_card k d]
  exact cap a _ S short (fun i hi => mem_digitFreeWords (avoid i hi))

end DecimalBlocks
