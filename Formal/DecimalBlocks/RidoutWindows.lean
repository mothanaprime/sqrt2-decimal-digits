import DecimalBlocks.ExceptionalWindows

namespace DecimalBlocks

/-- Unreduced-denominator consequence of Ridout with S = {2,5} and epsilon = 1/t.
The deduction of this hypothesis from algebraicity is external to this development. -/
def RidoutDenominators (x : ℝ) (t C : ℕ) : Prop :=
  ∀ (N v : ℕ), 0 < v → ∀ P : ℤ,
    1 ≤ (10:ℝ)^(C+(t+1)*N) * (v:ℝ)^(2*t+1) *
      |x-(P:ℝ)/((10:ℝ)^N*v)|^t

/-- Moving the large power of ten from the rational denominator to the decimal tail. -/
theorem ridout_tail_separation {x : ℝ} {t C : ℕ} (h : RidoutDenominators x t C)
    (N : ℕ) (s : ℚ) :
    1 ≤ (10:ℝ)^(C+N) * (s.den:ℝ)^(2*t+1) * |decimalTail x N-s|^t := by
  let L : ℤ := ⌊(10:ℝ)^N*x⌋
  let P : ℤ := L*(s.den:ℤ)+s.num
  have hs : (0:ℝ)<s.den := by exact_mod_cast s.den_pos
  have e : decimalTail x N - (s:ℝ) =
      (10:ℝ)^N * (x-(P:ℝ)/((10:ℝ)^N*s.den)) := by
    change (10:ℝ)^N*x-L-(s:ℝ)=_
    rw [Rat.cast_def]
    dsimp only [P]
    push_cast
    field_simp
    ring
  rw [e,abs_mul,abs_of_pos (by positivity : 0<(10:ℝ)^N),mul_pow]
  have ex : C+(t+1)*N=(C+N)+N*t := by ring
  have result := h N s.den s.den_pos P
  rw [ex,pow_add,pow_mul] at result
  linarith only [result]

/-- One position works simultaneously for all translates and all sets of allowed
words. The elapsed time is at most k + floor((C+N+k)/t). -/
theorem ridout_word_window {x : ℝ} (hx : 0 ≤ x) {t C : ℕ} (ht : 0<t)
    (h : RidoutDenominators x t C) (N k : ℕ) :
    ∃ n ≥ N, n ≤ N+k+(C+N+k)/t ∧
      ∀ (a : ℕ) (W : Finset (Fin k → Fin 10)) (S : Finset ℕ),
      (∀ i ∈ S, i < 10^k) →
      (∀ i ∈ S, wordAt (realDigitStream (((a+i:ℕ):ℝ)*x)) k n ∈ W) →
      S.card ≤ 11*W.card := by
  let T := k+(C+N+k)/t
  obtain ⟨n,hn,time,s,lo,hi,close⟩ :=
    decimalTail_approximation_between (10^k) (by positivity) x N T (by
      intro s hs
      let err := |decimalTail x N-(s:ℝ)|
      have herr : 0≤err := abs_nonneg _
      have base := ridout_tail_separation h N s
      change 1 ≤ (10:ℝ)^(C+N)*(s.den:ℝ)^(2*t+1)*err^t at base
      have den : (s.den:ℝ) ≤ (10:ℝ)^k := by exact_mod_cast hs
      have lower : 1 ≤ (10:ℝ)^(C+N+k*(2*t+1))*err^t := by
        rw [pow_add,pow_mul]
        exact base.trans (by gcongr)
      have ep : 0<err^t := by
        by_contra! hz
        have eq : err^t=0 := le_antisymm hz (pow_nonneg herr t)
        rw [eq,mul_zero] at lower
        norm_num at lower
      have ex : C+N+k*(2*t+1) < (k+1+T)*t := by
        have rem := Nat.mod_lt (C+N+k) ht
        have split := Nat.mod_add_div (C+N+k) t
        dsimp only [T]
        nlinarith only [rem,split]
      have higher := mul_lt_mul_of_pos_right
        (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<10) ex) ep
      by_contra! bad
      change ((10*10^k:ℕ):ℝ)*((10:ℝ)^T*err) ≤ 1 at bad
      push_cast at bad
      have ub : (10:ℝ)^(k+1+T)*err ≤ 1 := by
        rw [pow_add,pow_succ]
        linarith only [bad]
      have ubt := pow_le_pow_left₀ (mul_nonneg (by positivity) herr) ub t
      rw [one_pow,mul_pow,←pow_mul] at ubt
      linarith only [lower,higher,ubt])
  exact ⟨n,hn,by simpa [T,Nat.add_assoc] using time,word_windows_at x hx n k s lo hi close⟩

/-- Each of the J equal subdivisions of [J*d,2*J*d) contains a complete
common observation window, uniformly for all multiplier starts and languages. -/
theorem ridout_partition {x : ℝ} (hx : 0 ≤ x)
    (rid : ∀ t : ℕ, 0<t → ∃ C, RidoutDenominators x t C)
    (k J : ℕ) : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ j < J,
      ∃ n, (J+j)*d ≤ n ∧ n+k ≤ (J+j+1)*d ∧
        ∀ (a : ℕ) (W : Finset (Fin k → Fin 10)) (S : Finset ℕ),
        (∀ i ∈ S, i < 10^k) →
        (∀ i ∈ S, wordAt (realDigitStream (((a+i:ℕ):ℝ)*x)) k n ∈ W) →
        S.card ≤ 11*W.card := by
  let t := 4*(J+1)
  obtain ⟨C,h⟩ := rid t (by dsimp [t]; omega)
  refine ⟨C+4*k+2,fun d hd j hj => ?_⟩
  let N := (J+j)*d
  obtain ⟨n,hn,deadline,cap⟩ := ridout_word_window hx (t:=t) (by dsimp [t]; omega) h N k
  have hN : N ≤ 2*J*d := Nat.mul_le_mul_right d (by omega)
  have bound : C+N+k ≤ (2*(J+1))*d := by nlinarith only [hN,hd]
  have divbound := Nat.mul_div_le (C+N+k) t
  have half : 2*((C+N+k)/t) ≤ d := by
    apply Nat.le_of_mul_le_mul_left (c:=2*(J+1)) _ (by omega)
    calc 2*(J+1)*(2*((C+N+k)/t)) = t*((C+N+k)/t) := by dsimp [t]; ring
         _ ≤ C+N+k := divbound
         _ ≤ _ := bound
  refine ⟨n,hn,?_,cap⟩
  have endpos : (J+j+1)*d=N+d := by dsimp [N]; ring
  rw [endpos]
  omega

/-- For any desired number J, all sufficiently late intervals [J*d,2*J*d)
give J distinct digit hits, one in each subinterval of length d, whenever
the group of multipliers is larger than the exceptional bound. -/
theorem ridout_many_hits {x : ℝ} (hx : 0 ≤ x)
    (rid : ∀ t : ℕ, 0<t → ∃ C, RidoutDenominators x t C)
    (k J : ℕ) : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ j < J, ∀ (a : ℕ) (v : Fin 10) (S : Finset ℕ),
      (∀ i ∈ S, i<10^k) → 11*9^k < S.card →
      ∃ i ∈ S, ∃ w, (J+j)*d ≤ w ∧ w < (J+j+1)*d ∧
        realDigitStream (((a+i:ℕ):ℝ)*x) w = v := by
  obtain ⟨d₀,partition⟩ := ridout_partition hx rid k J
  refine ⟨d₀,fun d hd j hj a v S short big => ?_⟩
  obtain ⟨n,hn,last,cap⟩ := partition d hd j hj
  have hit : ∃ i ∈ S, ∃ h : Fin k,
      realDigitStream (((a+i:ℕ):ℝ)*x) (n+h.val) = v := by
    by_contra bad
    have count := cap a (digitFreeWords k v) S short
      (fun i hi => mem_digitFreeWords (fun b eq => bad ⟨i,hi,b,eq⟩))
    rw [digitFreeWords_card] at count
    omega
  obtain ⟨i,hi,b,eq⟩ := hit
  exact ⟨i,hi,n+b.val,by omega,by have := b.isLt; omega,eq⟩

end DecimalBlocks
