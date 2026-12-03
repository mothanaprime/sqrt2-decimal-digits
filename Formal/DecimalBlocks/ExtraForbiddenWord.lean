import DecimalBlocks.ExceptionalWindows

namespace DecimalBlocks.ExtraForbiddenWord

open Finset Filter
open scoped Topology

/-- Words with no 7 and no occurrence of the specified word. -/
noncomputable def allowedWords {k : ℕ} (r : ℕ) (w : Fin k → Fin 10) :
    Finset (Fin r → Fin 10) := by
  classical
  exact (avoidingWords r k w).filter (fun v => ∀ i, v i ≠ 7)

theorem exceptional_extra_word_windows {k : ℕ} (x : ℝ) (hx : 0 ≤ x) (irr : Irrational x)
    (a r : ℕ) (w : Fin k → Fin 10) (S : Finset ℕ) (short : ∀ i∈S, i<10^r)
    (avoid : ∀ i∈S, ∀ᶠ n : ℕ in atTop, decimalDigit (((a+i:ℕ):ℝ)*x) n ≠ 7 ∧
      wordAt (realDigitStream (((a+i:ℕ):ℝ)*x)) k n ≠ w) :
    S.card ≤ 11*(allowedWords r w).card := by
  classical
  apply exceptional_word_windows x hx irr a r _ S short
  intro i hi
  obtain ⟨N,hN⟩ := eventually_atTop.mp (avoid i hi)
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩⟩
  · intro j hj eq
    apply (hN (n+j) (by omega)).2
    funext u
    simpa [wordAt,Nat.add_assoc] using congrFun eq u
  · intro j eq
    exact (hN (n+j) (by omega)).1 (congrArg Fin.val eq)

/-- Each full aligned block has one fewer choice than its unrestricted
nine-letter alphabet; the final incomplete block has no extra restriction. -/
theorem allowedWords_card {k : ℕ} (r : ℕ) (w : Fin k → Fin 10)
    (hk : 0<k) (hw : ∀ i, w i ≠ 7) :
    (allowedWords r w).card ≤ (9^k-1)^(r/k)*9^(r%k) := by
  classical
  let D := {d : Fin 10 // d ≠ 7}
  let target : Fin k → D := fun i => ⟨w i, hw i⟩
  let B := {b : Fin k → D // b ≠ target}
  have hd : Fintype.card D = 9 := by
    change Fintype.card {d : Fin 10 // ¬ d=7} = 9
    simp
  have hb : Fintype.card B = 9^k-1 := by
    change Fintype.card {b : Fin k → D // ¬ b=target} = _
    simp [hd,Fintype.card_fun]
  let q := r/k
  let t := r%k
  have hr : k*q+t=r := Nat.div_add_mod r k
  let assemble (s : (Fin q → B) × (Fin t → D)) (i : Fin r) : Fin 10 :=
    if h : i.val < q*k then
      ((s.1 ⟨i.val/k,(Nat.div_lt_iff_lt_mul hk).mpr h⟩).val
        ⟨i.val%k,Nat.mod_lt _ hk⟩).val
    else (s.2 ⟨i.val-k*q,by have := i.isLt; rw [Nat.mul_comm q k] at h; omega⟩).val
  have cover : allowedWords r w ⊆ univ.image assemble := by
    intro v hv
    obtain ⟨avoid,noSeven⟩ := mem_filter.mp hv
    have noWord := (mem_filter.mp avoid).2
    have below (a : Fin q) : k*a.val+k ≤ k*q := by
      simpa [Nat.mul_succ] using Nat.mul_le_mul_left k a.isLt
    let block (a : Fin q) (b : Fin k) : D :=
      ⟨v ⟨k*a.val+b.val,by have := below a; have := b.isLt; omega⟩,noSeven _⟩
    have nonTarget (a : Fin q) : block a ≠ target := by
      intro e
      apply noWord (k*a.val) (by have := below a; omega)
      funext b
      exact congrArg Subtype.val (congrFun e b)
    let tail (b : Fin t) : D :=
      ⟨v ⟨k*q+b.val,by have := b.isLt; omega⟩,noSeven _⟩
    refine mem_image.mpr ⟨⟨fun a => ⟨block a,nonTarget a⟩,tail⟩,mem_univ _,?_⟩
    funext i
    dsimp [assemble]
    split_ifs with h
    · dsimp [block]
      congr 1
      apply Fin.ext
      exact Nat.div_add_mod _ _
    · dsimp [tail]
      congr 1
      apply Fin.ext
      change k*q+(i.val-k*q)=i.val
      rw [Nat.mul_comm q k] at h
      exact Nat.add_sub_of_le (Nat.le_of_not_lt h)
  calc (allowedWords r w).card ≤ _ := card_le_card cover
       _ ≤ _ := card_image_le
       _ = _ := by simp [Fintype.card_fun,hd,hb,q,t]

theorem allowedWords_ratio_zero {k : ℕ} (w : Fin k → Fin 10) (hk : 0<k)
    (hw : ∀ i, w i ≠ 7) :
    Tendsto (fun r : ℕ => ((allowedWords r w).card:ℝ)/9^r) atTop (𝓝 0) := by
  let Q := (9:ℝ)^k
  have posQ : 0<Q := by dsimp [Q]; positivity
  have bigQ : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have h0 : 0 ≤ (Q-1)/Q := div_nonneg (by linarith) posQ.le
  have h1 : (Q-1)/Q<1 := (div_lt_one posQ).mpr (by linarith)
  apply squeeze_zero (fun _ => by positivity)
    (g:=fun r : ℕ => ((Q-1)/Q)^(r/k))
  · intro r
    have b := allowedWords_card r w hk hw
    have cast : (↑(9^k-1:ℕ):ℝ) = Q-1 := by
      rw [Nat.cast_sub (show 1 ≤ 9^k from Nat.one_le_pow _ _ (by decide))]
      simp [Q]
    have cap : ((allowedWords r w).card:ℝ) ≤ (Q-1)^(r/k)*9^(r%k) := by
      rw [←cast]
      exact_mod_cast b
    have den : (9:ℝ)^r=Q^(r/k)*9^(r%k) := by
      rw [←pow_mul,←pow_add,Nat.div_add_mod]
    rw [den,div_pow]
    apply (div_le_div_of_nonneg_right cap (by positivity)).trans
    apply le_of_eq
    exact mul_div_mul_right _ _ (by positivity)
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp
      (Nat.tendsto_div_const_atTop hk.ne')

end DecimalBlocks.ExtraForbiddenWord
