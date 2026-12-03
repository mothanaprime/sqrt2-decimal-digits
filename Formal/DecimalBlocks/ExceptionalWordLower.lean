import DecimalBlocks.ProtectedWords
import DecimalBlocks.MarkerWord
import DecimalBlocks.Complement

namespace DecimalBlocks

open Finset
noncomputable section

private def protectedBlock {r : ℕ} (u : Fin r → Fin 10) (c : Fin 10) (k : ℕ)
    (j : Fin (r+2*k)) : Fin 10 := guardedDigit u c k ((j.val:ℤ)-k)

private def paddedBlock {r : ℕ} (u : Fin r → Fin 10) (c : Fin 10) (k : ℕ)
    (j : Fin (k+(r+2*k))) : Fin 10 := guardedDigit u c k ((j.val:ℤ)-2*k)

private theorem padded_value {r : ℕ} (u : Fin r → Fin 10) (c : Fin 10) (k : ℕ) :
    wordValue (paddedBlock u c k) = wordValue (protectedBlock u c k) := by
  apply wordValue_drop_leading_zeros
  · intro j hj
    have h₁ : ¬(0 ≤ (j.val:ℤ)-2*k ∧ (j.val:ℤ)-2*k < r) := by omega
    have h₂ : ¬(-(k:ℤ) ≤ (j.val:ℤ)-2*k ∧ (j.val:ℤ)-2*k < (r:ℤ)+k) := by omega
    simp only [paddedBlock,guardedDigit,dif_neg h₁,if_neg h₂]
  · intro j
    unfold paddedBlock protectedBlock
    congr 1
    push_cast
    omega

/-- The left padding of length k makes any length-k window a single
zero-extended protected block or all zero, even when it wraps around. -/
private theorem padded_windows {r k : ℕ} (hk : 0<k) (u : Fin r → Fin 10) (c : Fin 10)
    (w : Fin k → Fin 10) (nonzero : ∃ j, w j ≠ 0)
    (clean : ∀ s : ℤ, (fun j : Fin k => guardedDigit u c k (s+j.val)) ≠ w)
    (s : DigitStream) (active : ℕ → Prop) [DecidablePred active]
    (digits : ∀ n, s n = if active (n/(k+(r+2*k))) then
        paddedBlock u c k ⟨n%(k+(r+2*k)),Nat.mod_lt _ (by omega)⟩ else 0) (n : ℕ) :
    wordAt s k n ≠ w := by
  let L := k+(r+2*k)
  have hL : 0 < L := by dsimp [L]; omega
  let q := n/L
  let a := n%L
  have aL : a < L := Nat.mod_lt _ hL
  have orig : L*q+a = n := Nat.div_add_mod n L
  have formula (j : Fin k) :
      s (n+j.val) = if active q then guardedDigit u c k (((a:ℤ)-2*k)+j.val) else 0 := by
    have jk := j.isLt
    rw [digits]
    by_cases same : a+j.val < L
    · have eq : n+j.val = (a+j.val) + L*q := by omega
      have divQ : (n+j.val)/L=q := by rw [eq,Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt same]; simp
      have modA : (n+j.val)%L=a+j.val := by rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt same]
      change (if active ((n+j.val)/L) then
        guardedDigit u c k ((((n+j.val)%L:ℕ):ℤ)-2*k) else 0) = _
      rw [divQ,modA]
      push_cast
      rw [show (a:ℤ)+j.val-2*k = (a:ℤ)-2*k+j.val by ring]
    · let b := a+j.val-L
      have lb : b<k := by dsimp [b]; omega
      have bL : b<L := by dsimp [L]; omega
      have eq : n+j.val = b+L*(q+1) := by rw [Nat.mul_succ]; dsimp [b]; omega
      have modA : (n+j.val)%L=b := by rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bL]
      have left₁ : ¬(0 ≤ (b:ℤ)-2*k ∧ (b:ℤ)-2*k < r) := by omega
      have left₂ : ¬(-(k:ℤ) ≤ (b:ℤ)-2*k ∧ (b:ℤ)-2*k < (r:ℤ)+k) := by omega
      have right₁ : ¬(0 ≤ (a:ℤ)-2*k+j.val ∧ (a:ℤ)-2*k+j.val < r) := by dsimp [L] at same; omega
      have right₂ : ¬(-(k:ℤ) ≤ (a:ℤ)-2*k+j.val ∧ (a:ℤ)-2*k+j.val < (r:ℤ)+k) := by dsimp [L] at same; omega
      change (if active ((n+j.val)/L) then guardedDigit u c k ((((n+j.val)%L:ℕ):ℤ)-2*k) else 0) = _
      rw [modA]
      simp only [guardedDigit,dif_neg left₁,if_neg left₂,dif_neg right₁,if_neg right₂,ite_self]
  intro hit
  by_cases act : active q
  · apply clean ((a:ℤ)-2*k)
    funext j
    exact ((if_pos act) ▸ formula j).symm.trans (congrFun hit j)
  · obtain ⟨j,hj⟩ := nonzero
    apply hj
    exact (congrFun hit j).symm.trans (by simpa [act] using formula j)

private def flipWord {l : ℕ} (v : Fin l → Fin 10) (i : Fin l) : Fin 10 := (v i).rev

private theorem avoid_flip_card (r k : ℕ) (w : Fin k → Fin 10) :
    (avoidingWords r k w).card = (avoidingWords r k (flipWord w)).card := by
  classical
  have le (v : Fin k → Fin 10) : (avoidingWords r k v).card ≤ (avoidingWords r k (flipWord v)).card := by
    apply card_le_card_of_injOn (@flipWord r)
    · intro u hu
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro j hj eq
      apply (mem_filter.mp hu).2 j hj
      funext z
      simpa [flipWord] using congrArg Fin.rev (congrFun eq z)
    · intro u _ v _ eq
      funext j
      simpa [flipWord] using congrArg Fin.rev (congrFun eq j)
  have invol : flipWord (flipWord w) = w := by funext i; simp [flipWord]
  exact Nat.le_antisymm (le w) (by simpa only [invol] using le (flipWord w))

private theorem exceptional_word_nonzero_lower (r k : ℕ) (hk : 0<k) (w : Fin k → Fin 10)
    (nonzero : ∃ j, w j≠0) :
    ∃ x : ℝ, 0<x ∧ x<1 ∧ Irrational x ∧ ∃ S : Finset ℕ,
      S.card=(avoidingWords r k w).card ∧ ∀ m∈S, 0<m ∧ m<10^(r+2*k) ∧
        ∀ n : ℕ, wordAt (realDigitStream ((m:ℝ)*x)) k n ≠ w := by
  classical
  have guards : ∀ i j : Fin 10, ∃ c : Fin 10, c≠0 ∧ i≠c ∧ j≠c := by decide +kernel
  obtain ⟨c,hc,first,last⟩ := guards (w ⟨0,hk⟩) (w ⟨k-1,by omega⟩)
  let P := r+2*k
  let L := k+P
  have hL : 0<L := by dsimp [L,P]; omega
  have hB : 3≤10^L := by
    have : 10^1 ≤ 10^L := Nat.pow_le_pow_right (by decide) hL
    omega
  let A := avoidingWords r k w
  let blocks := A.image (fun u => protectedBlock u c k)
  let S := blocks.image wordValue
  have exactSize : S.card=A.card := by
    rw [show S.card = blocks.card from card_image_of_injective _ (wordValue_injective P)]
    exact card_guarded_words c A
  have small : squareTail (10^L) 0 < 1 := by
    apply (squareTail_bounds _ _ hB).2.trans_lt
    have h : (3:ℝ)≤(↑(10^L : ℕ):ℝ) := by exact_mod_cast hB
    exact (div_lt_one (by linarith)).2 (by linarith)
  refine ⟨squareTail (10^L) 0,squareTail_pos _ _ hB,small,squareTail_irrational _ hB,S,exactSize,?_⟩
  intro m hm
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (show m∈blocks.image _ from hm)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (show v∈A.image _ from hv)
  let v := protectedBlock u c k
  have hd : v ⟨0,by omega⟩ = c := by
    have out : ¬(0 ≤ (0:ℤ)-k ∧ (0:ℤ)-k < r) := by omega
    have ins : -(k:ℤ) ≤ (0:ℤ)-k ∧ (0:ℤ)-k < (r:ℤ)+k := by omega
    change guardedDigit u c k ((0:ℤ)-k) = c
    simp only [guardedDigit,dif_neg out,if_pos ins]
  have hmpos := wordValue_pos_of_digit v ⟨0,by omega⟩ (hd ▸ hc)
  have bound := wordValue_lt_ten_pow v
  refine ⟨hmpos,bound,?_⟩
  have gap : (10:ℕ)^P < (10:ℕ)^L := Nat.pow_lt_pow_right (by decide) (by dsimp [L]; omega)
  have param : wordValue (paddedBlock u c k) < 10^L-1 := by
    rw [padded_value]
    change wordValue v < 10^P at bound
    change wordValue v < 10^L-1
    omega
  intro n
  apply padded_windows hk u c w nonzero (guarded_avoids hk w nonzero c first last u hu) _
    (fun j => LowerReal.squareBit j = 1) ?_ n
  intro j
  have source := square_marker_word (paddedBlock u c k) hL param j
  rw [padded_value] at source
  exact source

/-- At every scale the exact number A_w(r) of admissible r-words is attained
by distinct positive multipliers smaller than 10^(r+2k), all missing w from
the first fractional position of one positive irrational. -/
theorem exceptional_word_lower (r k : ℕ) (hk : 0<k) (w : Fin k → Fin 10) :
    ∃ x : ℝ, 0<x ∧ x<1 ∧ Irrational x ∧ ∃ S : Finset ℕ,
      S.card=(avoidingWords r k w).card ∧ ∀ m∈S, 0<m ∧ m<10^(r+2*k) ∧
        ∀ n : ℕ, wordAt (realDigitStream ((m:ℝ)*x)) k n ≠ w := by
  classical
  by_cases nonzero : ∃ j, w j ≠ 0
  · exact exceptional_word_nonzero_lower r k hk w nonzero
  · push_neg at nonzero
    have flipped : ∃ j, flipWord w j≠0 := by
      refine ⟨⟨0,hk⟩,?_⟩
      simp [flipWord,nonzero,Fin.rev]
    obtain ⟨x,hpos,hlt,irr,S,hcard,good⟩ :=
      exceptional_word_nonzero_lower r k hk (flipWord w) flipped
    refine ⟨1-x,by linarith,by linarith,by simpa using irr.natCast_sub 1,S,
      hcard.trans (avoid_flip_card r k w).symm,?_⟩
    intro m hm
    obtain ⟨mpos,msmall,miss⟩ := good m hm
    refine ⟨mpos,msmall,?_⟩
    intro n hit
    apply miss n
    funext j
    apply Fin.ext
    have zeroDigit : decimalDigit ((m:ℝ)*(1-x)) (n+j.val)=0 := by
      have e := congrArg Fin.val (congrFun hit j)
      simpa [wordAt,realDigitStream,nonzero] using e
    have digitEq (y : ℝ) (hy : 0≤y) : radixBlock 10 (n+j.val) 1 y = (decimalDigit y (n+j.val):ℤ) := by
      simpa [decimalDigit,decimalPrefix] using radixBlock_eq_prefix_mod 10 (n+j.val) 1 (by decide) y hy
    have flip := radixBlock_mul_one_sub (b:=10) (by decide) (n+j.val) 1 m mpos irr
    rw [digitEq _ (mul_nonneg (by positivity) (by linarith)),
        digitEq _ (mul_nonneg (by positivity) hpos.le),zeroDigit] at flip
    norm_num at flip
    change decimalDigit ((m:ℝ)*x) (n+j.val) = (flipWord w j).val
    simp [flipWord,nonzero,Fin.rev]
    omega

/-- Splitting off s trailing digits loses at most a factor 10^s in the
number of admissible words. -/
theorem avoidingWords_suffix_bound (r s k : ℕ) (w : Fin k → Fin 10) :
    (avoidingWords (r+s) k w).card ≤ 10^s*(avoidingWords r k w).card := by
  classical
  let split := fun (v : Fin (r+s) → Fin 10) =>
    ((fun i : Fin r => v ⟨i.val,by omega⟩),fun i : Fin s => v ⟨r+i.val,by omega⟩)
  have inj : Function.Injective split := by
    intro u v eq
    funext i
    have hi := i.isLt
    by_cases low : i.val < r
    · exact congrFun (congrArg Prod.fst eq) ⟨i.val,low⟩
    · let j : Fin s := ⟨i.val-r,by omega⟩
      have back : (⟨r+j.val,by have := j.isLt; omega⟩ : Fin (r+s)) = i := by
        apply Fin.ext
        dsimp [j]; omega
      have same := congrFun (congrArg Prod.snd eq) j
      change u ⟨r+j.val,_⟩ = v ⟨r+j.val,_⟩ at same
      rwa [back] at same
  let target := avoidingWords r k w ×ˢ (Finset.univ : Finset (Fin s → Fin 10))
  have h : (avoidingWords (r+s) k w).card ≤ target.card := by
    apply card_le_card_of_injOn split _ inj.injOn
    intro v hv
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
    intro j hj
    exact (mem_filter.mp hv).2 j (by omega)
  simpa [target,Fintype.card_fun,Nat.mul_comm] using h

/-- The lower construction measured on the same scale as the upper bound:
the only loss in the count is a factor at most 10^(2k). -/
theorem exceptional_word_lower_same_scale (n k : ℕ) (hk : 0<k) (scale : 2*k≤n)
    (w : Fin k → Fin 10) :
    ∃ x : ℝ, 0<x ∧ x<1 ∧ Irrational x ∧ ∃ S : Finset ℕ,
      (avoidingWords n k w).card ≤ 10^(2*k)*S.card ∧ ∀ m∈S, 0<m ∧ m<10^n ∧
        ∀ j : ℕ, wordAt (realDigitStream ((m:ℝ)*x)) k j ≠ w := by
  obtain ⟨x,pos,small,irr,S,card,avoid⟩ := exceptional_word_lower (n-2*k) k hk w
  have sum : n-2*k + 2*k = n := Nat.sub_add_cancel scale
  have h := avoidingWords_suffix_bound (n-2*k) (2*k) k w
  rw [sum,←card] at h
  rw [sum] at avoid
  exact ⟨x,pos,small,irr,S,h,avoid⟩

end
end DecimalBlocks
