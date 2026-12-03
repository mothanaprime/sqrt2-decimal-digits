import DecimalBlocks.RatioCylinder
import DecimalBlocks.ExtraForbiddenWord

namespace DecimalBlocks.IsolatedClusters
open Finset Filter RatioWitness TwoMarkers ExtraForbiddenWord
open scoped Topology

/-- Arbitrarily late copies of the integer b, padded on both sides by
arbitrarily many zeros. The leading padding belongs to the L-digit block. -/
def HasIsolatedBlock (x : ℝ) (b : ℕ) : Prop :=
  ∀ N k : ℕ, ∃ L ≥ k, ∃ n ≥ N, wordValue (wordAt (realDigitStream x) L n)=b ∧
    ∀ i : ℕ, n+L ≤ i → i < n+L+L → decimalDigit x i=0

theorem isolated_block_reads {x : ℝ} (hx : 0≤x) {b : ℕ} (iso : HasIsolatedBlock x b)
    {m : ℕ} (avoid : ∀ᶠ n : ℕ in atTop, decimalDigit ((m:ℝ)*x) n ≠ 7) :
    SevenFree (m*b) := by
  by_contra hit
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max m (m*b)) (by decide : (1:ℕ)<10)
  obtain ⟨N,cut⟩ := eventually_atTop.mp avoid
  obtain ⟨L,hL,n,hn,head,tail⟩ := iso N k
  have grow := Nat.pow_le_pow_right (by decide : 0<10) hL
  have val := mul_block_after_zeros x hx m n L b (by omega) (by omega) head tail
  obtain ⟨i,hi⟩ := seven_in_word L (m*b) _ val hit
  exact cut (n+i.val) (by omega) (congrArg Fin.val hi)

private def w : Fin 4 → Fin 10 := ![3,0,4,0]

private theorem w_clean : ∀ i, w i≠7 := by decide +kernel

/-- Reading 3040 confines the scaled tail to [30.704,30.7141). -/
private theorem hit3040 {y : ℝ} (hy : 0≤y) (j : ℕ)
    (hit : wordAt (realDigitStream y) 4 j=w) : decimalDigit (101*y) j=7 := by
  have read := wordValue_digits y hy j 4
  rw [hit,show wordValue w=3040 by decide +kernel,radixBlock_eq_floor_fract] at read
  let z := Int.fract ((10:ℝ)^j*y)
  have interval : (3040:ℝ) ≤ 10000*z ∧ 10000*z < 3041 := by
    have h := Int.floor_eq_iff.mp read.symm
    norm_num at h
    exact h
  have hfloor : ⌊101*z⌋=(30:ℤ) := Int.floor_eq_iff.mpr (by
    constructor <;> norm_num <;> linarith only [interval.1,interval.2])
  have block := (radixBlock_mul_eq_iff_tail 10 j 1 (by decide) 101 7 y).mpr (by
    change (7:ℝ)/10^1 ≤ Int.fract (101*z) ∧ Int.fract (101*z)<(7+1)/10^1
    rw [Int.fract,hfloor]
    constructor <;> norm_num <;> linarith only [interval.1,interval.2])
  norm_num at block
  have cast : ((decimalDigit (101*y) j : ℕ):ℤ) = 7 := by
    rw [radixBlock_eq_prefix_mod 10 j 1 (by decide) (101*y) (by positivity)] at block
    simpa [decimalDigit,decimalPrefix] using block
  exact_mod_cast cast

private theorem suffix_avoids_forcing {K : ℕ} (v : Fin K → Fin 10) (c r n : ℕ)
    (force : ∀ y : ℝ, 0≤y → ∀ j, wordAt (realDigitStream y) K j=v →
      ∃ z<K, decimalDigit ((c:ℝ)*y) (j+z)=7)
    (one : SevenFree n) (more : SevenFree (c*n)) :
    suffixWord r n ∈ allowedWords r v := by
  classical
  have clean (t : ℕ) (h : SevenFree t) (j : ℕ) (hj : j<r) : decimalDigit (scaled r t) j ≠ 7 := by
    rw [scaled_digit _ _ _ hj]
    exact h _
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · intro j hj eq
    have subword : wordAt (realDigitStream (scaled r n)) K j=v := by
      funext i
      simpa [suffixWord,wordAt] using congrFun eq i
    have hy : 0≤scaled r n := by dsimp [scaled]; positivity
    obtain ⟨z,hz,hit⟩ := force _ hy j subword
    have mul : (c:ℝ)*scaled r n=scaled r (c*n) := by simp [scaled]; ring
    rw [mul] at hit
    exact clean (c*n) more (j+z) (by omega) hit
  · intro i eq
    apply clean n one i.val i.isLt
    simpa [suffixWord,wordAt,realDigitStream] using congrArg Fin.val eq

private theorem suffix_count (b a r : ℕ) (hb : 0<b) (S : Finset ℕ)
    (W : Finset (Fin r → Fin 10)) (short : ∀ i∈S, i<10^r)
    (accepted : ∀ i∈S, suffixWord r (b*(a+i)) ∈ W) : S.card ≤ b*W.card := by
  classical
  let H := 10^r
  have hp : 0<H := by dsimp [H]; positivity
  let pack (i : ℕ) := (b*i/H,suffixWord r (b*(a+i)))
  have count : S.card ≤ ((range b) ×ˢ W).card := by
    apply card_le_card_of_injOn pack
    · intro i hi
      have inH : i<H := short i hi
      exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr
        (Nat.mul_lt_mul_of_pos_left inH hb)), accepted i hi⟩
    · intro i _ j _ eq
      have div := congrArg Prod.fst eq
      change b*i/H=b*j/H at div
      have e := congrArg wordValue (congrArg Prod.snd eq)
      change wordValue (suffixWord r (b*(a+i)))=wordValue (suffixWord r (b*(a+j))) at e
      simp only [suffixWord_value,Nat.mul_add] at e
      have eq' : b*i ≡ b*j [MOD H] := Nat.ModEq.add_left_cancel' (b*a) e
      change b*i%H=b*j%H at eq'
      have h := Nat.mod_add_div (b*i) H
      rw [div,eq',Nat.mod_add_div] at h
      exact Nat.eq_of_mul_eq_mul_left hb h.symm
  simpa only [card_product,card_range] using count

private theorem isolated_words {x : ℝ} (hx : 0≤x) {b c K : ℕ} (hb : 0<b)
    (one : HasIsolatedBlock x b) (two : HasIsolatedBlock x (b*c)) (v : Fin K → Fin 10)
    (force : ∀ y : ℝ, 0≤y → ∀ j, wordAt (realDigitStream y) K j=v →
      ∃ z<K, decimalDigit ((c:ℝ)*y) (j+z)=7)
    (a r : ℕ) (S : Finset ℕ) (short : ∀ i∈S, i<10^r)
    (bad : ∀ i∈S, ∀ᶠ n : ℕ in atTop, decimalDigit (((a+i:ℕ):ℝ)*x) n≠7) :
    S.card ≤ b*(allowedWords r v).card := by
  apply suffix_count b a r hb S _ short
  intro i hi
  apply suffix_avoids_forcing v c r _ force
  · simpa only [Nat.mul_comm b] using isolated_block_reads hx one (bad i hi)
  · simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using
      isolated_block_reads hx two (bad i hi)

/-- An integer ratio other than a decimal shift supplies an extra forbidden word
of length K, uniform in the real number and the interval of multipliers. -/
theorem isolated_ratio_windows (b c : ℕ) (hb : 0<b) (hc : 0<c)
    (nonshift : ∀ j : ℕ, c≠10^j) :
    ∃ K>0, ∀ {x : ℝ}, 0≤x → HasIsolatedBlock x b → HasIsolatedBlock x (b*c) →
      ∀ (a r : ℕ) (S : Finset ℕ), (∀ i∈S, i<10^r) →
      (∀ i∈S, ∀ᶠ n : ℕ in atTop, decimalDigit (((a+i:ℕ):ℝ)*x) n≠7) →
      S.card ≤ b*((9^K-1)^(r/K)*9^(r%K)) := by
  obtain ⟨K,v,hK,clean,force⟩ := exists_forcing_word c hc nonshift
  refine ⟨K,hK,?_⟩
  intro x hx one two a r S short bad
  exact (isolated_words hx hb one two v force a r S short bad).trans
    (Nat.mul_le_mul_left b (allowedWords_card r v hK clean))

/-- The entire exceptional set in a moving window has size o(9^r) whenever
the two isolated blocks have a positive integer ratio other than a power of 10. -/
theorem isolated_ratio_little_o (b c : ℕ) (hb : 0<b) (hc : 0<c)
    (nonshift : ∀ j : ℕ, c≠10^j) (ε : ℝ) (hε : 0<ε) :
    ∃ R : ℕ, ∀ r≥R, ∀ {x : ℝ}, 0≤x → HasIsolatedBlock x b → HasIsolatedBlock x (b*c) →
      ∀ (a : ℕ) (S : Finset ℕ), (∀ i∈S, i<10^r) →
      (∀ i∈S, ∀ᶠ n : ℕ in atTop, decimalDigit (((a+i:ℕ):ℝ)*x) n≠7) →
      (S.card:ℝ) < ε*9^r := by
  obtain ⟨K,v,hK,clean,force⟩ := exists_forcing_word c hc nonshift
  have lim := (allowedWords_ratio_zero v hK clean).const_mul (b:ℝ)
  have lim' : Tendsto (fun r : ℕ => (b:ℝ)*(((allowedWords r v).card:ℝ)/9^r))
      atTop (𝓝 0) := by simpa using lim
  obtain ⟨R,hR⟩ := eventually_atTop.mp (lim'.eventually_lt_const hε)
  refine ⟨R,fun r hr x hx one two a S short bad => ?_⟩
  have h := hR r hr
  rw [←mul_div_assoc] at h
  have ub : (S.card:ℝ) ≤ (b:ℝ)*((allowedWords r v).card:ℝ) := by
    exact_mod_cast isolated_words hx hb one two v force a r S short bad
  exact ub.trans_lt ((div_lt_iff₀ (by positivity)).mp h)

private theorem exceptional_words {x : ℝ} (hx : 0≤x)
    (one : HasIsolatedBlock x 2) (two : HasIsolatedBlock x 202)
    (a r : ℕ) (S : Finset ℕ) (short : ∀ i∈S, i<10^r)
    (bad : ∀ i∈S, ∀ᶠ n : ℕ in atTop, decimalDigit (((a+i:ℕ):ℝ)*x) n≠7) :
    S.card ≤ 2*(allowedWords r w).card := by
  apply isolated_words (c:=101) hx (by decide) one two w _ a r S short bad
  intro y hy j hit
  exact ⟨0,by decide,by simpa using hit3040 hy j hit⟩

theorem exceptional_2_202_windows {x : ℝ} (hx : 0≤x)
    (one : HasIsolatedBlock x 2) (two : HasIsolatedBlock x 202)
    (a r : ℕ) (S : Finset ℕ) (short : ∀ i∈S, i<10^r)
    (bad : ∀ i∈S, ∀ᶠ n : ℕ in atTop, decimalDigit (((a+i:ℕ):ℝ)*x) n≠7) :
    S.card ≤ 2*6560^(r/4)*9^(r%4) := by
  have h := allowedWords_card r w (by decide) w_clean
  change (allowedWords r w).card ≤ 6560^(r/4)*9^(r%4) at h
  simpa only [Nat.mul_assoc] using (exceptional_words hx one two a r S short bad).trans (Nat.mul_le_mul_left 2 h)

theorem exceptional_2_202_little_o (ε : ℝ) (hε : 0<ε) :
    ∃ R : ℕ, ∀ r≥R, ∀ {x : ℝ}, 0≤x → HasIsolatedBlock x 2 → HasIsolatedBlock x 202 →
      ∀ (a : ℕ) (S : Finset ℕ), (∀ i∈S, i<10^r) →
      (∀ i∈S, ∀ᶠ n : ℕ in atTop, decimalDigit (((a+i:ℕ):ℝ)*x) n≠7) →
      (S.card:ℝ) < ε*9^r := by
  have lim := (allowedWords_ratio_zero w (by decide) w_clean).const_mul (2:ℝ)
  have lim' : Tendsto (fun r : ℕ => 2*(((allowedWords r w).card:ℝ)/9^r))
      atTop (𝓝 0) := by simpa using lim
  obtain ⟨R,hR⟩ := eventually_atTop.mp (lim'.eventually_lt_const hε)
  refine ⟨R,fun r hr x hx one two a S short bad => ?_⟩
  have h := hR r hr
  rw [←mul_div_assoc] at h
  have ub : (S.card:ℝ) ≤ 2*((allowedWords r w).card:ℝ) := by
    exact_mod_cast exceptional_words hx one two a r S short bad
  exact ub.trans_lt ((div_lt_iff₀ (by positivity)).mp h)

end DecimalBlocks.IsolatedClusters
