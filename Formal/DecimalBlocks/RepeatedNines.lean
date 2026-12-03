import DecimalBlocks.DigitLowerBounds

namespace DecimalBlocks
noncomputable section

theorem decimalPrefix_dropPlaces (x : ℝ) (n j : ℕ) :
    decimalPrefix x (n+j)/10^j = decimalPrefix x n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,pow_succ',←Nat.div_div_eq_div_mul,decimalPrefix_succ_div]
    exact ih

/-- A word comprising only nines forces every position in it to be nine. -/
theorem digit_of_nines {x : ℝ} (hx : 0≤x) (n k i : ℕ)
    (hit : radixBlock 10 n k x = (10:ℤ)^k-1) (hi : n ≤ i) (hi' : i<n+k) :
    decimalDigit x i=9 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have last : radixBlock 10 (n+k) 1 x = (decimalDigit x (n+k) : ℤ) := by
      simpa [decimalDigit,decimalPrefix] using radixBlock_eq_prefix_mod 10 (n+k) 1 (by decide) x hx
    have parts : radixBlock 10 n (k+1) x =
        10*radixBlock 10 n k x + radixBlock 10 (n+k) 1 x := by
      unfold radixBlock
      rw [pow_succ]; simp only [Nat.add_assoc,pow_one,Nat.cast_ofNat]
      ring
    have small : decimalDigit x (n+k)<10 := Nat.mod_lt _ (by decide)
    rw [parts,last,pow_succ] at hit
    by_cases eq : i=n+k
    · subst i; omega
    · exact ih (by omega) (by omega)

theorem squareBlock_prefix (L t s : ℕ) (hB : 3≤10^L) (ht : t<10^L-1) :
    ∃ q : ℕ, decimalPrefix ((t:ℝ)*squareTail (10^L) 0) (L*(s+1)) =
      10^L*(t*q) + t*LowerReal.squareBit s := by
  let B := 10^L
  obtain ⟨q,hq⟩ := squareTail_prefix B s hB
  have shift := squareTail_shift B s hB
  refine ⟨q,?_⟩
  have hbR : (1:ℝ)<B := by exact_mod_cast (show 1<B by omega)
  have htR : (t:ℝ)<(B:ℝ)-1 := by
    have : t+1<B := by dsimp [B]; omega
    exact sub_lt_iff_lt_add'.mp (by linarith [show (t:ℝ)+1<(B:ℝ) by exact_mod_cast this])
  have hb := (squareTail_bounds B (s+1) hB).2
  have hnon : 0 ≤ (t:ℝ)*squareTail B (s+1) :=
    mul_nonneg (by positivity) (squareTail_bounds B _ hB).1
  have small : (t:ℝ)*squareTail B (s+1) < 1 := by
    calc _ ≤ (t:ℝ)*(1/((B:ℝ)-1)) := mul_le_mul_of_nonneg_left hb (by positivity)
         _ = (t:ℝ)/((B:ℝ)-1) := by ring
         _ < _ := (div_lt_one (by linarith)).mpr htR
  have castB : (10:ℝ)^L = (B:ℝ) := by simp [B]
  have split : (10:ℝ)^(L*(s+1))*((t:ℝ)*squareTail B 0) =
      ((B*(t*q)+t*LowerReal.squareBit s:ℕ):ℝ) + t*squareTail B (s+1) := by
    rw [pow_mul,castB,pow_succ]
    push_cast
    calc _ = (t:ℝ)*B*((B:ℝ)^s*squareTail B 0) := by ring
         _ = _ := by rw [hq]; linear_combination (t:ℝ)*shift
  unfold decimalPrefix
  change ⌊(10:ℝ)^(L*(s+1))*((t:ℝ)*squareTail B 0)⌋₊ = B*(t*q)+t*LowerReal.squareBit s
  rw [split,add_comm,Nat.floor_add_natCast hnon]
  have hz : ⌊(t:ℝ)*squareTail B (s+1)⌋₊=0 :=
    (Nat.floor_eq_iff hnon).mpr ⟨by simpa using hnon,by simpa using small⟩
  simp [hz]

/-- The explicitly square-marked multiples of 125 have no run of k nines
before multiplier 8(10^k-1), including runs that cross block boundaries. -/
theorem squareTail_avoids_repeated_nines (k m : ℕ) (hk : 0<k)
    (hm : m < 8*(10^k-1)) (n : ℕ) :
    radixBlock 10 n k ((m:ℝ)*(125*squareTail (10^(k+3)) 0)) ≠ (10:ℤ)^k-1 := by
  let L := k+3
  let C := 10^k
  let B := 10^L
  let s := n/L
  let X : ℝ := ((125*m:ℕ):ℝ)*squareTail B 0
  have hp : B=1000*C := by dsimp [B,L,C]; rw [pow_add]; omega
  have Cpos : 0<C := Nat.pow_pos (by decide)
  have hB : 3≤B := by omega
  change m<8*(C-1) at hm
  have size : 125*m<B-1 := by omega
  obtain ⟨q,hq⟩ := squareBlock_prefix L (125*m) s hB size
  change decimalPrefix X (L*(s+1)) = B*(125*m*q)+125*m*LowerReal.squareBit s at hq
  let v := m*LowerReal.squareBit s
  have hv : v≤m := by
    have h : LowerReal.squareBit s ≤ 1 := by
      classical
      unfold LowerReal.squareBit
      split <;> omega
    simpa [v] using Nat.mul_le_mul_left m h
  let Q := C*(125*m*q)
  have hq' : decimalPrefix X (L*(s+1)) = 1000*Q+125*v := by
    rw [hq,hp]; dsimp [v,Q]; ring
  have eqX : (m:ℝ)*(125*squareTail (10^(k+3)) 0)=X := by
    dsimp [X,B,L]; push_cast; ring
  rw [eqX]
  have hX : 0≤X := mul_nonneg (by positivity) (squareTail_bounds B 0 hB).1
  let r := n%L
  have hr : r<L := Nat.mod_lt _ (by dsimp [L]; omega)
  have hn : n=L*s+r := (Nat.div_add_mod n L).symm
  by_cases first : r=0
  · have idx : n+k+3=L*(s+1) := by rw [hn,first,Nat.mul_succ]; dsimp [L]; omega
    have pre := decimalPrefix_dropPlaces X (n+k) 3
    rw [idx,hq'] at pre
    rw [radixBlock_eq_prefix_mod 10 n k (by decide) X hX]
    change ((decimalPrefix X (n+k)%C:ℕ):ℤ) ≠ _
    rw [←pre]
    have high : (1000*Q+125*v)/10^3 = Q+125*v/1000 := by norm_num; omega
    rw [high,show Q+125*v/1000 = 125*v/1000+C*(125*m*q) by dsimp [Q]; omega,
        Nat.add_mul_mod_self_left]
    have hsmall : 125*v/1000 < C-1 := by omega
    have hz : 125*v/1000%C = 125*v/1000 := Nat.mod_eq_of_lt (by omega)
    rw [hz]
    have hc : (C:ℤ) = (10:ℤ)^k := by simp [C]
    omega
  · let i := L*s + max r k
    have rle : max r k ≤ k+2 := by dsimp [L] at hr; omega
    have iLow : n ≤ i := by dsimp [i]; omega
    have iHigh : i<n+k := by dsimp [i]; omega
    let j := k+2-max r k
    have jlow : j<3 := by dsimp [j]; omega
    have idx : i+1+j=L*(s+1) := by
      rw [Nat.mul_succ]; change L*s+max r k+1+(k+2-max r k)=L*s+(k+3); omega
    have pre := decimalPrefix_dropPlaces X (i+1) j
    rw [idx,hq'] at pre
    intro hit
    have hd := digit_of_nines hX n k i hit iLow iHigh
    change decimalPrefix X (i+1)%10=9 at hd
    rw [←pre] at hd
    have cases : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases cases with h|h|h <;> rw [h] at hd <;> norm_num at hd <;> omega

theorem repeated_nines_lower (k M : ℕ) (hk : 0<k) (hM : M < 8*(10^k-1)) :
    ¬UniformBlockBound 10 k ((10:ℤ)^k-1) M := by
  let B := 10^(k+3)
  have hB : 3≤B := by
    have h : 1≤10^k := Nat.one_le_pow _ _ (by decide)
    dsimp [B]; rw [pow_add]; omega
  let x : ℝ := 125*squareTail B 0
  have hi : Irrational x := by simpa [x] using
    (squareTail_irrational B hB).natCast_mul (m:=125) (by decide)
  intro all
  obtain ⟨m,_,h,occ⟩ := all x hi
  obtain ⟨n,_,hit⟩ := occ 0
  exact squareTail_avoids_repeated_nines k m hk (lt_of_le_of_lt h hM) n hit

theorem repeated_zeros_lower (k M : ℕ) (hk : 0<k) (hM : M < 8*(10^k-1)) :
    ¬UniformBlockBound 10 k 0 M := by
  intro hz
  have hn := (uniformBlockBound_complement_iff (b:=10) (by decide) k M 0).mp hz
  exact repeated_nines_lower k M hk hM (by simpa using hn)

end
end DecimalBlocks
