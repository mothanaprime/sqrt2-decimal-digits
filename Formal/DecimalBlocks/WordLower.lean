import DecimalBlocks.RepeatedNines

namespace DecimalBlocks
noncomputable section

/-- Remove trailing decimal zeroes; leading zeros have already been dropped by
the integer representation. The all-zero word has value zero. -/
def zeroTrimValue (v : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ u : ℕ, ∃ j : ℕ, v=u*10^j from ⟨v,0,by simp⟩)

theorem zeroTrimValue_le {v u : ℕ} (j : ℕ) (h : v=u*10^j) : zeroTrimValue v ≤ u := by
  classical
  unfold zeroTrimValue
  exact Nat.find_min' _ ⟨j,h⟩

theorem zeroTrimValue_spec (v : ℕ) : ∃ j : ℕ, v=zeroTrimValue v*10^j := by
  classical
  unfold zeroTrimValue
  exact Nat.find_spec (show ∃ u : ℕ, ∃ j : ℕ, v=u*10^j from ⟨v,0,by simp⟩)

theorem zeroTrimValue_eq_of_not_dvd {v : ℕ} (nonzeroDigit : ¬10 ∣ v) :
    zeroTrimValue v = v := by
  obtain ⟨j,h⟩ := zeroTrimValue_spec v
  cases j with
  | zero => simpa using h.symm
  | succ j =>
    exfalso
    apply nonzeroDigit
    exact ⟨zeroTrimValue v*10^j,by nth_rw 1 [h]; rw [pow_succ]; ring⟩

theorem zeroTrimValue_not_dvd {v : ℕ} (hv : 0<v) : ¬10 ∣ zeroTrimValue v := by
  obtain ⟨j,h⟩ := zeroTrimValue_spec v
  rintro ⟨t,ht⟩
  have eq : v=t*10^(j+1) := by nth_rw 1 [h]; rw [ht,pow_succ]; ring
  have low := zeroTrimValue_le _ eq
  have pos : t≠0 := by rintro rfl; simp at eq; omega
  omega

private theorem readBeforeEnd (X : ℝ) (n j A Q v : ℕ)
    (h : decimalPrefix X (n+j) = (10^j*A)*Q+v) :
    decimalPrefix X n = A*Q+v/10^j := by
  rw [←decimalPrefix_dropPlaces X n j,h,Nat.mul_assoc,Nat.mul_add_div (by positivity)]

/-- Every k-digit window of a small multiple of the square-marker expansion
has value u times a power of ten, where u is at most the multiplier. -/
theorem squareTail_window_core (k m : ℕ) (hk : 0<k) (hm : m<10^k) (n : ℕ) :
    ∃ u j : ℕ, u≤m ∧
      radixBlock 10 n k ((m:ℝ)*squareTail (10^(2*k)) 0) = ((u*10^j:ℕ):ℤ) := by
  let L := 2*k
  let C := 10^k
  let B := 10^L
  let X := (m:ℝ)*squareTail B 0
  have Cmin : 10≤C := by
    change 10≤10^k
    simpa using (Nat.pow_le_pow_right (by decide : 0<10) hk : 10^1≤10^k)
  have Bsq : B=C*C := by dsimp [B,L,C]; rw [two_mul,pow_add]
  change m<C at hm
  have hB : 3≤B := by nlinarith [Bsq]
  have hCB : 2*C≤B := Bsq ▸ Nat.mul_le_mul_right C (by omega)
  have hsize : m<B-1 := by omega
  have hx : 0≤X := mul_nonneg (by positivity) (squareTail_bounds B 0 hB).1
  have aligned (s : ℕ) : ∃ v : ℕ, v≤m ∧
      decimalPrefix X (L*(s+1)) = B*decimalPrefix X (L*s)+v := by
    obtain ⟨q,h⟩ := squareBlock_prefix L m s hB hsize
    let v := m*LowerReal.squareBit s
    have bit : LowerReal.squareBit s ≤ 1 := by
      classical
      unfold LowerReal.squareBit
      split <;> omega
    have hv : v≤m := by simpa [v] using Nat.mul_le_mul_left m bit
    change decimalPrefix X (L*(s+1)) = B*(m*q)+v at h
    have pf :=  decimalPrefix_dropPlaces X (L*s) L
    rw [←Nat.mul_succ,h] at pf
    change (B*(m*q)+v)/B = decimalPrefix X (L*s) at pf
    rw [Nat.mul_add_div (by omega : 0<B),Nat.div_eq_of_lt (by omega : v<B),Nat.add_zero] at pf
    exact ⟨v,hv,by rw [h,←pf]⟩
  let s := n/L
  let r := n%L
  have hn : n=L*s+r := (Nat.div_add_mod n L).symm
  have rlt : r<L := Nat.mod_lt _ (by dsimp [L]; omega)
  obtain ⟨v,hv,he⟩ := aligned s
  change ∃ u j : ℕ, u≤m ∧ radixBlock 10 n k X=((u*10^j:ℕ):ℤ)
  rw [radixBlock_eq_prefix_mod 10 n k (by decide) X hx]
  change ∃ u j : ℕ, u≤m ∧ ((decimalPrefix X (n+k)%C:ℕ):ℤ) = ((u*10^j:ℕ):ℤ)
  by_cases same : r≤k
  · let h := k-r
    have split : C=10^h*10^r := by
      dsimp [C]; rw [←pow_add]; congr 1; dsimp [h]; omega
    have bf : B=10^h*(10^r*C) := by
      calc B = C*C := Bsq
           _ = (10^h*10^r)*C := congrArg (·*C) split
           _ = _ := by ring
    have ee : n+k+h=L*(s+1) := by rw [hn,Nat.mul_succ]; dsimp [L,h]; omega
    have mid := readBeforeEnd X (n+k) h (10^r*C) (decimalPrefix X (L*s)) v
      (by rw [ee,he,bf])
    have modform : decimalPrefix X (n+k)%C = v/10^h := by
      rw [mid,show (10^r*C)*decimalPrefix X (L*s)+v/10^h =
            v/10^h+C*(10^r*decimalPrefix X (L*s)) by ring,Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self ..) (lt_of_le_of_lt hv hm))
    exact ⟨v/10^h,0,(Nat.div_le_self ..).trans hv,by simp [modform]⟩
  · let j := r-k
    have jle : j≤k := by dsimp [j,L] at *; omega
    let h := L-j
    let f := 10^(k-j)
    have cf : C=10^j*f := by dsimp [C,f]; rw [←pow_add]; congr 1; omega
    have bf : B=10^h*10^j := by dsimp [B,h]; rw [←pow_add]; congr 1; dsimp [L]; omega
    have fB : B=f*(10^j*C) := by
      calc B = C*C := Bsq
           _ = (10^j*f)*C := congrArg (·*C) cf
           _ = _ := by ring
    obtain ⟨v',hv',next⟩ := aligned (s+1)
    have ee : n+k+h=L*((s+1)+1) := by
      rw [hn,Nat.mul_succ,Nat.mul_succ]; dsimp [L,h,j]; omega
    have mid := readBeforeEnd X (n+k) h (10^j) (decimalPrefix X (L*(s+1))) v'
      (by rw [ee,next,bf])
    have hlarge : C≤10^h := Nat.pow_le_pow_right (by decide) (show k≤h by dsimp [h,L]; omega)
    rw [Nat.div_eq_of_lt (by omega : v'<10^h),Nat.add_zero] at mid
    have low : decimalPrefix X (L*(s+1))%f=v%f := by
      rw [he,fB,show (f*(10^j*C))*decimalPrefix X (L*s)+v =
           v+f*((10^j*C)*decimalPrefix X (L*s)) by ring,Nat.add_mul_mod_self_left]
    have modform : decimalPrefix X (n+k)%C=10^j*(v%f) := by
      rw [mid,cf,Nat.mul_mod_mul_left,low]
    exact ⟨v%f,j,(Nat.mod_le ..).trans hv,by rw [modform,Nat.mul_comm]⟩

/-- If all positive multipliers up to M are smaller than the nonzero core
of the target word, one explicit irrational defeats that bound. -/
theorem zero_trim_lower (k v M : ℕ) (hk : 0<k) (hv : v<10^k)
    (hM : M<zeroTrimValue v) : ¬UniformBlockBound 10 k (v:ℤ) M := by
  have tr : zeroTrimValue v≤v := zeroTrimValue_le 0 (by simp)
  have hB : 3≤10^(2*k) := by
    have h := Nat.pow_le_pow_right (by decide : 0<10) (show 1≤2*k by omega)
    norm_num at h ⊢; omega
  let x := squareTail (10^(2*k)) 0
  intro all
  obtain ⟨m,_,hm,occ⟩ := all x (squareTail_irrational _ hB)
  obtain ⟨n,_,hit⟩ := occ 0
  obtain ⟨u,j,hu,hread⟩ := squareTail_window_core k m hk (by omega) n
  change radixBlock 10 n k ((m:ℝ)*x) = ((u*10^j:ℕ):ℤ) at hread
  have eq : v=u*10^j := by exact_mod_cast (hit.symm.trans hread)
  have h := zeroTrimValue_le j eq
  omega

/-- Complement symmetry supplies a lower bound for every target, including
those with leading or trailing zeroes or nines. -/
theorem word_core_lower (k v M : ℕ) (hk : 0<k) (hv : v<10^k)
    (hM : M<max (zeroTrimValue v) (zeroTrimValue (10^k-1-v))) :
    ¬UniformBlockBound 10 k (v:ℤ) M := by
  rcases lt_max_iff.mp hM with h|h
  · exact zero_trim_lower k v M hk hv h
  · have cp : 10^k-1-v<10^k := by omega
    have diff : (((10^k-1-v:ℕ):ℤ))=(10:ℤ)^k-1-v := by
      have hpos : 0 < 10^k := by positivity
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast; ring
    intro all
    apply zero_trim_lower k (10^k-1-v) M hk cp h
    rw [diff]
    exact (uniformBlockBound_complement_iff (b:=10) (by decide) k M v).mp all

private theorem complement_size (k x y c : ℕ) (sum : x+y+1=10^k)
    (small : zeroTrimValue x≤c) (other : y≤c) :
    10^k ≤ (c+1)^2 := by
  by_cases zero : x=0
  · rw [←sum,zero,Nat.zero_add]
    nlinarith
  obtain ⟨j,h⟩ := zeroTrimValue_spec x
  have pos : 0<zeroTrimValue x := by
    by_contra! bad
    have h0 : zeroTrimValue x=0 := by omega
    rw [h0,Nat.zero_mul] at h
    exact zero h
  have hD : 10^j≤x := by
    calc 10^j = 1*10^j := by simp
         _ ≤ zeroTrimValue x*10^j := Nat.mul_le_mul_right _ pos
         _ = _ := h.symm
  have hj : j≤k := by
    exact (Nat.pow_le_pow_iff_right (by decide : 1<10)).mp (by omega)
  have divX : 10^j ∣ x := ⟨zeroTrimValue x,by nth_rw 1 [h]; ring⟩
  have divY : 10^j ∣ y+1 := (Nat.dvd_add_iff_right divX).mpr
    (by rw [←Nat.add_assoc,sum]; exact Nat.pow_dvd_pow 10 hj)
  have lim := Nat.le_of_dvd (Nat.succ_pos y) divY
  have prod := Nat.mul_le_mul small (show 10^j≤c+1 by omega)
  calc 10^k = x+y+1 := sum.symm
       _ ≤ c*(c+1)+c+1 := by omega
       _ = _ := by ring

/-- An explicit lower bound independent of the digits: every admissible M
satisfies (M+1)^2 ≥ 10^k, for every k-digit word. -/
theorem square_lower_for_every_word (k v M : ℕ) (hk : 0<k) (hv : v<10^k)
    (good : UniformBlockBound 10 k (v:ℤ) M) : 10^k ≤ (M+1)^2 := by
  let y := 10^k-1-v
  have sum : v+y+1=10^k := by dsimp [y]; omega
  have low : max (zeroTrimValue v) (zeroTrimValue y) ≤ M := by
    by_contra! h
    exact word_core_lower k v M hk hv h good
  obtain ⟨loV,loY⟩ := max_le_iff.mp low
  have either : ¬10∣v ∨ ¬10∣y := by
    have divides : 10 ∣ 10^k := by simpa using Nat.pow_dvd_pow 10 (show 1≤k by omega)
    obtain ⟨j,hj⟩ := divides
    by_contra! both
    obtain ⟨a,ha⟩ := both.1
    obtain ⟨b,hb⟩ := both.2
    omega
  rcases either with h|h
  · rw [zeroTrimValue_eq_of_not_dvd h] at loV
    exact complement_size k y v M (by omega) loY loV
  · rw [zeroTrimValue_eq_of_not_dvd h] at loY
    exact complement_size k v y M sum loV loY

/-- If the two endpoint digits are both nonzero, or are both different
from nine, the threshold is at least a tenth of the number of k-digit words. -/
theorem word_lower_of_endpoints (k v M : ℕ) (hk : 0<k) (hv : v<10^k)
    (ends : (10^(k-1) ≤ v ∧ ¬10 ∣ v) ∨
      (10^(k-1) ≤ 10^k-1-v ∧ ¬10 ∣ (10^k-1-v)))
    (good : UniformBlockBound 10 k (v:ℤ) M) : 10^(k-1) ≤ M := by
  have cap : max (zeroTrimValue v) (zeroTrimValue (10^k-1-v)) ≤ M := by
    by_contra! h
    exact word_core_lower k v M hk hv h good
  obtain ⟨first,second⟩ := max_le_iff.mp cap
  rcases ends with ⟨lo,unit⟩ | ⟨lo,unit⟩
  · rw [zeroTrimValue_eq_of_not_dvd unit] at first
    exact lo.trans first
  · rw [zeroTrimValue_eq_of_not_dvd unit] at second
    exact lo.trans second

end
end DecimalBlocks
