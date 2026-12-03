import DecimalBlocks.RepeatedNines
import DecimalBlocks.WordValue

namespace DecimalBlocks
noncomputable section

theorem wordValue_lt_ten_pow {r : ℕ} (w : Fin r → Fin 10) : wordValue w < 10^r := by
  induction r with
  | zero => simp [wordValue]
  | succ r ih =>
    have h := ih (fun j => w j.castSucc)
    have last := (w (Fin.last r)).isLt
    simp only [wordValue,pow_succ]
    omega

/-- Each digit of a multiple of the marker real belongs to the current
fixed-width block. In an occupied block it is the corresponding digit of
the multiplier; all empty blocks have value zero. -/
theorem square_marker_digit (L m : ℕ) (hL : 0<L) (hB : 3≤10^L)
    (hm : m<10^L-1) (n : ℕ) :
    decimalDigit ((m:ℝ)*squareTail (10^L) 0) n =
      (m*LowerReal.squareBit (n/L))/10^(L-1-n%L)%10 := by
  let s := n/L
  let i := n%L
  let j := L-1-i
  have ilt : i<L := Nat.mod_lt _ hL
  have hin : L*s+i=n := Nat.div_add_mod _ _
  have cut : n+1+j=L*(s+1) := by rw [Nat.mul_succ]; dsimp [j]; omega
  have hpow : 10^L=10^j*(10^(i+1)) := by
    rw [←pow_add]; congr 1; dsimp [j]; omega
  obtain ⟨q,h⟩ := squareBlock_prefix L m s hB hm
  unfold decimalDigit
  rw [←decimalPrefix_dropPlaces _ (n+1) j,cut,h,hpow,Nat.mul_assoc,
    Nat.mul_add_div (by positivity)]
  rw [pow_succ',Nat.mul_assoc,show 10*(10^i*(m*q))+m*LowerReal.squareBit s/10^j =
    m*LowerReal.squareBit s/10^j+10*(10^i*(m*q)) by omega,Nat.add_mul_mod_self_left]

/-- Taking a digit from the right in the integer value of an L-letter word
returns the corresponding letter, including leading zeroes. -/
theorem wordValue_digit {L : ℕ} (v : Fin L → Fin 10) (i : Fin L) :
    wordValue v / 10^(L-1-i.val) % 10 = (v i).val := by
  induction L with
  | zero => exact Fin.elim0 i
  | succ L ih =>
    let u := wordValue (fun j => v j.castSucc)
    let a := (v (Fin.last L)).val
    have ha : a<10 := (v (Fin.last L)).isLt
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (10*u+a)/10^(_-_-_)%10=a
      simp only [Fin.val_last, Nat.add_one_sub_one,Nat.sub_self,pow_zero,Nat.div_one]
      omega
    · have e : L+1-1-j.castSucc.val=L-1-j.val+1 := by
        change L+1-1-j.val=L-1-j.val+1
        have := j.isLt; omega
      change (10*u+a)/10^(L+1-1-j.castSucc.val)%10=_
      rw [e,pow_succ',←Nat.div_div_eq_div_mul,show (10*u+a)/10=u by omega]
      exact ih (fun i => v i.castSucc) j

theorem wordValue_pos_of_digit {L : ℕ} (v : Fin L → Fin 10) (i : Fin L) (h : v i≠0) :
    0<wordValue v := by
  by_contra! hn
  have e := wordValue_digit v i
  simp [show wordValue v=0 by omega] at e
  exact h (Fin.ext e.symm)

theorem wordValue_zeros (L : ℕ) : @wordValue L (fun _ => 0)=0 := by
  induction L with
  | zero => rfl
  | succ L ih => simp [wordValue,ih]

/-- Exact value after adding p leading zeroes to any n-letter word. -/
theorem wordValue_drop_leading_zeros (p n : ℕ) (v : Fin (p+n) → Fin 10) (w : Fin n → Fin 10)
    (zeros : ∀ i : Fin (p+n), i.val<p → v i=0)
    (same : ∀ j : Fin n, v ⟨p+j.val,by have := j.isLt; omega⟩=w j) :
    wordValue v = wordValue w := by
  induction n with
  | zero =>
    have eq : v=fun _ => 0 := funext (fun i => zeros _ (by have := i.isLt; omega))
    rw [eq,wordValue_zeros]; rfl
  | succ n ih =>
    have prev := ih (fun i => v i.castSucc) (fun j => w j.castSucc)
      (fun i hi => zeros i.castSucc hi) (fun j => same j.castSucc)
    exact congrArg₂ (fun (a : ℕ) (b : Fin 10) => 10*a+b.val) prev (same (Fin.last n))

theorem wordValue_padLeft (p : ℕ) {L : ℕ} (v : Fin L → Fin 10) :
    wordValue (fun i : Fin (p+L) => if h : p ≤ i.val then
      v ⟨i.val-p,by have := i.isLt; omega⟩ else 0) = wordValue v := by
  apply wordValue_drop_leading_zeros p L
  · intro i hi
    simp [Nat.not_le.mpr hi]
  · intro j
    simp

/-- The real decimal stream of a block integer times the square-marker real
is obtained by putting v in the occupied blocks and zero in the others. -/
theorem square_marker_word {L : ℕ} (v : Fin L → Fin 10) (hL : 0<L)
    (hm : wordValue v < 10^L-1) (n : ℕ) :
    realDigitStream (((wordValue v:ℕ):ℝ)*squareTail (10^L) 0) n =
      if LowerReal.squareBit (n/L)=1 then v ⟨n%L,Nat.mod_lt _ hL⟩ else 0 := by
  have B : 3≤10^L := by
    have h := Nat.pow_le_pow_right (by decide : 0<10) hL
    norm_num at h; omega
  apply Fin.ext
  change decimalDigit _ n = _
  rw [square_marker_digit _ _ hL B hm]
  classical
  by_cases hb : LowerReal.squareBit (n/L)=1
  · rw [if_pos hb,hb,Nat.mul_one]
    exact wordValue_digit v ⟨n%L,Nat.mod_lt _ hL⟩
  · have hz : LowerReal.squareBit (n/L)=0 := by
      unfold LowerReal.squareBit at hb ⊢
      split <;> simp_all
    rw [if_neg hb,hz]; simp

end
end DecimalBlocks
