import DecimalBlocks.MarkerWord

namespace DecimalBlocks
open Finset
noncomputable section

private theorem wordValue_avoids {r d : ℕ} (hd : d≠0) (w : Fin r → Fin 10)
    (hw : ∀ i, (w i).val ≠ d) (j : ℕ) : wordValue w / 10^j % 10 ≠ d := by
  induction r generalizing j with
  | zero => simpa [wordValue] using Ne.symm hd
  | succ r ih =>
    let u := wordValue (fun i => w i.castSucc)
    let a := (w (Fin.last r)).val
    have ha : a<10 := (w (Fin.last r)).isLt
    change (10*u+a)/10^j%10≠d
    cases j with
    | zero =>
      have e : (10*u+a)%10=a := by omega
      simpa [e] using hw (Fin.last r)
    | succ j =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,show (10*u+a)/10=u by omega]
      exact ih (fun i => w i.castSucc) (fun i => hw i.castSucc) j

private theorem square_marker_avoids (L m d : ℕ) (hL : 0<L) (hB : 3≤10^L)
    (hm : m<10^L-1) (hd : d≠0) (clean : ∀ j : ℕ, m/10^j%10≠d) (n : ℕ) :
    decimalDigit ((m:ℝ)*squareTail (10^L) 0) n ≠ d := by
  rw [square_marker_digit _ _ hL hB hm]
  classical
  unfold LowerReal.squareBit
  split
  · simpa using clean (L-1-n%L)
  · simpa using Ne.symm hd

/-- In every decade scale, a single positive irrational defeats a prescribed
nonzero digit at every position for at least 9^r-1 positive multipliers. -/
private theorem exceptional_nonzero_lower (r : ℕ) (d : Fin 10) (hd : d.val ≠ 0) :
    ∃ x : ℝ, 0<x ∧ x<1 ∧ Irrational x ∧ ∃ S : Finset ℕ, S.card = 9^r-1 ∧
      ∀ m∈S, 0<m ∧ m<10^r ∧ ∀ n : ℕ, decimalDigit ((m:ℝ)*x) n ≠ d.val := by
  classical
  let D := {v : Fin 10 // v≠d}
  let f := fun (w : Fin r → D) => wordValue (fun i => (w i).val)
  have inj : Function.Injective f := by
    intro u v h
    have e := wordValue_injective r h
    funext i
    exact Subtype.ext (congrFun e i)
  let S := Finset.univ.image f
  have cardD : Fintype.card D = 9 := by simp [D]
  have cards : S.card = 9^r := by simp [S,Finset.card_image_of_injective _ inj,Fintype.card_fun,cardD]
  have zeroW (t : ℕ) : @wordValue t (fun _ => 0)=0 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [wordValue,ih]
  have zeroD : (0:Fin 10) ≠ d := by intro h; apply hd; rw [←h]; rfl
  have zeroS : 0∈S := by
    exact mem_image.mpr ⟨fun _ => ⟨0,zeroD⟩,mem_univ _,zeroW r⟩
  have Bmin : 3≤10^(r+1) := by
    rw [pow_succ]
    have : 0<(10:ℕ)^r := by positivity
    omega
  have small : squareTail (10^(r+1)) 0 < 1 := by
    apply (squareTail_bounds _ _ Bmin).2.trans_lt
    have hg : (3:ℝ)≤(↑(10^(r+1) : ℕ):ℝ) := by exact_mod_cast Bmin
    apply (div_lt_one (by linarith)).2
    linarith
  refine ⟨squareTail (10^(r+1)) 0,squareTail_pos _ _ Bmin,small,squareTail_irrational _ Bmin,
    S.erase 0,by rw [card_erase_of_mem zeroS,cards],?_⟩
  intro m hm
  obtain ⟨hne,ins⟩ := mem_erase.mp hm
  obtain ⟨w,_,rfl⟩ := mem_image.mp ins
  have bound : f w<10^r := wordValue_lt_ten_pow _
  refine ⟨by omega,bound,?_⟩
  apply square_marker_avoids _ _ _ (by omega) Bmin _ hd
  · intro j
    apply wordValue_avoids hd
    intro i e
    exact (w i).property (Fin.ext e)
  · rw [pow_succ]
    have : 0<(10:ℕ)^r := by positivity
    omega

/-- For every decimal digit d there is a positive irrational in (0,1)
with 9^r-1 positive multipliers below 10^r which avoid d at every digit. -/
theorem exceptional_digit_lower (r : ℕ) (d : Fin 10) :
    ∃ x : ℝ, 0<x ∧ x<1 ∧ Irrational x ∧ ∃ S : Finset ℕ, S.card = 9^r-1 ∧
      ∀ m∈S, 0<m ∧ m<10^r ∧ ∀ n : ℕ, decimalDigit ((m:ℝ)*x) n ≠ d.val := by
  by_cases hd : d.val=0
  · obtain ⟨x,hpos,hlt,hirr,S,hcard,h⟩ := exceptional_nonzero_lower r 9 (by decide)
    refine ⟨1-x,by linarith,by linarith,by simpa using hirr.natCast_sub 1,S,hcard,?_⟩
    intro m hm
    obtain ⟨lo,hi,avoid⟩ := h m hm
    refine ⟨lo,hi,?_⟩
    intro n
    have digitEq (y : ℝ) (hy : 0≤y) : radixBlock 10 n 1 y = (decimalDigit y n:ℤ) := by
      simpa [decimalDigit,decimalPrefix] using radixBlock_eq_prefix_mod 10 n 1 (by decide) y hy
    have flip := radixBlock_mul_one_sub (b:=10) (by decide) n 1 m lo hirr
    rw [digitEq _ (mul_nonneg (by positivity) (by linarith)),
      digitEq _ (mul_nonneg (by positivity) hpos.le)] at flip
    have hn : decimalDigit ((m:ℝ)*x) n ≠ 9 := avoid n
    norm_num at flip
    omega
  · exact exceptional_nonzero_lower r d hd

end
end DecimalBlocks
