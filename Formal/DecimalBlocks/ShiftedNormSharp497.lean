import DecimalBlocks.ShiftedNormWordPrimes

namespace DecimalBlocks.ShiftedNormSharp497

open ShiftedNormWordPrimes

/-- The integer that a common divisor of three consecutive norms must divide. -/
def errorProduct (d f : Fin 10) : ℕ :=
  let e := (d.val:ℤ)-7
  let g := (f.val:ℤ)-7
  (e*g*(10*e+g)).natAbs

private def residues {R : Type*} [CommRing R] (u Q c g : R) : Prop :=
  normForm 2 u Q=0 ∧ normForm 2 (10*u+c) (10*Q)=0 ∧
    normForm 2 (10*(10*u+c)+g) (10*(10*Q))=0

private def rules (M : ℕ) (d f : Fin 10) : Prop :=
  ¬3∣M ∧ ¬11∣M ∧ ¬73∣M ∧
  (2∣M → d.val%2=1 ∧ f.val%2=1) ∧
  (5∣M → d.val%5=2 ∧ f.val%5=2) ∧
  (8∣M → d.val%4=3)

private instance (M : ℕ) (d f : Fin 10) : Decidable (rules M d f) := by
  unfold rules
  infer_instance

private def differences {R : Type*} [CommRing R] (u c g : R) : Prop :=
  c*(20*u+c)=0 ∧ g*(20*(10*u+c)+g)=0

private instance {R : Type*} [CommRing R] [DecidableEq R] (u c g : R) :
    Decidable (differences u c g) := by unfold differences; infer_instance

private theorem difference_conditions {R : Type*} [CommRing R] (u Q c g : R)
    (zero : residues u Q c g) : differences u c g := by
  obtain ⟨h0,h1,h2⟩ := zero
  have a := norm_step 2 u Q 10 c
  have b := norm_step 2 (10*u+c) (10*Q) 10 g
  rw [h0,h1] at a
  rw [h1,h2] at b
  constructor
  · linear_combination -a
  · linear_combination -b

private theorem two_rule : ∀ d f : Fin 10, ∀ u : ZMod 2,
    differences u (9*((d.val:ZMod 2)-7)) (9*((f.val:ZMod 2)-7)) →
    d.val%2=1 ∧ f.val%2=1 := by decide

private theorem five_rule : ∀ d f : Fin 10, ∀ u : ZMod 5,
    differences u (9*((d.val:ZMod 5)-7)) (9*((f.val:ZMod 5)-7)) →
    d.val%5=2 ∧ f.val%5=2 := by decide

private theorem eight_rule : ∀ d f : Fin 10, ∀ u : ZMod 8,
    differences u (9*((d.val:ZMod 8)-7)) (9*((f.val:ZMod 8)-7)) →
    d.val%4=3 := by decide

private theorem no_eleven (n : ℕ) (u : ZMod 11) : normForm 2 u (9*10^n) ≠ 0 := by
  have phase : (2:ZMod 11)*(9*10^n)^2=8 := by
    have sqPow : ((10:ZMod 11)^n)^2 = (10^2)^n := by rw [sq,←mul_pow]; rfl
    rw [mul_pow,sqPow,show (10:ZMod 11)^2=1 by decide,one_pow,mul_one]
    decide
  intro h
  unfold normForm at h
  rw [phase] at h
  exact (by decide : ∀ z : ZMod 11, z^2 ≠ 8) u (sub_eq_zero.mp h)

/-- The table checks 100 ordered digit pairs and only seven candidate
cofactors. All numerical proofs in this module are kernel reductions. -/
private theorem cofactor_table : ∀ d f : Fin 10, ∀ r : Fin 8,
    let E := errorProduct d f
    let M := E / r.val
    d≠7 → f≠7 → r.val ≠ 0 → r.val ∣ E → 497 ≤ M → rules M d f →
      M=497 ∧ d=0 ∧ f=6 := by decide

theorem sharp_bound (M n : ℕ) (A : ℤ) (d f : Fin 10)
    (h0 : (M:ℤ) ∣ normForm 2 (9*A+7) (9*(10:ℤ)^n))
    (h1 : (M:ℤ) ∣ normForm 2 (10*(9*A+7)+9*((d.val:ℤ)-7)) (10*(9*10^n)))
    (h2 : (M:ℤ) ∣ normForm 2
        (10*(10*(9*A+7)+9*((d.val:ℤ)-7))+9*((f.val:ℤ)-7))
        (10*(10*(9*10^n))))
    (hd : d≠7) (hf : f≠7) (large : 497 ≤ M) : M=497 ∧ d=0 ∧ f=6 := by
  let e := (d.val:ℤ)-7
  let g := (f.val:ℤ)-7
  have cop : IsCoprime (normForm 2 (9*A+7) (9*(10:ℤ)^n)) 9 := by
    refine ⟨7,-63*A^2-98*A-38+126*((10:ℤ)^n)^2,?_⟩
    unfold normForm
    ring
  have prod := three_norm_multiple (M:ℤ) _ _ _ _ _ _ h0 h1 h2
  change (M:ℤ) ∣ (9*e)*(9*g)*(10*(9*e)+9*g) at prod
  rw [show (9*e)*(9*g)*(10*(9*e)+9*g)=9^3*(e*g*(10*e+g)) by ring] at prod
  have out := ((cop.of_isCoprime_of_dvd_left h0).pow_right (n:=3)).dvd_of_dvd_mul_left prod
  have div : M ∣ errorProduct d f := by
    simpa [errorProduct,e,g] using (Int.natAbs_dvd_natAbs.mpr out)
  have red (m : ℕ) (hm : m ∣ M) :
      residues (9*(A:ZMod m)+7) (9*(10:ZMod m)^n)
        (9*((d.val:ZMod m)-7)) (9*((f.val:ZMod m)-7)) := by
    have dvdM : (m:ℤ) ∣ (M:ℤ) := by exact_mod_cast hm
    have z0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (dvdM.trans h0)
    have z1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (dvdM.trans h1)
    have z2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (dvdM.trans h2)
    simpa [residues,normForm] using And.intro z0 (And.intro z1 z2)
  have valid : rules M d f := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro h
      have h' := (red 3 h).1
      rw [show (9:ZMod 3)=0 by decide,zero_mul,zero_add,zero_mul] at h'
      exact (by decide : normForm (2:ZMod 3) 7 0 ≠ 0) h'
    · intro h
      exact no_eleven n _ (red 11 h).1
    · intro h
      obtain ⟨first,second,_⟩ := red 73 h
      exact hd (digit_seven_mod73 n _ d first second)
    · intro h
      exact two_rule d f _ (difference_conditions _ _ _ _ (red 2 h))
    · intro h
      exact five_rule d f _ (difference_conditions _ _ _ _ (red 5 h))
    · intro h
      exact eight_rule d f _ (difference_conditions _ _ _ _ (red 8 h))
  have sizes : ∀ d f : Fin 10, d≠7 → f≠7 →
      0<errorProduct d f ∧ errorProduct d f ≤ 3773 := by decide
  obtain ⟨ep,eb⟩ := sizes d f hd hf
  obtain ⟨r,hr⟩ := div
  have rp : 0<r := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at hr; omega
  have rb : r<8 := by
    by_contra! b
    have := Nat.mul_le_mul large b
    omega
  have re : r ∣ errorProduct d f := ⟨M, by rw [hr,Nat.mul_comm]⟩
  have cut : errorProduct d f / r = M := by rw [hr,Nat.mul_div_cancel _ rp]
  have done := cofactor_table d f ⟨r,rb⟩
  dsimp only at done
  rw [cut] at done
  exact done hd hf (Nat.ne_of_gt rp) re large valid

private theorem digit_bounds (x : ℝ) (n : ℕ) :
    0 ≤ radixBlock 10 n 1 x ∧ radixBlock 10 n 1 x < 10 := by
  rw [radixBlock_eq_floor_fract]
  norm_num only [Nat.cast_ofNat,pow_one]
  constructor
  · exact Int.floor_nonneg.mpr (mul_nonneg (by norm_num) (Int.fract_nonneg _))
  · apply Int.floor_lt.mpr
    norm_num
    linarith [Int.fract_lt_one ((10:ℝ)^n*x)]

private noncomputable def digit (x : ℝ) (n : ℕ) : Fin 10 :=
  ⟨(radixBlock 10 n 1 x).toNat, by have := digit_bounds x n; omega⟩

private theorem digit_as_int (x : ℝ) (n : ℕ) :
    ((digit x n).val:ℤ)=radixBlock 10 n 1 x := Int.toNat_of_nonneg (digit_bounds x n).1

noncomputable def prefixNorm (x : ℝ) (n : ℕ) : ℤ :=
  normForm 2 (numerator x 10 n 1 7) (9*(10:ℤ)^n)

/-- This version takes the three actual signed shifted norms and tests the next
two decimal digits, with n=0 corresponding to digits one and two. -/
theorem actual_sharp_bound (x : ℝ) (M n : ℕ)
    (h0 : (M:ℤ) ∣ prefixNorm x n) (h1 : (M:ℤ) ∣ prefixNorm x (n+1))
    (h2 : (M:ℤ) ∣ prefixNorm x (n+2))
    (hd : radixBlock 10 n 1 x ≠ 7) (hf : radixBlock 10 (n+1) 1 x ≠ 7)
    (large : 497 ≤ M) :
    M=497 ∧ radixBlock 10 n 1 x=0 ∧ radixBlock 10 (n+1) 1 x=6 := by
  have step (i : ℕ) : numerator x 10 (i+1) 1 7 =
      10*numerator x 10 i 1 7 + 9*(((digit x i).val:ℤ)-7) := by
    simpa [digit_as_int] using numerator_step x 10 i 1 7
  have qstep (i : ℕ) : (9:ℤ)*10^(i+1)=10*(9*10^i) := by rw [pow_succ]; ring
  unfold prefixNorm at h0 h1 h2
  rw [step n,qstep n] at h1
  rw [show n+2=(n+1)+1 by omega,step (n+1),step n,qstep (n+1),qstep n] at h2
  have num : numerator x 10 n 1 7=9*⌊(10:ℝ)^n*x⌋+7 := by simp [numerator]
  rw [num] at h0 h1 h2
  have ne (i : ℕ) (h : radixBlock 10 i 1 x ≠ 7) : digit x i ≠ 7 := by
    intro equal
    apply h
    rw [← digit_as_int, equal]
    decide
  obtain ⟨eq,d,f⟩ := sharp_bound M n _ _ _ h0 h1 h2 (ne n hd) (ne (n+1) hf) large
  refine ⟨eq,?_,?_⟩
  · rw [← digit_as_int,d]; decide
  · rw [← digit_as_int,f]; decide

end DecimalBlocks.ShiftedNormSharp497
