import DecimalBlocks.SinglePellCoefficient

namespace DecimalBlocks.FixedHCoeffRotation

open Finset

/-- Every early power below the same odd Pell denominator contributes
a different positive coefficient. The last digit is preserved. -/
theorem one_denominator_family (Q q : ℕ) (p : ℤ) (ε : ℝ) (S : Finset ℕ)
    (small : q ≤ Q) (primitive : ¬ 10 ∣ q)
    (starts : ∀ i ∈ S, 0 < i ∧ 10^i < q)
    (approx : |(q:ℝ)*Real.sqrt 2-p| ≤ ε) :
    ∃ L : Finset ℕ, L.card = S.card ∧ ∀ l ∈ L,
      0 < l ∧ l < Q ∧ ¬ 10 ∣ l ∧
        ∃ i ∈ S, |((10:ℝ)^i+l)*Real.sqrt 2-p| ≤ ε := by
  let f : ℕ → ℕ := fun i => q-10^i
  refine ⟨S.image f, Finset.card_image_of_injOn ?_, ?_⟩
  · intro i hi j hj e
    have hin := (starts i hi).2
    have hjn := (starts j hj).2
    change q-10^i=q-10^j at e
    have eq : (10:ℕ)^i=10^j := by omega
    exact (Nat.pow_right_injective (by decide : 2 ≤ 10)) eq
  · intro l hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    have ⟨hip,hiq⟩ := starts i hi
    have fit : 10^i + f i = q := by dsimp [f]; omega
    have pos : 0 < (10:ℕ)^i := by positivity
    refine ⟨by dsimp [f]; omega, by dsimp [f]; omega, ?_, i,hi,?_⟩
    · intro hd
      apply primitive
      rw [← fit]
      exact dvd_add (dvd_pow_self _ hip.ne') hd
    · have realFit : (10:ℝ)^i+f i=q := by exact_mod_cast fit
      rwa [realFit]

/-- If the denominator is just above the scale, restrict the early powers
to those which leave a sufficiently small coefficient. -/
theorem above_scale_witness {Q q i : ℕ} {p : ℤ} {ε : ℝ}
    (hi : 0 < i) (lt : 10^i < q) (fit : q < 10^i+Q) (hd : ¬ 10 ∣ q)
    (approx : |(q:ℝ)*Real.sqrt 2-p| ≤ ε) :
    ∃ l : ℕ, 0 < l ∧ l<Q ∧ ¬10∣l ∧ |((10:ℝ)^i+l)*Real.sqrt 2-p| ≤ ε := by
  let l := q-10^i
  have e : 10^i+l=q := by dsimp [l]; omega
  refine ⟨l,by dsimp [l]; omega,by dsimp [l]; omega,?_,?_⟩
  · intro hl
    apply hd
    rw [← e]
    exact dvd_add (dvd_pow_self _ hi.ne') hl
  · have re : (10:ℝ)^i+l=q := by exact_mod_cast e
    rwa [re]

/-- Pull a small square in the two conjugate coordinates back to a
denominator interval and a signed approximation to the square root. -/
theorem balanced_box {x A B V P U a b C r w ε : ℝ}
    (hx : 0 ≤ x) (hx2 : x*x=2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hV : V=A-x*B) (inv : (A+x*B)*V=1) (vpos : 0 ≤ V)
    (hp : P=B*a+A*b) (hu : U=A*a+2*B*b)
    (ha : |a-x*C*V|≤r) (hb : |b-C*V|≤r)
    (width : (B+A)*r≤w) (precision : V*((1+x)*r)≤ε) :
    |P-C|≤w ∧ |U-x*P|≤ε := by
  have first : P-C=B*(a-x*C*V)+A*(b-C*V) := by
    rw [hp]
    linear_combination C*inv
  have second : U-x*P=V*((a-x*C*V)-x*(b-C*V)) := by
    rw [hu,hp,hV]
    linear_combination (b*B)*(-hx2)
  constructor
  · rw [first]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hA,abs_of_nonneg hB]
    rw [add_mul] at width
    exact (add_le_add (mul_le_mul_of_nonneg_left ha hB) (mul_le_mul_of_nonneg_left hb hA)).trans width
  · rw [second,abs_mul,abs_of_nonneg vpos]
    apply le_trans _ precision
    apply mul_le_mul_of_nonneg_left _ vpos
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hx,add_mul,one_mul]
    exact add_le_add ha (mul_le_mul_of_nonneg_left hb hx)

/-- Fixing one mod-10 coset in the Pell coordinates enforces admissibility of
the recovered coefficient for every late start. -/
theorem primitive_coset {A B a b I e : ℤ} (pell : A^2-2*B^2=1)
    (ha : a ≡ -2*B [ZMOD 10]) (hb : b ≡ A [ZMOD 10])
    (hI : 10 ∣ I) (recover : I+e=B*a+A*b) : ¬10∣e := by
  intro he
  have h : B*a+A*b ≡ B*(-2*B)+A*A [ZMOD 10] :=
    (ha.mul_left B).add (hb.mul_left A)
  have one : B*(-2*B)+A*A=1 := by linear_combination pell
  have hz : I+e ≡ 0 [ZMOD 10] := Int.modEq_zero_iff_dvd.mpr (dvd_add hI he)
  rw [← recover,one] at h
  have hh := hz.symm.trans h
  norm_num [Int.ModEq] at hh


/-- Two decimal inputs cannot both come from a common denominator
when that denominator is large compared with the coefficient interval
and the later multiple is small relative to its length. -/
theorem no_scaled_common_denominator {q v w Q a b I s : ℕ}
    (vpos : 0<v) (hs : 0<s) (aQ : a<Q) (bQ : b<Q) (terminal : ¬10∣b)
    (large : 2*Q<q) (mult : 2*w*Q<q)
    (first : 10^I+a=v*q) (second : 10^(I+s)+b=w*q) : False := by
  have ge : q ≤ v*q := by simpa using Nat.mul_le_mul_right q (show 1 ≤ v by omega)
  have twice : q < 2*10^I := by omega
  have wpos : 0<w := by
    by_contra! zero
    have : w=0 := by omega
    rw [this,zero_mul] at second
    have : 0 < (10:ℕ)^(I+s) := by positivity
    omega
  rw [pow_add] at second
  have st : (10:ℕ)^s < 2*w := by
    by_contra! inv
    have ge' := Nat.mul_le_mul_left ((10:ℕ)^I) inv
    have lt' := Nat.mul_lt_mul_of_pos_left twice wpos
    nlinarith
  have aSmall : 10^s*a<q := by
    have bound := Nat.mul_le_mul st.le aQ.le
    omega
  have bSmall : b<q := by omega
  have div : (q:ℤ) ∣ (b:ℤ)-10^s*a := by
    refine ⟨(w:ℤ)-10^s*v,?_⟩
    have e : (10:ℤ)^I+a=v*q := by exact_mod_cast first
    have f : (10:ℤ)^I*10^s+b=w*q := by exact_mod_cast second
    linear_combination f-(10:ℤ)^s*e
  have bound : |(b:ℤ)-10^s*a| < (q:ℤ) := by
    rw [abs_lt]
    have x : (10:ℤ)^s*a<q := by exact_mod_cast aSmall
    have y : (b:ℤ)<q := by exact_mod_cast bSmall
    have xn : (0:ℤ)≤10^s*a := by positivity
    omega
  have zero := Int.eq_zero_of_abs_lt_dvd div (by simpa using bound)
  have eq : b=10^s*a := by exact_mod_cast (sub_eq_zero.mp zero)
  exact terminal (eq ▸ dvd_mul_of_dvd_left (dvd_pow_self _ hs.ne') a)

/-- At radius ε with 16Qε < 1, a rational direction can occur at
most once at distinct times, even for nonprimitive original rows. -/
theorem no_common_slope {p : ℤ} {q v w Q a b I s : ℕ} {ε : ℝ}
    (qpos : 0 < q) (vpos : 0 < v) (wpos : 0 < w) (hs : 0 < s)
    (aQ : a<Q) (bQ : b<Q) (terminal : ¬10∣b)
    (small : 16*(Q:ℝ)*ε < 1)
    (later : (w:ℝ)*|(q:ℝ)*Real.sqrt 2-p| ≤ ε)
    (first : 10^I+a=v*q) (second : 10^(I+s)+b=w*q) : False := by
  let d := |(q:ℝ)*Real.sqrt 2-p|
  have lb := PrimeStrideMoments.sqrt_two_gap (-p) (q:ℤ)
    (by exact_mod_cast qpos.ne')
  rw [Int.cast_neg, neg_add_eq_sub, mul_comm (Real.sqrt 2) _] at lb
  have gap : 1 ≤ 4*(q:ℝ)*d := by simpa [d,abs_of_nonneg] using lb
  change (w:ℝ)*d ≤ ε at later
  have multLe : (w:ℝ)≤4*q*ε := by
    have one := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg w (α := ℝ))
    have two := mul_le_mul_of_nonneg_left later (by positivity : 0≤4*(q:ℝ))
    nlinarith
  have Qpos : 0 < (Q:ℝ) := by exact_mod_cast (show 0<Q by omega)
  have qR : 0 < (q:ℝ) := by exact_mod_cast qpos
  have mult : 2*w*Q<q := by
    have step := mul_le_mul_of_nonneg_right multLe (by positivity : 0≤2*(Q:ℝ))
    have step2 := mul_lt_mul_of_pos_right small qR
    have : (2:ℝ)*w*Q<q := by nlinarith
    exact_mod_cast this
  have large : 2*Q<q := by
    have lo := Nat.mul_le_mul_right (2*Q) (show 1≤w by omega)
    nlinarith
  exact no_scaled_common_denominator vpos hs aQ bQ terminal large mult first second

/-- The negative Pell solutions with odd denominator obtained from
(1+√2)(3+2√2)^j. -/
def oddPell : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | j+1 =>
    let (a,b) := oddPell j
    (3*a+4*b,2*a+3*b)

theorem oddPell_bounds (j : ℕ) :
    0 < (oddPell j).1 ∧ j < (oddPell j).2 ∧
    (oddPell j).2 ≤ (oddPell j).1 ∧ 2*(oddPell j).1 < 3*(oddPell j).2 ∧
    (oddPell j).2 % 2 = 1 ∧ ((oddPell j).1 : ℤ)^2-2*((oddPell j).2 : ℤ)^2 = -1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨hp,hq,hpq,h2,ho,hn⟩ := ih
    generalize he : oddPell j = P at *
    obtain ⟨a,b⟩ := P
    simp only [Prod.fst,Prod.snd] at *
    simp only [oddPell,he, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
    linear_combination hn

/-- At every scale h ≥ 2 there are h-1 actual coefficients, with the
original terminal-digit condition, at radius 3·10^(-h). -/
theorem every_scale_coarse (h : ℕ) (hh : 2≤h) :
    ∃ L : Finset ℕ, L.card=h-1 ∧ ∀ l ∈ L, 0<l ∧ l<10^h ∧ ¬10∣l ∧
      ∃ i : ℕ, ∃ p : ℤ, |((10:ℝ)^i+l)*Real.sqrt 2-p| ≤ 3/(10:ℝ)^h := by
  let Q : ℕ := 10^h
  have ex : ∃ j, Q ≤ (oddPell j).2 := ⟨Q, (oddPell_bounds Q).2.1.le⟩
  let first := Nat.find ex
  have reaches : Q ≤ (oddPell first).2 := Nat.find_spec ex
  have qbig : 10 ≤ Q := by
    dsimp [Q]
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 10) (show 1≤h by omega))
  have firstpos : 0 < first := by
    by_contra! e
    have z : first=0 := by omega
    rw [z] at reaches
    change Q ≤ 1 at reaches
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero firstpos.ne'
  have jlt : j < Nat.find ex := by change j<first; omega
  have below : (oddPell j).2 < Q := lt_of_not_ge (Nat.find_min ex jlt)
  obtain ⟨_,_,hpq,h2,ho,hn⟩ := oddPell_bounds j
  let p := (oddPell j).1
  let q := (oddPell j).2
  change p^2-2*(q:ℤ)^2 = -1 at hn
  have qratio : Q < 6*q := by
    rw [hj] at reaches
    change Q ≤ 2*p+3*q at reaches
    change 2*p<3*q at h2
    omega
  have pr : ¬ 10 ∣ q := by
    change q%2=1 at ho
    omega
  have sq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have ge : 1≤Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hz : (p:ℝ)^2-2*(q:ℝ)^2 = -1 := by exact_mod_cast hn
  have norm : ((q:ℝ)*Real.sqrt 2-p)*((q:ℝ)*Real.sqrt 2+p)=1 := by
    linear_combination (q:ℝ)^2*sq-hz
  have nz : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have den : 2*(q:ℝ) ≤ (q:ℝ)*Real.sqrt 2+p := by
    have hpq' : (q:ℝ) ≤ p := by exact_mod_cast hpq
    nlinarith [mul_le_mul_of_nonneg_left ge nz.le]
  have sign : 0 ≤ (q:ℝ)*Real.sqrt 2-p := by
    by_contra! e
    nlinarith [mul_neg_of_neg_of_pos e (by linarith : 0 < (q:ℝ)*Real.sqrt 2+p)]
  have app : |(q:ℝ)*Real.sqrt 2-(p:ℤ)| ≤ 3/(10:ℝ)^h := by
    push_cast
    rw [abs_of_nonneg sign, le_div_iff₀ (by positivity)]
    have scale : (10:ℝ)^h ≤ 6*q := by exact_mod_cast qratio.le
    nlinarith [mul_le_mul_of_nonneg_left scale sign, mul_le_mul_of_nonneg_left den sign]
  have starts (i) (hi : i ∈ Finset.Ico 1 h) : 0 < i ∧ 10^i < q := by
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi
    have small := Nat.pow_le_pow_right (by decide : 0<10) (show i+1≤h by omega)
    rw [pow_succ] at small
    change 10^i*10≤Q at small
    exact ⟨ha,by omega⟩
  obtain ⟨L,card,hit⟩ := one_denominator_family Q q p _ (Finset.Ico 1 h) below.le pr starts app
  refine ⟨L, by simpa using card, ?_⟩
  intro l hl
  obtain ⟨a,b,c,i,_,e⟩ := hit l hl
  exact ⟨a,b,c,i,p,e⟩

end DecimalBlocks.FixedHCoeffRotation
