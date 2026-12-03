import DecimalBlocks.RealDigits
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

namespace DecimalBlocks.ShiftedNormWordPrimes

noncomputable def numerator (x : ℝ) (b n h : ℕ) (w : ℤ) : ℤ :=
  ((b:ℤ)^h-1)*⌊(b:ℝ)^n*x⌋+w

theorem numerator_step (x : ℝ) (b n h : ℕ) (w : ℤ) :
    numerator x b (n+h) h w = (b:ℤ)^h*numerator x b n h w +
      ((b:ℤ)^h-1)*(radixBlock b n h x-w) := by
  unfold numerator radixBlock
  ring

section
variable {R : Type*} [CommRing R]

def normForm (D u Q : R) : R := u^2-D*Q^2

theorem norm_step (D u Q B c : R) :
    normForm D (B*u+c) (B*Q) - B^2*normForm D u Q = c*(2*B*u+c) := by
  unfold normForm
  ring

theorem resultant (D u Q B c : R) :
    c^2-4*D*B^2*Q^2=(c-2*B*u)*(2*B*u+c)+4*B^2*normForm D u Q := by
  unfold normForm
  ring

/-- The error underlying the rational approximation obtained by canceling a gcd. -/
theorem rational_approximation_identity (u z B c : R) :
    (u-z)*(2*B*u+c)-B*(u^2-z^2)=(u-z)*(B*(u-z)+c) := by ring

theorem divided_approximation (u z B c g v l : R)
    (den : g*v=c*(2*B*u+c)) (num : g*l=u^2-z^2) :
    g*(v*(u-z)-B*c*l)=c*(u-z)*(B*(u-z)+c) := by
  linear_combination (u-z)*den - B*c*num

/-- Three common norm zeros force a bounded product of the two word errors
and their concatenation to vanish, over an arbitrary commutative ring. -/
theorem three_norm_zeros (D u Q B c f : R)
    (h0 : normForm D u Q = 0) (h1 : normForm D (B*u+c) (B*Q) = 0)
    (h2 : normForm D (B*(B*u+c)+f) (B*(B*Q)) = 0) :
    c*f*(B*c+f)=0 := by
  have e1 := norm_step D u Q B c
  have e2 := norm_step D (B*u+c) (B*Q) B f
  rw [h0,h1] at e1
  rw [h1,h2] at e2
  linear_combination B*f*e1 - c*e2

theorem three_norm_multiple (M D u Q B c f : R)
    (h0 : M ∣ normForm D u Q) (h1 : M ∣ normForm D (B*u+c) (B*Q))
    (h2 : M ∣ normForm D (B*(B*u+c)+f) (B*(B*Q))) : M ∣ c*f*(B*c+f) := by
  obtain ⟨k0,h0⟩ := h0
  obtain ⟨k1,h1⟩ := h1
  obtain ⟨k2,h2⟩ := h2
  refine ⟨c*(k2-B^2*k1)-B*f*(k1-B^2*k0),?_⟩
  unfold normForm at *
  linear_combination c*h2-(B^2*c+B*f)*h1+B^3*f*h0

/-- In a residue ring, every coefficient of a polynomial vanishing on
the displayed inputs is annihilated by the product of input differences. -/
theorem common_roots_vandermonde {m : ℕ} (v coeff : Fin m → R)
    (root : ∀ i, ∑ j : Fin m, v i^(j:ℕ)*coeff j=0) (s : Fin m) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (v j-v i)) * coeff s=0 := by
  let V := Matrix.vandermonde v
  have hz : V.mulVec coeff=0 := funext root
  have hadj := congrArg (fun b => V.adjugate.mulVec b) hz
  dsimp only at hadj
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec,Matrix.mulVec_zero] at hadj
  have h := congrFun hadj s
  simpa [V,Matrix.det_vandermonde] using h

end

/-- Converting the Ridout lower bound on a reduced denominator into a bound
on the original common divisor. The exponent tends to 1/2. -/
theorem gcd_power_bound (Q g v C D : ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hQ : 0 < Q) (hg : 0 ≤ g) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (den : Q^(t-1) ≤ C*v^(2*t+1)) (size : g*v ≤ D*Q) :
    g^(2*t+1) ≤ C*D^(2*t+1)*Q^(t+2) := by
  apply le_of_mul_le_mul_right (a := Q^(t-1)) _ (by positivity)
  calc
    g^(2*t+1)*Q^(t-1) ≤ g^(2*t+1)*(C*v^(2*t+1)) :=
      mul_le_mul_of_nonneg_left den (by positivity)
    _ = C*(g*v)^(2*t+1) := by rw [mul_pow]; ring
    _ ≤ C*(D*Q)^(2*t+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hg hv) size _) hC
    _ = (C*D^(2*t+1)*Q^(t+2))*Q^(t-1) := by
      rw [mul_pow, mul_assoc (C*_), ←pow_add, show t+2+(t-1)=2*t+1 by omega]
      ring

section
variable {K : Type*} [Field K]

/-- A prime with a unique residual root forbids any nonzero word error. -/
theorem unique_root_step (P : K → K) (u Q B c : K) (hB : B ≠ 0) (hQ : Q ≠ 0)
    (unique : ∀ a b, P a=0 → P b=0 → a=b)
    (left : P (u/Q)=0) (right : P ((B*u+c)/(B*Q))=0) : c=0 := by
  have e := unique _ _ left right
  field_simp [hB,hQ] at e
  apply (mul_eq_zero.mp (by linear_combination -e : c*Q=0)).resolve_right hQ

theorem two_roots (D u Q B c : K) (left : normForm D u Q = 0)
    (right : normForm D (B*u+c) (B*Q) = 0) :
    c=0 ∨ c^2=4*D*B^2*Q^2 := by
  have prod := norm_step D u Q B c
  rw [left,right] at prod
  simp only [mul_zero,sub_zero] at prod
  rcases mul_eq_zero.mp prod.symm with h|h
  · exact Or.inl h
  · right
    have res := resultant D u Q B c
    rw [h,left] at res
    simpa using sub_eq_zero.mp (by simpa using res : c^2-4*D*B^2*Q^2=0)

/-- The nonzero error, after scaling, squares to D, contradicting the absence
of fourth roots when the error and its denominator have square ratio. -/
theorem quartic_exclusion (D t c : K) (ht : t ≠ 0) (scaledSquare : IsSquare (c/t))
    (noFourth : ∀ v : K, v^4 ≠ D) : c^2 ≠ D*t^2 := by
  rintro eq
  obtain ⟨v,hv⟩ := scaledSquare
  apply noFourth v
  have v2 : v^2 = c/t := by simpa [pow_two] using hv.symm
  calc
    v^4 = (v^2)^2 := by ring
    _ = D := by rw [v2,div_pow,eq]; field_simp

end

private theorem digit_pair_product_bound : ∀ d f : Fin 10, d ≠ 7 → f ≠ 7 →
    let a := (d.val:ℤ)-7
    let b := (f.val:ℤ)-7
    0 < |a*b*(10*a+b)| ∧ |a*b*(10*a+b)| ≤ 3773 := by decide

/-- A common divisor exceeding 3773 guarantees at least one seven in
the next two digits, with no dependence on either prefix or scale. -/
theorem decimal_three_bound (M A t : ℤ) (d f : Fin 10)
    (h0 : M ∣ normForm 2 (9*A+7) (9*t))
    (h1 : M ∣ normForm 2 (10*(9*A+7)+9*((d.val:ℤ)-7)) (10*(9*t)))
    (h2 : M ∣ normForm 2 (10*(10*(9*A+7)+9*((d.val:ℤ)-7))+9*((f.val:ℤ)-7))
        (10*(10*(9*t)))) : d=7 ∨ f=7 ∨ M ≤ 3773 := by
  by_cases hd : d=7
  · exact Or.inl hd
  by_cases hf : f=7
  · exact Or.inr (Or.inl hf)
  right; right
  let e := (d.val:ℤ)-7
  let e' := (f.val:ℤ)-7
  have coprime : IsCoprime (normForm 2 (9*A+7) (9*t)) 9 := by
    refine ⟨7,-63*A^2-98*A-38+126*t^2,?_⟩
    unfold normForm
    ring
  have prod := three_norm_multiple M _ _ _ _ _ _ h0 h1 h2
  change M ∣ (9*e)*(9*e')*(10*(9*e)+9*e') at prod
  have id : (9*e)*(9*e')*(10*(9*e)+9*e') = 9^3*(e*e'*(10*e+e')) := by ring
  rw [id] at prod
  have out := ((coprime.of_isCoprime_of_dvd_left h0).pow_right (n:=3)).dvd_of_dvd_mul_left prod
  obtain ⟨pos, bound⟩ := digit_pair_product_bound d f hd hf
  exact (Int.le_of_dvd pos ((dvd_abs _ _).mpr out)).trans bound

private theorem phase73 (n : ℕ) :
    let a := (800:ZMod 73)*100^n
    a=70 ∨ a=65 ∨ a=3 ∨ a=8 := by
  dsimp only
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, ←mul_assoc]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

private theorem digit_error73 : ∀ d : Fin 10, d ≠ 7 →
    (9*((d.val:ZMod 73)-7) ≠ 0 ∧ ((d.val:ZMod 73)-7)^2 ≠ 70 ∧
    ((d.val:ZMod 73)-7)^2 ≠ 65 ∧ ((d.val:ZMod 73)-7)^2 ≠ 3 ∧
    ((d.val:ZMod 73)-7)^2 ≠ 8) := by decide

local instance : Fact (Nat.Prime 73) := ⟨by decide⟩

theorem digit_seven_mod73 (n : ℕ) (u : ZMod 73) (d : Fin 10)
    (left : normForm 2 u (9*10^n) = 0)
    (right : normForm 2 (10*u+9*((d.val:ZMod 73)-7)) (10*(9*10^n)) = 0) : d=7 := by
  by_contra hn
  obtain ⟨h0,h70,h65,h3,h8⟩ := digit_error73 d hn
  rcases two_roots _ _ _ _ _ left right with h|h
  · exact h0 h
  · have powId : ((10:ZMod 73)^n)^2=100^n := by
      rw [sq,←mul_pow]
      congr 1
    have eq81 : (81:ZMod 73)*((d.val:ZMod 73)-7)^2 = 81*(800*(10^n)^2) := by
      linear_combination h
    have e := mul_left_cancel₀ (by decide : (81:ZMod 73)≠0) eq81
    rw [powId] at e
    rcases phase73 n with h|h|h|h
    · exact h70 (e.trans h)
    · exact h65 (e.trans h)
    · exact h3 (e.trans h)
    · exact h8 (e.trans h)

private theorem phase137 (n : ℕ) :
    let a := (800:ZMod 137)*100^n
    a=115 ∨ a=129 ∨ a=22 ∨ a=8 := by
  dsimp only
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,←mul_assoc]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

private theorem digit_error137 : ∀ w d : Fin 10, d ≠ w →
    let e := (d.val:ZMod 137)-(w.val:ZMod 137)
    9*e ≠ 0 ∧ e^2 ≠ 115 ∧ e^2 ≠ 129 ∧ e^2 ≠ 22 ∧ e^2 ≠ 8 := by decide

local instance : Fact (Nat.Prime 137) := ⟨by decide⟩

/-- A single explicit split prime tests all ten target digits. -/
theorem digit_mod137 (n : ℕ) (u : ZMod 137) (w d : Fin 10)
    (left : normForm 2 u (9*10^n) = 0)
    (right : normForm 2 (10*u+9*((d.val:ZMod 137)-(w.val:ZMod 137)))
        (10*(9*10^n)) = 0) : d=w := by
  by_contra hn
  obtain ⟨h0,h115,h129,h22,h8⟩ := digit_error137 w d hn
  rcases two_roots _ _ _ _ _ left right with h|h
  · exact h0 h
  · have powId : ((10:ZMod 137)^n)^2=100^n := by rw [sq,←mul_pow]; congr 1
    have eq81 : (81:ZMod 137)*((d.val:ZMod 137)-(w.val:ZMod 137))^2 =
        81*(800*(10^n)^2) := by linear_combination h
    have e := mul_left_cancel₀ (by decide : (81:ZMod 137)≠0) eq81
    rw [powId] at e
    rcases phase137 n with h|h|h|h
    · exact h115 (e.trans h)
    · exact h129 (e.trans h)
    · exact h22 (e.trans h)
    · exact h8 (e.trans h)

noncomputable def residue73 (x : ℝ) (n : ℕ) : ZMod 73 :=
  normForm 2 ((numerator x 10 n 1 7 : ℤ) : ZMod 73) (9*10^n)

/-- Both norm residues vanish precisely when the first vanishes and the next
actual decimal digit is a seven.  The number x controls the actual prefixes. -/
theorem consecutive_residue_iff (x : ℝ) (n : ℕ) :
    residue73 x n = 0 ∧ residue73 x (n+1) = 0 ↔
    residue73 x n = 0 ∧ radixBlock 10 n 1 x = 7 := by
  let z := radixBlock 10 n 1 x
  have hb : 0 ≤ z ∧ z < 10 := by
    dsimp [z]
    rw [radixBlock_eq_floor_fract]
    norm_num only [Nat.cast_ofNat,pow_one]
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg (by norm_num) (Int.fract_nonneg _))
    · apply Int.floor_lt.mpr
      norm_num
      linarith [Int.fract_lt_one ((10:ℝ)^n*x)]
  let d : Fin 10 := ⟨z.toNat,by omega⟩
  have hd : (d.val:ℤ)=z := Int.toNat_of_nonneg hb.1
  have hd' : (d.val:ZMod 73)=(z:ZMod 73) := by rw [←hd]; push_cast; rfl
  have rec := numerator_step x 10 n 1 7
  norm_num only [Nat.cast_ofNat,pow_one] at rec
  have rec' : ((numerator x 10 (n+1) 1 7 : ℤ):ZMod 73) =
      10*((numerator x 10 n 1 7 : ℤ):ZMod 73)+9*((d.val:ZMod 73)-7) := by
    rw [hd', rec]
    push_cast
    unfold z
    ring
  have nextQ : (9:ZMod 73)*10^(n+1)=10*(9*10^n) := by rw [pow_succ]; ring
  change _ ∧ normForm _ _ _=0 ↔ _ ∧ z=7
  rw [rec',nextQ]
  constructor
  · rintro ⟨hl,hr⟩
    have same := digit_seven_mod73 n _ d hl hr
    exact ⟨hl,by rw [←hd,same]; decide⟩
  · rintro ⟨hl,hz⟩
    refine ⟨hl,?_⟩
    rw [hd',hz]
    change normForm _ _ _ = 0 at hl
    unfold normForm at *
    push_cast
    linear_combination 100*hl

end DecimalBlocks.ShiftedNormWordPrimes
