import DecimalBlocks.RealDigits
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic

namespace DecimalBlocks.PeriodicTargets

/-- Zero belongs to the accumulation set of the powers-of-ten orbit on the circle. -/
def ReturnsToIntegers (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ z : ℤ, |(10:ℝ)^n*x-z| < ε

/-- Every decimal cylinder is visited at arbitrarily late positions. -/
def Rich (x : ℝ) : Prop :=
  ∀ (k w : ℕ), w < 10^k → ∀ N : ℕ, ∃ n ≥ N, radixBlock 10 n k x = (w:ℤ)

private theorem aligned {x : ℝ} (returns : ReturnsToIntegers x) (P : ℕ) (hP : 0<P)
    (ε : ℝ) (pos : 0<ε) (N : ℕ) :
    ∃ j : ℕ, N ≤ P*j ∧ ∃ z : ℤ, |(10:ℝ)^(P*j)*x-z| < ε := by
  obtain ⟨n,hn,z,small⟩ := returns (ε/10^P) (by positivity) N
  let j := n/P+1
  have decomp := Nat.mod_add_div n P
  have rem := Nat.mod_lt n hP
  have eq : P*j = n+(P-n%P) := by dsimp [j]; rw [Nat.mul_succ]; omega
  let d := P-n%P
  have hd : d ≤ P := Nat.sub_le _ _
  refine ⟨j,by omega,((10:ℤ)^d*z),?_⟩
  have scale : (10:ℝ)^d ≤ 10^P := pow_le_pow_right₀ (by norm_num) hd
  have id : (10:ℝ)^(P*j)*x-(((10:ℤ)^d*z:ℤ):ℝ) = 10^d*(10^n*x-z) := by
    rw [eq,pow_add]; push_cast; dsimp [d]; ring
  rw [id,abs_mul,abs_of_pos (by positivity : (0:ℝ)<10^d)]
  exact (mul_le_mul_of_nonneg_right scale (abs_nonneg _)).trans_lt
    (by have h := (lt_div_iff₀ (by positivity : (0:ℝ)<10^P)).mp small
        simpa [mul_comm] using h)

theorem cycle {t : ℝ} {P : ℕ} {a : ℤ} (period : (10:ℝ)^P*t=t+a)
    (j : ℕ) : ∃ v : ℤ, (10:ℝ)^(P*j)*t=t+v := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨a+(10:ℤ)^P*v,?_⟩
    rw [Nat.mul_succ,pow_add]; push_cast
    linear_combination (10:ℝ)^P * hv + period

/-- Subtract a rational periodic point inside the target cylinder. A return of the
translated orbit arbitrarily close to integers forces arbitrarily late word occurrences. -/
theorem hit_of_periodic_translate (x t : ℝ) (k w P : ℕ) (hP : 0<P)
    (lower : (w:ℝ)/10^k < t) (upper : t < (w+1:ℝ)/10^k) (valid : w<10^k)
    (per : ∃ a : ℤ, (10:ℝ)^P*t=t+a) (near : ReturnsToIntegers (x-t)) (N : ℕ) :
    ∃ n ≥ N, radixBlock 10 n k x = (w:ℤ) := by
  let ε := min (t-w/10^k) ((w+1)/10^k-t)
  have pos : 0<ε := lt_min (sub_pos.mpr lower) (sub_pos.mpr upper)
  obtain ⟨j,late,z,small⟩ := aligned near P hP ε pos N
  obtain ⟨a,ha⟩ := per
  obtain ⟨v,hv⟩ := cycle ha j
  let e := (10:ℝ)^(P*j)*(x-t)-z
  have err : -ε<e ∧ e<ε := abs_lt.mp small
  have lo : (w:ℝ)/10^k<t+e := by
    have le : ε ≤ t-(w:ℝ)/10^k := min_le_left ..
    calc (w:ℝ)/10^k = t-(t-(w:ℝ)/10^k) := by ring
         _ ≤ t-ε := sub_le_sub_left le t
         _ < t+e := by simpa only [sub_eq_add_neg] using add_lt_add_left err.1 t
  have hi : t+e<(w+1:ℝ)/10^k := by
    have le : ε ≤ ((w:ℝ)+1)/10^k-t := min_le_right ..
    simpa [add_comm] using lt_sub_iff_add_lt.mp (err.2.trans_le le)
  have edge : (w+1:ℝ)/10^k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast valid)
  have id : (10:ℝ)^(P*j)*x=t+e+((v+z:ℤ):ℝ) := by dsimp [e]; push_cast; linarith only [hv]
  refine ⟨P*j,late,?_⟩
  rw [radixBlock_eq_floor_fract]
  change ⌊(10:ℝ)^k*Int.fract ((10:ℝ)^(P*j)*x)⌋=(w:ℤ)
  rw [id,Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨(by positivity : (0:ℝ)≤w/10^k).trans lo.le,hi.trans_le edge⟩]
  apply Int.floor_eq_iff.mpr
  push_cast
  exact ⟨by linarith only [(div_lt_iff₀ (by positivity : (0:ℝ)<10^k)).mp lo],
    by linarith only [(lt_div_iff₀ (by positivity : (0:ℝ)<10^k)).mp hi]⟩

/-- A rational translate for each word suffices. The period is one digit longer
than the target, so this includes cylinders abutting zero and one. -/
theorem rich_of_rational_translates (x : ℝ) (h : ∀ q : ℚ, ReturnsToIntegers (x-q)) :
    Rich x := by
  intro k w valid N
  let B := (10:ℝ)^k
  have one : (1:ℝ) ≤ B := one_le_pow₀ (by norm_num)
  have hw : (w:ℝ)+1 ≤ B := by dsimp [B]; exact_mod_cast valid
  have pos : 0<B := by linarith
  have de : 0 < 10*B-1 := by linarith
  let t : ℚ := (10*(w:ℚ)+4)/(10^(k+1)-1)
  have val : (t:ℝ)=(10*w+4)/(10*B-1) := by simp [t,B,pow_succ,mul_comm]
  have period : (10:ℝ)^(k+1)*(t:ℝ) = t+((10*(w:ℤ)+4:ℤ):ℝ) := by
    rw [val,pow_succ]; change B*10*_=_; push_cast; field_simp; ring
  apply hit_of_periodic_translate x t k w (k+1) (by omega) _ _ valid
    ⟨_,period⟩ (h t) N
  · rw [val]
    apply (div_lt_div_iff₀ pos de).mpr
    nlinarith only [one,Nat.cast_nonneg (α:=ℝ) w]
  · rw [val]
    apply (div_lt_div_iff₀ de pos).mpr
    nlinarith only [one,hw]

theorem returns_of_rich {x : ℝ} (h : Rich x) : ReturnsToIntegers x := by
  intro ε pos N
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ)<10)
  obtain ⟨n,hn,block⟩ := h k 0 (by positivity) N
  rw [radixBlock_eq_floor_fract] at block
  change ⌊(10:ℝ)^k*Int.fract ((10:ℝ)^n*x)⌋=(0:ℤ) at block
  have upper := (Int.floor_eq_iff.mp block).2
  norm_num at upper
  refine ⟨n,hn,⌊(10:ℝ)^n*x⌋,?_⟩
  change |Int.fract ((10:ℝ)^n*x)| < ε
  rw [abs_of_nonneg (Int.fract_nonneg _)]
  have inv := (div_lt_iff₀ pos).mp hk
  nlinarith only [upper,inv,pow_pos (by norm_num : (0:ℝ)<10) k]

/-- The universal conjecture over any class stable under rational translations
is precisely the assertion that every member's orbit accumulates at zero. -/
theorem rich_class_iff_integer_returns (S : Set ℝ)
    (stable : ∀ x ∈ S, ∀ q : ℚ, x-(q:ℝ) ∈ S) :
    (∀ x ∈ S, Rich x) ↔ ∀ x ∈ S, ReturnsToIntegers x := by
  exact ⟨fun h x hx => returns_of_rich (h x hx),
    fun h x hx => rich_of_rational_translates x (fun q => h _ (stable x hx q))⟩

/-- Specializing the equivalence does not assume either side of the conjecture. -/
theorem algebraic_irrationals_iff :
    (∀ x : ℝ, IsAlgebraic ℚ x → Irrational x → Rich x) ↔
      ∀ x : ℝ, IsAlgebraic ℚ x → Irrational x → ReturnsToIntegers x := by
  constructor
  · intro h x alg irr
    exact returns_of_rich (h x alg irr)
  · intro h x alg irr
    exact rich_of_rational_translates x (fun q =>
      h _ (alg.sub (isAlgebraic_rat ℚ q)) (irr.sub_ratCast _))

/-- A quantitative one-digit test, at the very same position, on the translate by 7/9. -/
theorem seven_near_translate (x : ℝ) (n : ℕ) (z : ℤ)
    (small : |(10:ℝ)^n*(x-7/9)-z| < 1/45) :
    radixBlock 10 n 1 x = 7 := by
  obtain ⟨v,hv⟩ := cycle (t:=7/9) (P:=1) (a:=7) (by norm_num) n
  rw [one_mul] at hv
  let e := (10:ℝ)^n*(x-7/9)-z
  have err : -(1/45:ℝ)<e ∧ e<1/45 := abs_lt.mp small
  have id : (10:ℝ)^n*x=7/9+e+((v+z:ℤ):ℝ) := by dsimp [e]; push_cast; linarith only [hv]
  rw [radixBlock_eq_floor_fract]
  rw [pow_one]
  change ⌊(10:ℝ)*Int.fract ((10:ℝ)^n*x)⌋=7
  rw [id,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨by linarith [err.1],by linarith [err.2]⟩]
  apply Int.floor_eq_iff.mpr
  norm_num
  constructor <;> linarith [err.1,err.2]

end DecimalBlocks.PeriodicTargets
