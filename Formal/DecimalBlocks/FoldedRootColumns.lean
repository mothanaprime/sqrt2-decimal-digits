import Mathlib.Tactic
import Mathlib.Data.Real.Irrational

namespace DecimalBlocks.FoldedRootColumns

theorem norm_gap (k p : ℤ) (nz : k ≠ 0) :
    1 ≤ |(p:ℝ)+Real.sqrt 2*k| * |(p:ℝ)-Real.sqrt 2*k| := by
  have rs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have nn : p^2-2*k^2 ≠ 0 := by
    intro he
    have he' : (p:ℝ)^2-2*(k:ℝ)^2=0 := by exact_mod_cast he
    have sq : ((k:ℝ)*Real.sqrt 2)^2=(p:ℝ)^2 := by rw [mul_pow,rs]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with hp | hm
    · exact (irrational_sqrt_two.intCast_mul nz).ne_int p hp
    · exact (irrational_sqrt_two.intCast_mul nz).ne_int (-p) (by simpa using hm)
  have hn : (1:ℝ) ≤ |(p:ℝ)^2-2*(k:ℝ)^2| := by exact_mod_cast Int.one_le_abs nn
  have prod : ((p:ℝ)+Real.sqrt 2*k)*((p:ℝ)-Real.sqrt 2*k)=p^2-2*(k:ℝ)^2 := by
    linear_combination -(k:ℝ)^2*rs
  rw [←prod,abs_mul] at hn
  exact hn

/-- Separation at the scale of a pool of width H. -/
theorem isolate (k p H : ℤ) (q : ℝ) (hk : 0 ≤ k) (hb : k ≤ 2*H)
    (hq : 10 ≤ q) (hwidth : 12*(H:ℝ) ≤ q)
    (h : |(p:ℝ) + Real.sqrt 2*k| < 2/q) : k = 0 := by
  by_contra nz
  have hq' : 0 < q := by linarith
  have hi : 1 ≤ H := by omega
  have hr : (1:ℝ) ≤ H := by exact_mod_cast hi
  have kr : (0:ℝ) ≤ k := by exact_mod_cast hk
  have kb : (k:ℝ) ≤ 2*H := by exact_mod_cast hb
  have rt : Real.sqrt 2 ≤ 17/12 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have hn := norm_gap k p nz
  have hs : |(p:ℝ)+Real.sqrt 2*k| < 1/5 :=
    h.trans_le ((div_le_iff₀ hq').mpr (by linarith))
  have hconj : |(p:ℝ)-Real.sqrt 2*k| ≤ q/2 := by
    obtain ⟨l,u⟩ := abs_lt.mp hs
    have h1 := mul_le_mul_of_nonneg_right rt kr
    have h2 := mul_nonneg (Real.sqrt_nonneg (2:ℝ)) kr
    rw [abs_le]
    constructor <;> linarith
  have hlt := mul_lt_mul_of_pos_right h (show 0 < q/2 by linarith)
  rw [show 2/q*(q/2)=1 by field_simp] at hlt
  exact (not_lt_of_ge hn) ((mul_le_mul_of_nonneg_left hconj (abs_nonneg _)).trans_lt hlt)

/-- Two roots approximate the oppositely folded tails. A mask containing a
one in the observed word would have size at least 1/q. -/
theorem small_mask (T H u v P a b : ℤ) (q e : ℝ)
    (hq : 10 ≤ q) (hwidth : 12*(H:ℝ) ≤ q)
    (hu : T-H ≤ u ∧ u ≤ T) (hv : T-H ≤ v ∧ v ≤ T)
    (he : 0 ≤ e ∧ e ≤ 1/9)
    (hm : |(Real.sqrt 2*T-P-e)-(Real.sqrt 2*u-a)| < 1/q)
    (hp : |(Real.sqrt 2*T-P+e)-(Real.sqrt 2*v-b)| < 1/q) :
    u = T ∧ v = T ∧ e < 1/q := by
  obtain ⟨lm,um⟩ := abs_lt.mp hm
  obtain ⟨lp,up⟩ := abs_lt.mp hp
  have hsum : |((a+b-2*P:ℤ):ℝ)+Real.sqrt 2*((2*T-u-v:ℤ):ℝ)| < 2/q := by
    push_cast
    rw [abs_lt, show 2/q = 1/q + 1/q by ring]
    constructor <;> linarith
  have hz := isolate _ _ H q (by omega : 0 ≤ 2*T-u-v) (by omega) hq hwidth hsum
  have hu' : u = T := by omega
  have hv' : v = T := by omega
  refine ⟨hu',hv',?_⟩
  subst u
  have hsmall : 1/q ≤ 1/10 := (div_le_iff₀ (by linarith : 0 < q)).mpr (by linarith)
  have hl : (P:ℝ)-1 < a := by linarith
  have hr : (a:ℝ) < P+1 := by linarith
  have hl' : P-1 < a := by exact_mod_cast hl
  have hr' : a < P+1 := by exact_mod_cast hr
  have : a=P := by omega
  subst a
  linarith

/-- Consecutive roots for one folded stream must propagate exactly.
The bound on the mismatch is written directly, absorbing the auxiliary K. -/
theorem single_step (v w a b d : ℤ) (q u u' : ℝ)
    (hq : 1000 ≤ q) (hk : 30 * |((10*v-w:ℤ):ℝ)| ≤ q)
    (hu : u' = 10*u-d)
    (h : |u-(Real.sqrt 2*v-a)| < 1/q)
    (h' : |u'-(Real.sqrt 2*w-b)| < 1/(10*q)) :
    w = 10*v ∧ b = 10*a+d := by
  have qp : 0 < q := by linarith
  let k := 10*v-w
  let p := b-10*a-d
  have tiny : |(p:ℝ)+Real.sqrt 2*k| < 101/(10*q) := by
    obtain ⟨l,r⟩ := abs_lt.mp h
    obtain ⟨l',r'⟩ := abs_lt.mp h'
    unfold p k
    push_cast
    rw [abs_lt, show 101/(10*q) = 10*(1/q)+1/(10*q) by field_simp; ring]
    constructor <;> linarith
  have small : |(p:ℝ)+Real.sqrt 2*k| < 1/50 :=
    tiny.trans_le ((div_le_iff₀ (by linarith : 0 < 10*q)).mpr (by linarith))
  have kz : k=0 := by
    by_contra nz
    have rt : Real.sqrt 2 ≤ 17/12 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    have hconj : |(p:ℝ)-Real.sqrt 2*k| ≤ 10*q/101 := by
      have htri := abs_sub ((p:ℝ)+Real.sqrt 2*k) (2*Real.sqrt 2*k)
      rw [show (p:ℝ)+Real.sqrt 2*k-2*Real.sqrt 2*k=p-Real.sqrt 2*k by ring,
        abs_mul (2*Real.sqrt 2), abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt 2)] at htri
      change 30*|(k:ℝ)| ≤ q at hk
      linarith [mul_le_mul_of_nonneg_right rt (abs_nonneg (k:ℝ))]
    have hlt := mul_lt_mul_of_pos_right tiny (show 0 < 10*q/101 by linarith)
    rw [show 101/(10*q)*(10*q/101)=1 by field_simp] at hlt
    exact (not_lt_of_ge (norm_gap k p nz))
      ((mul_le_mul_of_nonneg_left hconj (abs_nonneg _)).trans_lt hlt)
  rw [kz,Int.cast_zero,mul_zero,add_zero] at small
  have pz : p = 0 := by
    by_contra ne
    have : (1:ℝ) ≤ |(p:ℝ)| := by exact_mod_cast Int.one_le_abs ne
    linarith
  unfold k at kz
  unfold p at pz
  omega

end DecimalBlocks.FoldedRootColumns
