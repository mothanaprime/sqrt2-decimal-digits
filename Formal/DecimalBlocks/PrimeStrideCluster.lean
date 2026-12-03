import DecimalBlocks.QuadraticWindows
import Mathlib.Tactic

namespace DecimalBlocks.PrimeStrideCluster

/-- The affine relation and a quadratic expression with no repeated sample. -/
def line {R : Type*} [CommRing R] (u v w a b c : R) : R :=
  (w-v)*a - (w-u)*b + (v-u)*c

def quad {R : Type*} [CommRing R] (u v w a b c : R) : R :=
  u^2*(w-v)*b*c - v^2*(w-u)*a*c + w^2*(v-u)*a*b

def vand {R : Type*} [CommRing R] (u v w : R) : R := (v-u)*(w-u)*(w-v)

theorem affine_eval {R : Type*} [CommRing R] (u v w x z : R) :
    line u v w (u*x+z) (v*x+z) (w*x+z) = 0 ∧
    quad u v w (u*x+z) (v*x+z) (w*x+z) = vand u v w*z^2 := by
  constructor <;> simp only [line,quad,vand] <;> ring

/-- Rational samples cannot satisfy both identities for the intercept √2. -/
theorem no_rational_triple {u v w a b c : ℚ} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hl : line u v w a b c = 0)
    (hq : quad u v w a b c = 2*vand u v w) : False := by
  let x := (b-a)/(v-u)
  let z := a-u*x
  have vu : v-u ≠ 0 := sub_ne_zero.mpr huv.symm
  have h1 : u*x+z=a := by dsimp [z]; ring
  have h2 : v*x+z=b := by dsimp [x,z]; field_simp; ring
  have h3 : w*x+z=c := by
    dsimp [x,z]
    field_simp
    unfold line at hl
    linear_combination -hl
  have he := (affine_eval u v w x z).2
  rw [h1,h2,h3,hq] at he
  have nz : vand u v w ≠ 0 := by
    dsimp [vand]
    exact mul_ne_zero (mul_ne_zero vu (sub_ne_zero.mpr huw.symm)) (sub_ne_zero.mpr hvw.symm)
  have hz : z^2=2 := by
    apply (mul_left_cancel₀ nz)
    linear_combination -he
  have hr : (z:ℝ)^2 = 2 := by exact_mod_cast hz
  have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans root.symm) with pos | neg
  · exact irrational_sqrt_two.ne_rat z pos.symm
  · apply irrational_sqrt_two.ne_rat (-z)
    push_cast
    linarith

private theorem abs_three (a b c : ℝ) : |a-b+c| ≤ |a|+|b|+|c| := by
  exact (abs_add_le (a-b) c).trans (by linarith [abs_sub a b])

/-- A uniform bound for changing one bilinear sample, after clearing the
two different denominators. It is linear in their maximum, not quadratic. -/
theorem pair_error {p q a b E V : ℝ} (he : E ≤ V)
    (hp : |p-a| ≤ E) (hq : |q-b| ≤ E) (ha : |a| ≤ V) (hb : |b| ≤ V) :
    |p*q-a*b| ≤ 3*V*E := by
  have ep := (abs_nonneg _).trans hp
  have hqp : |q| ≤ 2*V := by
    have h : |q| ≤ |q-b|+|b| := by simpa using abs_add_le (q-b) b
    linarith
  calc |p*q-a*b| = |(p-a)*q+a*(q-b)| := by congr 1; ring
       _ ≤ |(p-a)*q|+|a*(q-b)| := abs_add_le _ _
       _ ≤ E*(2*V)+V*E := by
         rw [abs_mul, abs_mul]
         exact add_le_add (mul_le_mul hp hqp (abs_nonneg _) ep)
           (mul_le_mul ha hq (abs_nonneg _) ((abs_nonneg _).trans ha))
       _ = _ := by ring

/-- An integer smaller than one in absolute value must vanish. -/
theorem int_zero {m : ℤ} (h : |(m:ℝ)| < 1) : m=0 := by
  by_contra hn
  have hn' : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  linarith

/-- Apply the rational obstruction after clearing each denominator just once.
The two integer expressions below are the quantities estimated analytically. -/
theorem no_small_residuals (u v w p q l : ℤ) {a b c : ℤ}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hl : |(((w-v)*p*b*c-(w-u)*q*a*c+(v-u)*l*a*b : ℤ):ℝ)| < 1)
    (hq : |((u^2*(w-v)*q*l*a-v^2*(w-u)*p*l*b+w^2*(v-u)*p*q*c-
             2*vand u v w*a*b*c : ℤ):ℝ)| < 1) : False := by
  have hL := int_zero hl
  have hQ := int_zero hq
  have na : (a:ℚ)≠0 := by exact_mod_cast ha
  have nb : (b:ℚ)≠0 := by exact_mod_cast hb
  have nc : (c:ℚ)≠0 := by exact_mod_cast hc
  apply no_rational_triple (u:=(u:ℚ)) (v:=(v:ℚ)) (w:=(w:ℚ)) (a:=(p:ℚ)/a)
    (b:=(q:ℚ)/b) (c:=(l:ℚ)/c) (by exact_mod_cast huv) (by exact_mod_cast huw)
    (by exact_mod_cast hvw)
  · have eq : (((w:ℚ)-v)*p*b*c-((w:ℚ)-u)*q*a*c+((v:ℚ)-u)*l*a*b) = 0 := by
      exact_mod_cast hL
    unfold line
    field_simp
    linear_combination eq
  · unfold vand at hQ
    have eq : (u:ℚ)^2*(w-v)*q*l*a-(v:ℚ)^2*(w-u)*p*l*b+(w:ℚ)^2*(v-u)*p*q*c-
        2*((v-u)*(w-u)*(w-v):ℚ)*a*b*c=0 := by exact_mod_cast hQ
    unfold quad vand
    field_simp
    linear_combination (a*b*c:ℚ)*eq

private theorem three_weights {a b c x y z K T : ℝ}
    (hK : 0 ≤ K) (ha : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K)
    (hx : |x| ≤ T) (hy : |y| ≤ T) (hz : |z| ≤ T) :
    |a*x-b*y+c*z| ≤ 3*K*T := by
  calc _ ≤ |a*x|+|b*y|+|c*z| := abs_three _ _ _
       _ ≤ K*T+K*T+K*T := by
         simp only [abs_mul]
         gcongr
       _ = _ := by ring

private theorem linear_term {p a A b c E S : ℝ}
    (hp : |p-a*A| ≤ E) (hb : |b| ≤ S) (hc : |c| ≤ S) :
    |(p-a*A)*b*c| ≤ E*S^2 := by
  have hE := (abs_nonneg _).trans hp
  have hS := (abs_nonneg _).trans hb
  rw [abs_mul,abs_mul,pow_two,←mul_assoc]
  gcongr

private theorem quad_term {a b c p q B C E S L : ℝ} (hS : 0 ≤ S)
    (ha : |a| ≤ S) (hb : |b| ≤ S) (hc : |c| ≤ S) (hB : |B| ≤ L) (hC : |C| ≤ L)
    (hE : E ≤ S*L) (hp : |p-b*B| ≤ E) (hq : |q-c*C| ≤ E) :
    |a*(p*q-(b*B)*(c*C))| ≤ 3*L*E*S^2 := by
  have bB : |b*B| ≤ S*L := by rw [abs_mul]; gcongr
  have cC : |c*C| ≤ S*L := by rw [abs_mul]; gcongr
  calc _ = |a| * |p*q-(b*B)*(c*C)| := abs_mul _ _
       _ ≤ S*(3*(S*L)*E) := mul_le_mul ha (pair_error hE hp hq bB cC) (abs_nonneg _) hS
       _ = _ := by ring

/-- Both cleared integer residuals are controlled by a constant times E S².
The coefficients and affine sample heights have separate fixed bounds K,L. -/
theorem residual_bounds {u v w A B C a b c p q l K L S E : ℝ}
    (hl : line u v w A B C = 0) (hq : quad u v w A B C = 2*vand u v w)
    (hK : 0 ≤ K) (hS : 0 ≤ S) (he : E ≤ S*L)
    (hA : |A| ≤ L) (hB : |B| ≤ L) (hC : |C| ≤ L)
    (ha : |a| ≤ S) (hb : |b| ≤ S) (hc : |c| ≤ S)
    (hp : |p-a*A| ≤ E) (hr : |q-b*B| ≤ E) (ht : |l-c*C| ≤ E)
    (hlin : |w-v| ≤ K ∧ |w-u| ≤ K ∧ |v-u| ≤ K)
    (hquad : |u^2*(w-v)| ≤ K ∧ |v^2*(w-u)| ≤ K ∧ |w^2*(v-u)| ≤ K) :
    |(w-v)*p*b*c-(w-u)*q*a*c+(v-u)*l*a*b| ≤ 3*K*E*S^2 ∧
    |u^2*(w-v)*q*l*a-v^2*(w-u)*p*l*b+w^2*(v-u)*p*q*c-
             2*vand u v w*a*b*c| ≤ 9*K*L*E*S^2 := by
  unfold line at hl
  unfold quad at hq
  constructor
  · have h := three_weights hK hlin.1 hlin.2.1 hlin.2.2
      (linear_term hp hb hc) (linear_term hr ha hc) (linear_term ht ha hb)
    convert h using 1
    · congr 1; linear_combination a*b*c*hl
    · ring
  · have h := three_weights hK hquad.1 hquad.2.1 hquad.2.2
      (quad_term hS ha hb hc hB hC he hr ht)
      (quad_term hS hb ha hc hA hC he hp ht)
      (quad_term hS hc ha hb hA hB he hp hr)
    convert h using 1
    · congr 1; linear_combination a*b*c*hq
    · ring

/-- Quantitative three-shift exclusion for the fixed irrational intercept.
S bounds every multiplier, E bounds the unnormalized errors. -/
theorem exclude_three_affine (u v w a b c p q l : ℤ) (x K L S E : ℝ)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hK : 0 ≤ K) (hS : 0 ≤ S) (he : E ≤ S*L)
    (hA : |(u:ℝ)*x-Real.sqrt 2| ≤ L) (hB : |(v:ℝ)*x-Real.sqrt 2| ≤ L)
    (hC : |(w:ℝ)*x-Real.sqrt 2| ≤ L)
    (sa : |(a:ℝ)| ≤ S) (sb : |(b:ℝ)| ≤ S) (sc : |(c:ℝ)| ≤ S)
    (hp : |(p:ℝ)-a*((u:ℝ)*x-Real.sqrt 2)| ≤ E)
    (hr : |(q:ℝ)-b*((v:ℝ)*x-Real.sqrt 2)| ≤ E)
    (ht : |(l:ℝ)-c*((w:ℝ)*x-Real.sqrt 2)| ≤ E)
    (hlin : |(w:ℝ)-v| ≤ K ∧ |(w:ℝ)-u| ≤ K ∧ |(v:ℝ)-u| ≤ K)
    (hquad : |(u:ℝ)^2*(w-v)| ≤ K ∧ |(v:ℝ)^2*(w-u)| ≤ K ∧ |(w:ℝ)^2*(v-u)| ≤ K)
    (smallL : 3*K*E*S^2 < 1) (smallQ : 9*K*L*E*S^2 < 1) : False := by
  have h := affine_eval (u:ℝ) (v:ℝ) (w:ℝ) x (-Real.sqrt 2)
  simp only [← sub_eq_add_neg, neg_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  obtain ⟨linear,quadratic⟩ := residual_bounds h.1 (h.2.trans (mul_comm _ _))
    hK hS he hA hB hC sa sb sc hp hr ht hlin hquad
  apply no_small_residuals u v w p q l huv huw hvw ha hb hc
  · push_cast
    exact linear.trans_lt smallL
  · unfold vand at *
    push_cast
    exact quadratic.trans_lt smallQ

/-- A small nonzero integer multiplier takes the phase close to an integer. -/
def Resonant (θ S E : ℝ) : Prop :=
  ∃ s p : ℤ, 0 < s ∧ (s:ℝ) ≤ S ∧ |(p:ℝ)-s*θ| ≤ E

theorem resonant_int_add (θ S E : ℝ) (m : ℤ) :
    Resonant (θ+m) S E ↔ Resonant θ S E := by
  constructor
  · rintro ⟨s,p,hs,cap,h⟩
    refine ⟨s,p-s*m,hs,cap,?_⟩
    push_cast
    convert h using 1
    ring_nf
  · rintro ⟨s,p,hs,cap,h⟩
    refine ⟨s,p+s*m,hs,cap,?_⟩
    push_cast
    convert h using 1
    ring_nf

/-- In any bounded triple of distinct integral slopes at least one phase
has no resonance. Its radius condition is E S² < 1 / (27 U⁴). -/
theorem one_of_three {u v w : ℤ} {U x S E : ℝ} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hu : (u:ℝ) ∈ Set.Icc 0 U) (hv : (v:ℝ) ∈ Set.Icc 0 U)
    (hw : (w:ℝ) ∈ Set.Icc 0 U) (hU : 1 ≤ U) (hx : x ∈ Set.Icc 0 1)
    (hS : 1 ≤ S) (hE : E ≤ 1) (small : 27*U^4*E*S^2 < 1) :
    ¬ Resonant ((u:ℝ)*x-Real.sqrt 2) S E ∨
    ¬ Resonant ((v:ℝ)*x-Real.sqrt 2) S E ∨
    ¬ Resonant ((w:ℝ)*x-Real.sqrt 2) S E := by
  by_contra! bad
  obtain ⟨⟨a,p,ha,sa,hp⟩,⟨b,q,hb,sb,hr⟩,⟨c,l,hc,sc,ht⟩⟩ := bad
  have u0 : 0 ≤ U := by linarith
  have s0 : 0 ≤ S := by linarith
  have e0 : 0 ≤ E := (abs_nonneg _).trans hp
  have large : U ≤ U^3 := by
    have h2 : 1 ≤ U^2 := one_le_pow₀ hU
    nlinarith [mul_nonneg u0 (sub_nonneg.mpr h2)]
  have gap (z z' : ℝ) (hz : z ∈ Set.Icc 0 U) (hz' : z' ∈ Set.Icc 0 U) :
      |z-z'| ≤ U := abs_le.mpr ⟨by linarith [hz.1,hz'.2],by linarith [hz.2,hz'.1]⟩
  have coeff (z d : ℝ) (hz : z ∈ Set.Icc 0 U) (hd : |d| ≤ U) : |z^2*d| ≤ U^3 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg z)]
    calc z^2*|d| ≤ U^2*U := by gcongr; exact hz.1; exact hz.2
         _ = _ := by ring
  have htall (z : ℝ) (hz : z ∈ Set.Icc 0 U) : |z*x-Real.sqrt 2| ≤ 3*U := by
    have bound : z*x ≤ U*1 := mul_le_mul hz.2 hx.2 hx.1 u0
    have rt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    exact abs_le.mpr ⟨by linarith [mul_nonneg hz.1 hx.1],
      by linarith [Real.sqrt_nonneg 2]⟩
  have aa : 0 ≤ (a:ℝ) := by exact_mod_cast ha.le
  have bb : 0 ≤ (b:ℝ) := by exact_mod_cast hb.le
  have cc : 0 ≤ (c:ℝ) := by exact_mod_cast hc.le
  apply exclude_three_affine u v w a b c p q l x (U^3) (3*U) S E huv huw hvw
    ha.ne' hb.ne' hc.ne' (by positivity) s0 (by nlinarith [one_le_mul_of_one_le_of_one_le hS hU])
    (htall _ hu) (htall _ hv) (htall _ hw)
    (by simpa [abs_of_nonneg aa] using sa) (by simpa [abs_of_nonneg bb] using sb)
    (by simpa [abs_of_nonneg cc] using sc) hp hr ht
    ⟨(gap _ _ hw hv).trans large,(gap _ _ hw hu).trans large,(gap _ _ hv hu).trans large⟩
    ⟨coeff _ _ hu (gap _ _ hw hv),coeff _ _ hv (gap _ _ hw hu),coeff _ _ hw (gap _ _ hv hu)⟩
  · have k : 3*U^3 ≤ 27*U^4 := by
      nlinarith [mul_nonneg (pow_nonneg u0 3) (sub_nonneg.mpr hU),pow_nonneg u0 3]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k e0) (sq_nonneg S))).trans_lt small
  · convert small using 1
    ring

/-- Difference of two scalar lifts is a forbidden short multiple of the
common conductor if both conjugate coordinates are small. -/
theorem scalar_gap {θ A B T : ℝ} {u v p q : ℤ}
    (avoid : ∀ n z : ℤ, n ≠ 0 → |n| ≤ T → 2*A < |(n:ℝ)*θ-z|)
    (hp : |(u:ℝ)*θ-p-B| ≤ A) (hq : |(v:ℝ)*θ-q-B| ≤ A) (hne : u ≠ v) :
    T < |((u-v:ℤ):ℝ)| := by
  by_contra! small
  have lb := avoid (u-v) (p-q) (sub_ne_zero.mpr hne) (by simpa using small)
  push_cast at lb
  have ub := abs_sub ((u:ℝ)*θ-p-B) ((v:ℝ)*θ-q-B)
  have eq : ((u:ℝ)-v)*θ-(p-q) = ((u:ℝ)*θ-p-B)-((v:ℝ)*θ-q-B) := by ring
  rw [eq] at lb
  linarith

end DecimalBlocks.PrimeStrideCluster
