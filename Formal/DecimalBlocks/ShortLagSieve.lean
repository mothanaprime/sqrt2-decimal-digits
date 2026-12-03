import DecimalBlocks.QuadraticWindows
import Mathlib.NumberTheory.DiophantineApproximation.Basic

namespace DecimalBlocks.ShortLagSieve

/-- Denominator of a decimal point fixed by the d-th iterate. -/
def rep (d : ℕ) : ℤ := 10^d-1

/-- A lag return at depth w, with its strict endpoints. -/
def Hit (t : ℝ) (w d : ℕ) : Prop :=
  ∃ a : ℤ, |(rep d : ℝ)*t - a| < 1/(10:ℝ)^w

private theorem rep_add (d e : ℕ) : rep (d+e) = 10^e*rep d+rep e := by
  simp only [rep,pow_add]
  ring

private theorem rep_nonneg (d : ℕ) : 0 ≤ rep d := by
  dsimp [rep]
  have := one_le_pow₀ (by decide : (1:ℤ) ≤ 10) (n:=d)
  omega

private theorem rep_pos {d : ℕ} (hd : 0<d) : 0 < rep d := by
  have h := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) (show 1 ≤ d by omega)
  simp only [pow_one] at h
  dsimp [rep]
  omega

private theorem rep_mono {d e : ℕ} (h : d ≤ e) : rep d ≤ rep e := by
  dsimp [rep]
  exact sub_le_sub_right (pow_le_pow_right₀ (by decide) h) _

private theorem nine_dvd (d : ℕ) : 9 ∣ rep d := by
  induction d with
  | zero => simp [rep]
  | succ d ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨10*r+1,?_⟩
    rw [rep_add,hr]
    simp [rep]
    ring

/-- For d,D ≤ w, both short-arc witnesses determine the same rational label. -/
theorem same_label (t : ℝ) {d D w : ℕ} (hd : d≤w) (hD : D≤w) {a b : ℤ}
    (ha : |(rep d : ℝ)*t - a| < 1/(10:ℝ)^w)
    (hb : |(rep D : ℝ)*t - b| < 1/(10:ℝ)^w) :
    rep d * b = rep D * a := by
  have L (u : ℕ) (hu : u≤w) : (rep u:ℝ) ≤ (10:ℝ)^w := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) hu
    simp only [rep,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one]
    linarith
  have pos : 0 < (10:ℝ)^w := by positivity
  have small (u : ℕ) (hu : u≤w) (v : ℝ) (hv : |v| < 1/(10:ℝ)^w) :
      |(rep u:ℝ)*v| < 1 := by
    rw [abs_mul,abs_of_nonneg (by exact_mod_cast rep_nonneg u)]
    calc (rep u:ℝ)*|v| ≤ (10:ℝ)^w*|v| := mul_le_mul_of_nonneg_right (L u hu) (abs_nonneg _)
         _ < (10:ℝ)^w*(1/(10:ℝ)^w) := mul_lt_mul_of_pos_left hv pos
         _ = 1 := by field_simp
  have h1 := abs_lt.mp (small D hD _ ha)
  have h2 := abs_lt.mp (small d hd _ hb)
  have n1 : (-2:ℝ) < (rep d:ℝ)*b-(rep D:ℝ)*a := by linarith
  have n2 : (rep d:ℝ)*b-(rep D:ℝ)*a < 2 := by linarith
  have nn1 : (-2:ℤ) < rep d*b-rep D*a := by exact_mod_cast n1
  have nn2 : rep d*b-rep D*a < (2:ℤ) := by exact_mod_cast n2
  have dv : 9 ∣ rep d*b-rep D*a :=
    dvd_sub ((nine_dvd d).mul_right _) ((nine_dvd D).mul_right _)
  omega

private def Compatible (D : ℕ) (a : ℤ) (d : ℕ) : Prop := rep D ∣ rep d*a

private theorem compatible_add {D d : ℕ} {a : ℤ} (h : Compatible D a d) (e : ℕ) :
    Compatible D a (d+e) ↔ Compatible D a e := by
  change rep D ∣ rep (d+e)*a ↔ rep D ∣ rep e*a
  rw [rep_add,add_mul,mul_assoc]
  exact dvd_add_right (h.mul_left _)

/-- Membership in the rational label determined by the lag D and numerator b. -/
def InLabel (t : ℝ) (w D : ℕ) (b : ℤ) (d : ℕ) : Prop :=
  ∃ a : ℤ, |(rep d:ℝ)*t-a| < 1/(10:ℝ)^w ∧ rep d*b=rep D*a

private theorem label_iff_compatible {D w : ℕ} (t : ℝ) {b : ℤ} (Dpos : 0<D)
    (hb : |(rep D : ℝ)*t - b| < 1/(10:ℝ)^w) {d : ℕ} (hd : d≤D) :
    InLabel t w D b d ↔ Compatible D b d := by
  constructor
  · rintro ⟨a,_,ha⟩
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,?_,ha⟩
    have scale : (0:ℝ) < rep D := by exact_mod_cast rep_pos Dpos
    have eq : (rep D:ℝ)*((rep d:ℝ)*t-a) = (rep d:ℝ)*((rep D:ℝ)*t-b) := by
      have hr : (rep d:ℝ)*b=(rep D:ℝ)*a := by exact_mod_cast ha
      linarith
    have av := congrArg abs eq
    simp only [abs_mul,abs_of_pos scale,abs_of_nonneg (show (0:ℝ) ≤ rep d by exact_mod_cast rep_nonneg d)] at av
    apply lt_of_mul_lt_mul_left (a := (rep D:ℝ))
    rw [av]
    calc (rep d:ℝ)*_ ≤ (rep D:ℝ)*_ := mul_le_mul_of_nonneg_right (by exact_mod_cast rep_mono hd) (abs_nonneg _)
         _ < _ := mul_lt_mul_of_pos_left hb scale
    exact scale.le

/-- At every depth, a fixed rational label occurs precisely at multiples of a
single lag up to its last occurrence. -/
theorem label_class {D w : ℕ} (t : ℝ) (Dpos : 0<D) {a : ℤ}
    (ha : |(rep D:ℝ)*t-a| < 1/(10:ℝ)^w) :
    ∃ p : ℕ, 0<p ∧ p∣D ∧ ∀ d≤D, (InLabel t w D a d ↔ p∣d) := by
  classical
  have ex : ∃ p, 0<p ∧ Compatible D a p := ⟨D,Dpos,a,rfl⟩
  let p := Nat.find ex
  obtain ⟨pp,pc⟩ := Nat.find_spec ex
  change 0 < p at pp
  change Compatible D a p at pc
  have iff_dvd (d : ℕ) : Compatible D a d ↔ p ∣ d := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hd : d=0
      · subst d; simp [Compatible,rep]
      by_cases large : p ≤ d
      · obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le large
        have smaller : r < d := by omega
        rw [er,compatible_add pc,ih r smaller,Nat.dvd_add_right (dvd_refl p)]
      · constructor
        · intro hc
          have minp : p ≤ d := Nat.find_min' ex ⟨by omega,hc⟩
          omega
        · intro hpd
          exact False.elim (large (Nat.le_of_dvd (by omega) hpd))
  exact ⟨p,pp,(iff_dvd D).mp ⟨a,rfl⟩,fun d hd =>
    (label_iff_compatible t Dpos ha hd).trans (iff_dvd d)⟩

/-- If all tested lags are no bigger than the observation depth, the entire
nonempty row has just one label up to its last hit. -/
theorem hits_are_multiples {D w : ℕ} (t : ℝ) (Dpos : 0<D) (Dw : D≤w)
    (hit : Hit t w D) :
    ∃ p : ℕ, 0<p ∧ p∣D ∧ ∀ d≤D, (Hit t w d ↔ p∣d) := by
  obtain ⟨b,hb⟩ := hit
  obtain ⟨p,pp,pD,cls⟩ := label_class t Dpos hb
  refine ⟨p,pp,pD,fun d hd => ?_⟩
  rw [←cls d hd]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,ha,same_label t (hd.trans Dw) Dw ha hb⟩
  · rintro ⟨a,ha,_⟩
    exact ⟨a,ha⟩

/-- A pair of compatible deep returns for the actual square-root orbit costs
w+D decimal positions, except for the initial position i and twice the shorter lag. -/
theorem quadratic_budget_of_label {i d D w : ℕ} (dp : 0<d) (order : d≤D) {a b : ℤ}
    (hb : |(rep D:ℝ)*decimalTail (Real.sqrt 2) i-b| < 1/(10:ℝ)^w)
    (label : rep d*b=rep D*a) : w+D ≤ i+2*d := by
  let t := decimalTail (Real.sqrt 2) i
  change |(rep D:ℝ)*t-b| < _ at hb
  let s := Rat.divInt a (rep d)
  have dpR : (0:ℝ) < rep d := by exact_mod_cast rep_pos dp
  have DpR : (0:ℝ) < rep D := by exact_mod_cast rep_pos (dp.trans_le order)
  have labelR : (rep d:ℝ)*b=(rep D:ℝ)*a := by exact_mod_cast label
  have sr : (s:ℝ)=(a:ℝ)/(rep d:ℝ) := by simp [s,Rat.divInt_eq_div]
  have Ds : (rep D:ℝ)*(s:ℝ) = b := by
    rw [sr,←mul_div_assoc,div_eq_iff dpR.ne']
    linarith only [labelR]
  have prec : (rep D:ℝ)*|t-(s:ℝ)| * (10:ℝ)^w < 1 := by
    rw [←abs_of_pos DpR,←abs_mul,mul_sub,Ds]
    exact (lt_div_iff₀ (by positivity)).mp hb
  have den : (s.den:ℝ) ≤ (10:ℝ)^d := by
    have h := Int.le_of_dvd (rep_pos dp) (Rat.den_dvd a (rep d))
    have h' : (s.den:ℝ) ≤ (rep d:ℝ) := by exact_mod_cast h
    simp only [rep,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one] at h'
    linarith
  have norm := sqrt_two_tail_separation i s
  change 1 ≤ 5*(10:ℝ)^i*(s.den:ℝ)^2*|t-(s:ℝ)| at norm
  have norm' : 1 ≤ (5*(10:ℝ)^(i+2*d))*|t-(s:ℝ)| := by
    apply norm.trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [pow_add,mul_comm 2 d,pow_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) den 2) (by positivity)
  let K := 5*(10:ℝ)^(i+2*d)
  let U := (rep D:ℝ)*(10:ℝ)^w
  have Up : 0<U := by dsimp [U]; positivity
  have Kp : 0<K := by dsimp [K]; positivity
  have upper : U<K := by
    change 1 ≤ K*|t-(s:ℝ)| at norm'
    have small : U*|t-(s:ℝ)| < 1 := by dsimp [U]; linarith only [prec]
    calc U = U*1 := by ring
         _ ≤ U*(K*|t-(s:ℝ)|) := mul_le_mul_of_nonneg_left norm' Up.le
         _ = K*(U*|t-(s:ℝ)|) := by ring
         _ < K*1 := mul_lt_mul_of_pos_left small Kp
         _ = K := mul_one K
  have tD : (10:ℝ)^D ≤ 2*(rep D:ℝ) := by
    simp only [rep,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one] at DpR ⊢
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10)
      (show 1≤D by omega)
    norm_num at h
    linarith
  by_contra! bad
  have large := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
      (show i+2*d+1 ≤ w+D by omega)
  rw [pow_succ,pow_add (10:ℝ) w D] at large
  have lo := mul_le_mul_of_nonneg_left tD (show 0≤(10:ℝ)^w by positivity)
  dsimp [K,U] at upper
  linarith only [lo,large,upper]

/-- A larger lag sharing a rational label amplifies the depth of the smaller
one by the full difference of their exponents. -/
theorem label_depth_gain {d D w : ℕ} (t : ℝ) (dp : 0<d) (order : d≤D) {a b : ℤ}
    (hb : |(rep D:ℝ)*t-b| < 1/(10:ℝ)^w) (label : rep d*b=rep D*a) :
    |(rep d:ℝ)*t-a| < 1/(10:ℝ)^(w+(D-d)) := by
  let r := D-d
  have eqD : D=d+r := by dsimp [r]; omega
  have scale : (0:ℝ)<rep D := by exact_mod_cast rep_pos (dp.trans_le order)
  have grZ : (10:ℤ)^r*rep d ≤ rep D := by
    conv_rhs => rw [eqD,rep_add]
    linarith only [rep_nonneg r]
  have gr : (10:ℝ)^r*(rep d:ℝ) ≤ (rep D:ℝ) := by exact_mod_cast grZ
  have lr : (rep d:ℝ)*b=(rep D:ℝ)*a := by exact_mod_cast label
  have eq : (rep D:ℝ)*((rep d:ℝ)*t-a)=(rep d:ℝ)*((rep D:ℝ)*t-b) := by linarith only [lr]
  have av := congrArg abs eq
  simp only [abs_mul,abs_of_pos scale,abs_of_nonneg (show (0:ℝ) ≤ rep d by exact_mod_cast rep_nonneg d)] at av
  have tight : (10:ℝ)^r*|(rep d:ℝ)*t-a| ≤ |(rep D:ℝ)*t-b| := by
    apply (mul_le_mul_left scale).mp
    rw [mul_left_comm (rep D:ℝ) ((10:ℝ)^r),av,←mul_assoc]
    exact mul_le_mul_of_nonneg_right gr (abs_nonneg _)
  have tiny := tight.trans_lt hb
  change _ < 1/(10:ℝ)^(w+r)
  rw [pow_add,lt_div_iff₀ (by positivity)]
  have h := (lt_div_iff₀ (by positivity)).mp tiny
  linarith only [h]

/-- Before position w, at most one of the first w positive lags can hit
with precision 10^-w on the square-root orbit. -/
theorem early_two_impossible {i d D w : ℕ} (dp : 0<d) (ord : d<D) (Dw : D≤w)
    (hd : Hit (decimalTail (Real.sqrt 2) i) w d)
    (hD : Hit (decimalTail (Real.sqrt 2) i) w D) : w ≤ i := by
  let t := decimalTail (Real.sqrt 2) i
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := hD
  obtain ⟨p,pp,pD,classes⟩ := label_class t (dp.trans ord) hb
  have pd : p∣d := (classes d ord.le).mp ⟨a,ha,same_label t (ord.le.trans Dw) Dw ha hb⟩
  have p_le_d := Nat.le_of_dvd dp pd
  obtain ⟨v,veq⟩ := pD
  have nontriv : 2≤v := by
    by_contra! small
    have options : v=0 ∨ v=1 := by omega
    rcases options with rfl | rfl
    · simp only [Nat.mul_zero] at veq
      omega
    · simp only [Nat.mul_one] at veq
      omega
  have two : 2*p ≤ D := by rw [veq, Nat.mul_comm p v]; exact Nat.mul_le_mul_right _ nontriv
  obtain ⟨u,_,lab⟩ := (classes p (by omega)).mpr (dvd_refl p)
  have budget := quadratic_budget_of_label pp (by omega) hb lab
  omega

/-- After dividing both lag denominators by their gcd, same-label double
hits are exactly the returns on one narrower arc. -/
theorem same_label_iff_shorter_arc {p q : ℕ} (hp : 0<p) (pq : p≤q) (cop : p.Coprime q)
    (t ρ : ℝ) :
    (∃ a b : ℤ, |(p:ℝ)*t-a| < ρ ∧ |(q:ℝ)*t-b| < ρ ∧ (q:ℤ)*a=p*b) ↔
    ∃ z : ℤ, |t-z| < ρ/(q:ℝ) := by
  have qr : (0:ℝ)<q := by exact_mod_cast hp.trans_le pq
  have pr : (0:ℝ)<p := by exact_mod_cast hp
  constructor
  · rintro ⟨a,b,_,hb,det⟩
    obtain ⟨s,v,bez⟩ := cop.cast (R:=ℤ)
    let z := s*a+v*b
    have bz : b=(q:ℤ)*z := by
      calc b = (s*p+v*q)*b := by rw [bez,one_mul]
           _ = (q:ℤ)*z := by dsimp [z]; linear_combination -s*det
    rw [bz,Int.cast_mul,Int.cast_natCast,←mul_sub,abs_mul,abs_of_pos qr] at hb
    exact ⟨z,(lt_div_iff₀ qr).mpr (by linarith only [hb])⟩
  · rintro ⟨z,hz⟩
    have eb := (lt_div_iff₀ qr).mp hz
    have ea := (mul_le_mul_of_nonneg_left (show (p:ℝ)≤q by exact_mod_cast pq)
      (abs_nonneg (t-z))).trans_lt eb
    refine ⟨(p:ℤ)*z,(q:ℤ)*z,?_,?_,by ring⟩
    · rw [Int.cast_mul,Int.cast_natCast,←mul_sub,abs_mul,abs_of_pos pr]
      linarith only [ea]
    · rw [Int.cast_mul,Int.cast_natCast,←mul_sub,abs_mul,abs_of_pos qr]
      linarith only [eb]

/-- The full exponential gain in the normalized error of a replicated label. -/
theorem label_error_gain {d g : ℕ} (t : ℝ) (r : ℚ) {N : ℝ}
    (per : (r.den:ℤ) ≤ rep g) (long : 2*g≤d)
    (hit : |(rep d:ℝ)*(t-r)| < 1/N) :
    (10:ℝ)^(d-2*g)*(r.den:ℝ)^2*|t-r| < 1/N := by
  have dr : (r.den:ℝ) ≤ (10:ℝ)^g-1 := by
    have h : (r.den:ℝ) ≤ (rep g:ℝ) := by exact_mod_cast per
    simpa [rep] using h
  let e := d-2*g
  have deq : d=2*g+e := by dsimp [e]; omega
  have one := one_le_pow₀ (by norm_num : (1:ℝ)≤10) (n:=g)
  have sq : (r.den:ℝ)^2 ≤ (rep (2*g):ℝ) := by
    have sqd := pow_le_pow_left₀ (show (0:ℝ)≤r.den by positivity) dr 2
    simp only [rep,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one]
    rw [Nat.mul_comm 2 g,pow_mul]
    nlinarith only [sqd,one]
  have scaled : (10:ℤ)^e*rep (2*g) ≤ rep d := by
    conv_rhs => rw [deq,rep_add]
    linarith only [rep_nonneg e]
  have bound := (mul_le_mul_of_nonneg_left sq (show 0≤(10:ℝ)^e by positivity)).trans
    (show (10:ℝ)^e*(rep (2*g):ℝ) ≤ rep d by exact_mod_cast scaled)
  rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ rep d by exact_mod_cast rep_nonneg d)] at hit
  exact (mul_le_mul_of_nonneg_right bound (abs_nonneg _)).trans_lt hit

/-- A sufficiently long lag relative to the denominator period places its
rational label within Legendre's bound for a true continued-fraction convergent. -/
theorem label_legendre {d g : ℕ} (t : ℝ) (r : ℚ) {N : ℝ} (hN : 2≤N)
    (per : (r.den:ℤ) ≤ rep g) (long : 2*g≤d)
    (hit : |(rep d:ℝ)*(t-r)| < 1/N) :
    (r.den:ℝ)^2*|t-r| < 1/N ∧ ∃ n, r=t.convergent n := by
  have gain := label_error_gain t r per long hit
  have scale := one_le_pow₀ (by norm_num : (1:ℝ)≤10) (n:=d-2*g)
  have weak := mul_le_mul_of_nonneg_right scale (sq_nonneg (r.den:ℝ))
  rw [one_mul] at weak
  have tiny := (mul_le_mul_of_nonneg_right weak (abs_nonneg (t-(r:ℝ)))).trans_lt gain
  refine ⟨tiny,Real.exists_rat_eq_convergent ?_⟩
  have pos : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  apply (lt_div_iff₀ (by positivity)).mpr
  have tw := tiny.trans_le (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hN)
  linarith only [tw]

/-- A lag D at least twice the shorter label period gives a convergent of the
actual anchor. The hit numerator b and the shared integer label are explicit. -/
theorem replicated_label_convergent {g D w : ℕ} (t : ℝ) (gp : 0<g) (wp : 0<w)
    (long : 2*g≤D) {a b : ℤ} (hb : |(rep D:ℝ)*t-b| < 1/(10:ℝ)^w)
    (label : rep g*b=rep D*a) :
    ∃ n, Rat.divInt a (rep g)=t.convergent n := by
  let r := Rat.divInt a (rep g)
  have bound : (r.den:ℤ) ≤ rep g := Int.le_of_dvd (rep_pos gp) (Rat.den_dvd a (rep g))
  have gr : (0:ℝ)<rep g := by exact_mod_cast rep_pos gp
  have rr : (r:ℝ)=(a:ℝ)/rep g := by simp [r,Rat.divInt_eq_div]
  have eq : (rep D:ℝ)*(r:ℝ)=b := by
    have lab : (rep g:ℝ)*b=(rep D:ℝ)*a := by exact_mod_cast label
    rw [rr,←mul_div_assoc,div_eq_iff gr.ne']
    linarith only [lab]
  have hN : 2≤(10:ℝ)^w := by
    have m := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) (show 1≤w by omega)
    norm_num at m
    linarith
  apply (label_legendre t r hN bound long ?_).2
  rwa [mul_sub,eq]

/-- Replicated labels cannot have nearby minimal lags: the next replicated
lag h must exceed k plus the gain D−g already supplied by the first label. -/
theorem replicated_labels_separated {g h D k : ℕ} (t : ℝ)
    (gp : 0<g) (gh : g<h) (gD : g≤D) {a b c e : ℤ}
    (atD : |(rep D:ℝ)*t-b| < 1/(10:ℝ)^k) (first : rep g*b=rep D*a)
    (atTwo : |(rep (2*h):ℝ)*t-e| < 1/(10:ℝ)^k) (second : rep h*e=rep (2*h)*c)
    (distinct : rep g*c≠rep h*a) : k+(D-g)<h := by
  by_contra! overlap
  have ga := label_depth_gain t gp gD atD first
  have ha := label_depth_gain t (gp.trans gh) (by omega) atTwo second
  have shrink {u v : ℕ} (uv : u≤v) : 1/(10:ℝ)^v ≤ 1/(10:ℝ)^u :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) uv)
  exact distinct (same_label t gh.le (le_refl h) (ga.trans_le (shrink overlap))
    (ha.trans_le (shrink (by omega))))

/-- Multiplying the adjacent separation inequalities along a nonempty finite
list gives a product bound for all its extra replication counts. -/
theorem replicated_label_product (g J : ℕ → ℕ) (n k H : ℕ) (first : 0 < g 0)
    (separated : ∀ j < n, k + (J j*g j - g j) < g (j+1))
    (last : J n*g n < H) :
    (∏ j ∈ Finset.range (n+1), (J j-1)) < H := by
  have partialBound (m : ℕ) (hm : m≤n) :
      (∏ j ∈ Finset.range m, (J j-1)) * g 0 ≤ g m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have step := separated m (by omega)
      have prev := ih (by omega)
      rw [Finset.prod_range_succ]
      calc
        _ = (J m-1)*((∏ j ∈ Finset.range m, (J j-1))*g 0) := by ring
        _ ≤ (J m-1)*g m := Nat.mul_le_mul_left _ prev
        _ ≤ g (m+1) := by rw [Nat.sub_mul,one_mul]; omega
  have prev := partialBound n le_rfl
  rw [Finset.prod_range_succ]
  calc
    _ ≤ ((∏ j ∈ Finset.range n, (J j-1))*g 0)*(J n-1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ first)
    _ ≤ g n*(J n-1) := Nat.mul_le_mul_right _ prev
    _ ≤ J n*g n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
    _ < H := last

end DecimalBlocks.ShortLagSieve
