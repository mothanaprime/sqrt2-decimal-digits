import DecimalBlocks.ShiftedWordWaiting
import DecimalBlocks.ShiftedSevenCenters
import Mathlib.Data.Real.Irrational
import Mathlib.Data.List.Rotate

namespace DecimalBlocks.ShiftedWordReturnPairs

/-- Each hit reserves its actual waiting time on its chosen center.  Delays
may depend on both time and tag; only their sum at a time is bounded below. -/
theorem variable_occupancy {Tag : Type*} [Fintype Tag] {K M A rate : ℕ}
    (owner : Fin K → Tag → Fin M) (delay : Fin K → Tag → ℕ)
    (sameTime : ∀ t, Function.Injective (owner t))
    (gap : ∀ t s : Fin K, t.val < s.val → ∀ u v, owner t u = owner s v →
      t.val + delay t u ≤ s.val)
    (cap : ∀ t u, delay t u ≤ A) (cost : ∀ t, rate ≤ ∑ u, delay t u) :
    K * rate ≤ M * (K + A) := by
  classical
  let slot : (Σ t : Fin K, Σ u : Tag, Fin (delay t u)) → Fin M × Fin (K+A) :=
    fun ⟨t,u,i⟩ => ⟨owner t u, ⟨t.val+i.val, by
      have ht := t.isLt
      have hi := i.isLt
      have hc := cap t u
      omega⟩⟩
  have injective : Function.Injective slot := by
    rintro ⟨t,u,i⟩ ⟨s,v,j⟩ heq
    have hOwner : owner t u = owner s v := congrArg Prod.fst heq
    have hTime : t.val+i.val = s.val+j.val := congrArg (fun z : Fin M × Fin (K+A) => z.2.val) heq
    have hStart : t = s := by
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with lt | gt
      · have := gap t s lt u v hOwner
        have := i.isLt
        omega
      · have := gap s t gt v u hOwner.symm
        have := j.isLt
        omega
    subst s
    have hTag := sameTime t hOwner
    subst v
    have hIndex : i = j := Fin.ext (by omega)
    subst j
    rfl
  have total : (∑ t, ∑ u, delay t u) ≤ M * (K+A) := by
    simpa [Fintype.card_sigma] using Fintype.card_le_of_injective slot injective
  calc
    K*rate = ∑ _t : Fin K, rate := by simp
    _ ≤ ∑ t, ∑ u, delay t u := Finset.sum_le_sum (fun t _ => cost t)
    _ ≤ M*(K+A) := total

/-- Two centers for a word cylinder are constructed by alternating
those two return paths. The equations are exact and valid for any radix. -/
theorem alternating_cycle (p q a b : ℚ) (large : 1 < p*q) :
    let u := (q*a+b)/(p*q-1)
    let v := (p*b+a)/(p*q-1)
    p*u=a+v ∧ q*v=b+u := by
  dsimp
  have denominator_nonzero : p*q-1 ≠ 0 := by linarith
  constructor <;> field_simp [denominator_nonzero] <;> ring

/-- For the word 090 the two shortest return cylinders cannot cover the midpoint gap. -/
theorem incompatible_fast_090 (u v : ℝ) (left : u ≤ 91/1000) (right : 9/10 ≤ v) :
    1/2 < v-u := by linarith

/-- The normalized centers are the two 090 phases of 0.(090409). -/
theorem alternating_090 :
    let u : ℚ := 409090/999999
    let v : ℚ := 904090/999999
    10000*u=4090+v ∧ 100*v=90+u ∧ 0<u ∧ u<1/2 ∧ 1/2<v ∧ v<1 ∧ v-u<1/2 := by
  norm_num

/-- Touching open balls recover the entire irrational part of the unit interval,
including the cases where one of the balls has radius zero. -/
theorem rational_touching_cover {u v : ℚ} {x : ℝ} (irr : Irrational x)
    (left : u ≤ 1/2) (right : 1/2 ≤ v) (gap : v-u ≤ 1/2) :
    (0<x ∧ x<1) ↔ |x-(u:ℝ)| < u ∨ |x-(v:ℝ)| < 1-v := by
  have hl : (u:ℝ) ≤ 1/2 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    exact_mod_cast (le_div_iff₀ (by norm_num)).mp left
  have hr : (1:ℝ)/2 ≤ v := by
    apply (div_le_iff₀ (by norm_num)).mpr
    exact_mod_cast (div_le_iff₀ (by norm_num)).mp right
  have hg : (v:ℝ)-u ≤ 1/2 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    exact_mod_cast (le_div_iff₀ (by norm_num)).mp gap
  have neq : x ≠ 2*(u:ℝ) := by simpa using irr.ne_rat (2*u)
  constructor
  · rintro ⟨lo, hi⟩
    by_cases h : x < 2*(u:ℝ)
    · exact Or.inl (abs_lt.mpr ⟨by linarith, by linarith⟩)
    · have : 2*(u:ℝ) < x := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm neq)
      exact Or.inr (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · rintro (l | r)
    · obtain ⟨h₁,h₂⟩ := abs_lt.mp l
      exact ⟨by linarith,by linarith⟩
    · obtain ⟨h₁,h₂⟩ := abs_lt.mp r
      exact ⟨by linarith,by linarith⟩

theorem periodic_branch_denominator (p : ℕ) (hp : 0<p) (digit : ℤ) (x : ℝ)
    (fixed : (10:ℝ)^p*x=x+digit) : x=(digit:ℝ)/(10^p-1) := by
  have scale : 1 < (10:ℝ)^p := one_lt_pow₀ (by norm_num) (by omega)
  apply (eq_div_iff (by linarith : (10:ℝ)^p-1 ≠ 0)).mpr
  linarith only [fixed]

/-- If the first d comparison digits are strictly smaller on the right,
the open intervals of both realizations must overlap. -/
theorem strict_prefix_overlap {p q a c u v : ℝ}
    (left : a/p < u) (right : v < (c+1)/q)
    (separate : (c+1)/q - 1/2 ≤ a/p) : v-u<1/2 := by
  linarith only [left,right,separate]

/-- In the only possible equal-prefix case, the short periodic tail has two
exact repetend descriptions; this makes alternating strictly sufficient. -/
theorem tied_prefix_overlap {p q a w : ℚ} (large : 1<p*q) (hq : 1<q)
    (repetition : (p-1)*w = (q-1)*a) :
    let c := q/2+w
    let u := (q*a+c)/(p*q-1)
    let v := (p*c+a)/(p*q-1)
    v-u < 1/2 := by
  dsimp
  rw [←sub_div]
  apply (div_lt_iff₀ (by linarith : 0<p*q-1)).mpr
  linarith only [repetition,hq]

/-- The original (pre-word) center has the same period denominator:
each return edge restores the last digits w, hence so does its concatenation. -/
theorem glued_numerator {B p q w a c : ℤ} (left : B ∣ p*w+a-w)
    (right : B ∣ q*w+c-w) : B ∣ w*(p*q-1)+q*a+c := by
  have closure := dvd_add (dvd_mul_of_dvd_right left q) right
  convert closure using 1
  ring

/-- In a period-d word two length-d blocks differ by a rotation. Their
sums cannot differ by increasing the leading digit and keeping the rest. -/
theorem rotated_prefix_cannot_increase (head half k : ℕ) (positive : 0<half)
    (rest : List ℕ) : (head :: rest).rotate k ≠ (head+half) :: rest := by
  intro he
  have h := (List.rotate_perm (head :: rest) k).sum_eq
  rw [he] at h
  simp only [List.sum_cons] at h
  omega

/-- Equal sums after replacing a suffix by front zeroes force all its digits to vanish. -/
theorem tied_rotation_zero_suffix {preDigits suffix : List ℕ} {k j : ℕ}
    (tie : (preDigits++suffix).rotate j = List.replicate k 0 ++ preDigits) :
    suffix = List.replicate suffix.length 0 := by
  have sums := (List.rotate_perm (preDigits++suffix) j).sum_eq
  rw [tie] at sums
  simp at sums
  have zero : suffix.sum=0 := by omega
  clear sums tie
  induction suffix with
  | nil => rfl
  | cons a t ih =>
    simp only [List.sum_cons] at zero
    have ha : a=0 := by omega
    have ht : t.sum=0 := by omega
    subst a
    change 0 :: t = List.replicate (t.length+1) 0
    rw [List.replicate_succ]
    exact congrArg (List.cons 0) (ih ht)

theorem two_long_overlap {p q B w : ℚ} (hp : 1<p) (order : p≤q) (wide : 2*B≤p)
    (digit : 0≤w) : 2*((p-1)*(q/2+w)-(q-1)*(p/2-B+w)) < p*q-1 := by
  have first := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr order)
    (show 0 ≤ 2*w+1 by linarith)
  have second := mul_nonneg (sub_nonneg.mpr wide) (show 0≤q-1 by linarith)
  nlinarith only [first,second,hp]

/-- If R returns to its role after three decimal shifts and the three
digits are at least 772, taking the infimum gives the repeating lower bound. -/
theorem right_role_lower (R : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ R n)
    (step : ∀ n, 772 + R (n+3) ≤ 1000*R n) (n : ℕ) :
    772/999 ≤ R n := by
  have bounded : BddBelow (Set.range R) := ⟨0, by rintro _ ⟨i,rfl⟩; exact nonneg i⟩
  let m := sInf (Set.range R)
  have lb (i : ℕ) : m ≤ R i := csInf_le bounded ⟨i,rfl⟩
  have fixed : (772+m)/1000 ≤ m := by
    apply le_csInf (Set.range_nonempty R)
    rintro _ ⟨i,rfl⟩
    linarith only [lb (i+3),step i]
  linarith only [fixed,lb n]

theorem right_role_radius_cap (R : ℕ → ℝ) (r : ℝ) (nonneg : ∀ n, 0 ≤ R n)
    (step : ∀ n, 772 + R (n+3) ≤ 1000*R n)
    (right : ∀ n, R n+r ≤ 8/10) : r ≤ 272/9990 := by
  linarith only [right_role_lower R nonneg step 0,right 0]

/-- A third digit at least 3 on a right-hand visit forces the next smaller
radius threshold. -/
theorem exceptional_right_radius (R : ℕ → ℝ) (r : ℝ) (nonneg : ∀ n, 0 ≤ R n)
    (step : ∀ n, 772 + R (n+3) ≤ 1000*R n) (n : ℕ)
    (extra : 773 + R (n+3) ≤ 1000*R n) (right : R n+r ≤ 8/10) :
    r ≤ 272/9990 - 1/1000 := by
  linarith only [right_role_lower R nonneg step (n+3),extra,right]

theorem maximin_seven_cycle :
    let u : ℚ := 727/999
    let v : ℚ := 772/999
    u-7/10=277/9990 ∧ 8/10-v=272/9990 ∧ v-u<1/20 ∧
      (1:ℚ)/40 < 272/9990 ∧ 10*v=7+u ∧ 10*u=7+277/999 ∧ 10*(277/999:ℚ)=2+v := by
  norm_num

/-- Choose the inverse phase so that the center reaches the designated
numerator at reading time n. All three centers share denominator 999. -/
noncomputable def phaseCenter (a b c : ℝ) (n : ℕ) : ℝ :=
  (if n%3=0 then a else if n%3=1 then b else c)/999

private theorem triple_phase {t c : ℝ} {a : ℤ} (n : ℕ)
    (per : (10:ℝ)^3*t=t+a)
    (rotation : ∃ j : ℤ, (10:ℝ)^(n%3)*c=t+j) :
    ∃ m : ℤ, (10:ℝ)^n*c=t+m := by
  obtain ⟨j,hj⟩ := rotation
  obtain ⟨v,hv⟩ := PeriodicTargets.cycle per (n/3)
  refine ⟨v + (10:ℤ)^(3*(n/3))*j, ?_⟩
  conv_lhs => rw [show n = 3*(n/3)+n%3 by omega,pow_add,mul_assoc,hj,mul_add,hv]
  push_cast
  ring

/-- The balanced 727 cycle reads the actual digit by two homogeneous tests.
The only endpoint excluded is the terminating left endpoint of the digit cylinder. -/
theorem seven_iff_cycle727 (x : ℝ) (n : ℕ)
    (endpoint : Int.fract ((10:ℝ)^n*x) ≠ 7/10) :
    radixBlock 10 n 1 x = 7 ↔
      ShiftedSevenCenters.Hit x (phaseCenter 727 772 277 n) (277/9990) n ∨
      ShiftedSevenCenters.Hit x (phaseCenter 772 277 727 n) (272/9990) n := by
  have rem : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  have left : ∃ m : ℤ, (10:ℝ)^n * phaseCenter 727 772 277 n = 727/999+m := by
    apply triple_phase (a:=727) n (by norm_num)
    rcases rem with h | h | h
    · exact ⟨0, by norm_num [phaseCenter,h]⟩
    · exact ⟨7, by norm_num [phaseCenter,h]⟩
    · exact ⟨27, by norm_num [phaseCenter,h]⟩
  have right : ∃ m : ℤ, (10:ℝ)^n * phaseCenter 772 277 727 n = 772/999+m := by
    apply triple_phase (a:=772) n (by norm_num)
    rcases rem with h | h | h
    · exact ⟨0, by norm_num [phaseCenter,h]⟩
    · exact ⟨2, by norm_num [phaseCenter,h]⟩
    · exact ⟨72, by norm_num [phaseCenter,h]⟩
  obtain ⟨u,hu⟩ := left
  obtain ⟨v,hv⟩ := right
  rw [ShiftedSevenCenters.hit_iff hu (by norm_num) (by norm_num),
    ShiftedSevenCenters.hit_iff hv (by norm_num) (by norm_num), abs_lt, abs_lt,
    radixBlock_eq_floor_fract, pow_one, Int.floor_eq_iff]
  push_cast
  constructor
  · rintro ⟨lo,hi⟩
    have strict : 7/10 < Int.fract ((10:ℝ)^n*x) :=
      lt_of_le_of_ne (by linarith) (Ne.symm endpoint)
    by_cases mid : Int.fract ((10:ℝ)^n*x) ≤ 3/4
    · exact Or.inl ⟨by linarith,by linarith⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
  · rintro (h | h) <;> constructor <;> linarith [h.1,h.2]

end DecimalBlocks.ShiftedWordReturnPairs
