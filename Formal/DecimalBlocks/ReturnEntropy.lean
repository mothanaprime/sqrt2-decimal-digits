import DecimalBlocks.SingleOrbitLanguage
import DecimalBlocks.ForcingCriterion
import Mathlib.Tactic

namespace DecimalBlocks.ReturnEntropy

open Finset Filter SingleOrbitLanguage
open scoped Topology

/-- State zero remembers no boundary. State one follows 0 and a string of 2s,
while state two follows 9 and a string of 7s. -/
private def edge (q : Fin 3) (d : Fin 10) : Option (Fin 3) :=
  if q.val=1 ∧ d.val<2 ∨ q.val=2 ∧ 7<d.val then none
  else if d.val=0 ∨ q.val=1 ∧ d.val=2 then some 1
  else if d.val=9 ∨ q.val=2 ∧ d.val=7 then some 2
  else some 0

private noncomputable def lang : (n : ℕ) → Fin 3 → Finset (Fin n → Fin 10)
  | 0, _ => univ
  | n+1, q => univ.biUnion fun d : Fin 10 =>
    match edge q d with
    | none => ∅
    | some z => (lang n z).image (Fin.cons d)

private noncomputable def rate : ℝ := 5+Real.sqrt 21
private noncomputable def wt (q : Fin 3) : ℝ := if q.val=0 then 2 else Real.sqrt 21-3
private noncomputable def nextWt (q : Option (Fin 3)) : ℝ := q.elim 0 wt

private theorem wt_ge_one (q : Fin 3) : 1 ≤ wt q := by
  have h : (4:ℝ) ≤ Real.sqrt 21 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold wt
  split <;> linarith

private theorem weight_sum (q : Fin 3) :
    (∑ d : Fin 10, nextWt (edge q d)) = wt q * rate := by
  fin_cases q <;> norm_num [Fin.sum_univ_succ, nextWt, edge, wt, rate, Option.elim] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]

private theorem word_count (n : ℕ) (q : Fin 3) : ((lang n q).card:ℝ) ≤ wt q * rate^n := by
  induction n generalizing q with
  | zero => simpa [lang] using wt_ge_one q
  | succ n ih =>
    classical
    let F (d : Fin 10) : Finset (Fin (n+1) → Fin 10) :=
      match edge q d with
      | none => ∅
      | some z => (lang n z).image (Fin.cons d)
    have part (d : Fin 10) : ((F d).card:ℝ) ≤ nextWt (edge q d) * rate^n := by
      cases he : edge q d with
      | none => simp [F,he,nextWt]
      | some z =>
        have c : (((lang n z).image (Fin.cons (α:=fun _ : Fin (n+1) => Fin 10) d)).card:ℝ) ≤ (lang n z).card := by
          exact_mod_cast card_image_le
        simpa [F, he, nextWt] using c.trans (ih z)
    have bound := card_biUnion_le (s:=univ) (t:=F)
    calc
      ((lang (n+1) q).card:ℝ) ≤ ∑ d : Fin 10, ((F d).card:ℝ) := by exact_mod_cast bound
      _ ≤ ∑ d : Fin 10, nextWt (edge q d) * rate^n := sum_le_sum (fun d _ => part d)
      _ = wt q * rate^(n+1) := by rw [←sum_mul,weight_sum,pow_succ]; ring

private def inState (q : Fin 3) (y : ℝ) : Prop :=
  if q.val=1 then 2/9 ≤ y else if q.val=2 then y ≤ 7/9 else True

private theorem allowed_step (q : Fin 3) (d : Fin 10) (y : ℝ)
    (safe : 1/45 ≤ y ∧ y ≤ 44/45) (valid : inState q y)
    (lower : (d.val:ℝ) ≤ 10*y) (upper : 10*y < d.val+1) :
    ∃ z : Fin 3, edge q d = some z ∧ inState z (10*y-d.val) := by
  fin_cases q <;> fin_cases d <;> norm_num [inState,edge] at * <;>
    linarith [safe.1,safe.2]

private theorem covers_window (x : ℝ) (hx : 0≤x) (k : ℕ) :
    ∀ (n : ℕ), (∀ j < k, 1/45 ≤ decimalTail x (n+j) ∧ decimalTail x (n+j) ≤ 44/45) →
      ∀ q, inState q (decimalTail x n) →
      wordAt (realDigitStream x) k n ∈ lang k q := by
  induction k with
  | zero => intro n _ q _; exact mem_univ _
  | succ k ih =>
    intro n safe q valid
    let d := realDigitStream x n
    have dy : d.val = ⌊10*decimalTail x n⌋₊ := decimalDigit_eq_tail_floor hx _
    have nh : 0 ≤ 10*decimalTail x n := mul_nonneg (by norm_num) (Int.fract_nonneg _)
    have low : (d.val:ℝ) ≤ 10*decimalTail x n := dy ▸ Nat.floor_le nh
    have high : 10*decimalTail x n < (d.val:ℝ)+1 := dy ▸ Nat.lt_floor_add_one _
    obtain ⟨z,he,ok⟩ := allowed_step q d _ (by simpa using safe 0 (Nat.zero_lt_succ k)) valid low high
    have shift : decimalTail x (n+1) = 10*decimalTail x n - (d.val:ℝ) := by
      rw [decimalTail_step,Int.fract,dy,←Int.natCast_floor_eq_floor nh]
      simp
    rw [←shift] at ok
    apply mem_biUnion.mpr
    refine ⟨d, mem_univ _, ?_⟩
    rw [he]
    refine mem_image.mpr ⟨_,ih (n+1) (fun j hj => by
      simpa [Nat.add_assoc,Nat.add_comm 1] using safe (j+1) (by omega)) z ok,?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [d,wordAt]
    · simp [wordAt,Nat.add_assoc,add_comm 1]

private theorem covers (x : ℝ) (hx : 0≤x) (T : ℕ)
    (safe : ∀ n ≥ T, 1/45 ≤ decimalTail x n ∧ decimalTail x n ≤ 44/45) (k n : ℕ)
    (hn : T ≤ n) : ∀ q, inState q (decimalTail x n) →
      wordAt (realDigitStream x) k n ∈ lang k q :=
  covers_window x hx k n (fun j _ => safe (n+j) (by omega))

/-- Counts for neutral and boundary states of the open 1/45-hole automaton.
The two boundary states have equal counts under reflection. -/
def pathCounts : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 => let (a,b) := pathCounts k; (8*a+2*b,6*a+2*b)

private theorem pathCounts_exact (k : ℕ) (q : Fin 3) :
    (lang k q).card = if q.val=0 then (pathCounts k).1 else (pathCounts k).2 := by
  classical
  induction k generalizing q with
  | zero =>
    simp [lang,pathCounts]
  | succ k ih =>
    let F (d : Fin 10) : Finset (Fin (k+1) → Fin 10) :=
      match edge q d with
      | none => ∅
      | some z => (lang k z).image (Fin.cons d)
    have head (d : Fin 10) (w : Fin (k+1) → Fin 10) (hw : w ∈ F d) : w 0=d := by
      cases he : edge q d with
      | none => simp [F,he] at hw
      | some z =>
        simp only [F,he] at hw
        obtain ⟨u,_,rfl⟩ := mem_image.mp hw
        exact Fin.cons_zero ..
    have disj : ((univ : Finset (Fin 10)):Set (Fin 10)).PairwiseDisjoint F := by
      intro d _ e _ h
      exact disjoint_left.mpr fun w hw he => h ((head d w hw).symm.trans (head e w he))
    have cardF (d : Fin 10) : (F d).card = (edge q d).elim 0
        (fun z => if z.val=0 then (pathCounts k).1 else (pathCounts k).2) := by
      cases he : edge q d with
      | none => simp [F,he]
      | some z =>
        simp only [F,he,Option.elim]
        rw [card_image_of_injective _ (fun u v eq => funext fun i => by
          simpa only [Fin.cons_succ] using congrFun eq i.succ),ih z]
    change (univ.biUnion F).card = _
    rw [card_biUnion disj]
    simp only [cardF]
    obtain ⟨a,b,h⟩ : ∃ a b, pathCounts k=(a,b) := ⟨_,_,rfl⟩
    fin_cases q <;> norm_num [Fin.sum_univ_succ,edge,pathCounts,h,Option.elim] <;>
      split_ifs <;> omega

/-- Any finite sample of windows with all k starting positions inside the
closed safe interval uses at most the exact neutral-state path count. -/
theorem safe_sample_count (x : ℝ) (hx : 0≤x) (k : ℕ) (S : Finset ℕ)
    (safe : ∀ n ∈ S, ∀ j < k, 1/45 ≤ decimalTail x (n+j) ∧ decimalTail x (n+j) ≤ 44/45) :
    (S.image (wordAt (realDigitStream x) k)).card ≤ (pathCounts k).1 := by
  classical
  have sub : S.image (wordAt (realDigitStream x) k) ⊆ lang k 0 := by
    intro w hw
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hw
    exact covers_window x hx k n (safe n hn) 0 (by simp [inState])
  simpa [pathCounts_exact] using card_le_card sub

/-- Count all possible actual words, allowing T exceptional prefix starts. -/
theorem eventually_safe_word_count (x : ℝ) (hx : 0≤x) (T k : ℕ)
    (safe : ∀ n ≥ T, 1/45 ≤ decimalTail x n ∧ decimalTail x n ≤ 44/45) :
    (tailWords (realDigitStream x) 0 k).card ≤ T+(pathCounts k).1 := by
  classical
  have sub : tailWords (realDigitStream x) T k ⊆ lang k 0 := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := (mem_filter.mp hw).2
    exact covers x hx T safe k i hi 0 (by simp [inState])
  have h := card_le_card sub
  rw [pathCounts_exact] at h
  exact (prefix_cost (realDigitStream x) T k).trans (Nat.add_le_add_left (by simpa using h) _)

/-- Closed form with both roots of the characteristic polynomial.
It retains the leading constant relevant precisely at the entropy endpoint. -/
theorem pathCounts_closed (k : ℕ) :
    ((pathCounts k).1:ℝ) =
      ((5+Real.sqrt 21)^(k+1)-(5-Real.sqrt 21)^(k+1))/(2*Real.sqrt 21) := by
  let r := Real.sqrt 21
  have sq : r^2=21 := Real.sq_sqrt (by norm_num)
  have pos : 0<r := Real.sqrt_pos.mpr (by norm_num)
  change ((pathCounts k).1:ℝ) = ((5+r)^(k+1)-(5-r)^(k+1))/(2*r)
  apply (eq_div_iff (by positivity)).mpr
  induction k using Nat.twoStepInduction with
  | zero => simp [pathCounts]; ring
  | one => norm_num [pathCounts]; ring
  | more k ih ih1 =>
    have recurrence : ((pathCounts (k+2)).1:ℝ) =
        10*(pathCounts (k+1)).1 - 4*(pathCounts k).1 := by
      obtain ⟨a,b,h⟩ : ∃ a b, pathCounts k=(a,b) := ⟨_,_,rfl⟩
      simp [pathCounts,h]; ring
    have power (u : ℝ) (root : u^2=10*u-4) :
        u^(k+2+1)=10*u^(k+1+1)-4*u^(k+1) := by
      calc u^(k+2+1) = u^(k+1)*u^2 := by rw [←pow_add]
           _ = 10*u^(k+1+1)-4*u^(k+1) := by rw [root,pow_succ u (k+1)]; ring
    rw [recurrence,power (5+r) (by nlinarith),power (5-r) (by nlinarith)]
    linarith only [ih,ih1]

/-- Eventual avoidance of the open 1/45-neighborhood of the integers implies
this explicit bound for every recurrent language of the same decimal. -/
theorem recurrent_cap (x : ℝ) (hx : 0≤x) (T : ℕ)
    (safe : ∀ n ≥ T, 1/45 ≤ decimalTail x n ∧ decimalTail x n ≤ 44/45) (k : ℕ) :
    ((recurrentWords (realDigitStream x) k).card:ℝ) ≤ 2*(5+Real.sqrt 21)^k := by
  classical
  have sub : recurrentWords (realDigitStream x) k ⊆ lang k 0 := by
    intro w hw
    obtain ⟨i,hi,eq⟩ := (mem_filter.mp hw).2 T
    exact eq ▸ covers x hx T safe k i hi 0 (by simp [inState])
  exact (show ((recurrentWords (realDigitStream x) k).card:ℝ) ≤ (lang k 0).card
    by exact_mod_cast card_le_card sub).trans (by simpa [wt,rate] using word_count k 0)

/-- Integer distances and the closed safe interval use the same endpoints. -/
theorem safe_of_no_hit (x : ℝ) (n : ℕ) (miss : ∀ z : ℤ, 1/45 ≤ |(10:ℝ)^n*x-z|) :
    1/45 ≤ decimalTail x n ∧ decimalTail x n ≤ 44/45 := by
  let u := (10:ℝ)^n*x
  have lo := miss ⌊u⌋
  change 1/45 ≤ |Int.fract u| at lo
  rw [abs_of_nonneg (Int.fract_nonneg _)] at lo
  have hi := miss (⌊u⌋+1)
  change 1/45 ≤ |u-((⌊u⌋+1:ℤ):ℝ)| at hi
  have eq : u-((⌊u⌋+1:ℤ):ℝ) = Int.fract u-1 := by rw [Int.cast_add,Int.cast_one,Int.fract]; ring
  rw [eq,abs_of_nonpos (by linarith [Int.fract_lt_one u] : Int.fract u-1≤0)] at hi
  exact ⟨lo,by change Int.fract u ≤ 44/45; linarith⟩

theorem safe_of_no_return (x : ℝ) (T : ℕ)
    (miss : ∀ n ≥ T, ∀ z : ℤ, 1/45 ≤ |(10:ℝ)^n*x-z|) (n : ℕ) (hn : T≤n) :
    1/45 ≤ decimalTail x n ∧ decimalTail x n ≤ 44/45 :=
  safe_of_no_hit x n (miss n hn)

/-- A strict entropy excess forces returns closer than 1/45 at arbitrarily
late positions. The assumption is the entropy of one real's digit sequence. -/
theorem integer_hits (x : ℝ) (hx : 0≤x) {h : ℝ}
    (ent : Tendsto (fun n : ℕ =>
      Real.log (tailWords (realDigitStream x) 0 n).card / n) atTop (𝓝 h))
    (above : Real.log (5+Real.sqrt 21) < h) (T : ℕ) :
    ∃ n ≥ T, ∃ z : ℤ, |(10:ℝ)^n*x-z| < 1/45 := by
  by_contra! miss
  have safe := safe_of_no_return x T miss
  let g := Real.log (5+Real.sqrt 21)
  have dif : 0 < h-g := sub_pos.mpr above
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (Real.log 2/(h-g)))
  have kp : 0<k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have large := (div_lt_iff₀ dif).mp ((le_max_right _ _).trans_lt hk)
  have ub := entropy_le_recurrent (realDigitStream x) k kp ent
  have posK : 0 < (recurrentWords (realDigitStream x) k).card := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,Nat.cast_zero,Real.log_zero] at ub
    have gh : 0≤Real.log (5+Real.sqrt 21) := Real.log_nonneg (by linarith [Real.sqrt_nonneg 21])
    exact (not_lt_of_ge ub) (mul_pos (by exact_mod_cast kp) (gh.trans_lt above))
  have upper := Real.log_le_log (by exact_mod_cast posK) (recurrent_cap x hx T safe k)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at upper
  change _ ≤ Real.log 2+k*g at upper
  nlinarith only [ub,upper,large]

/-- The scalar step for the grid radius m/10^k. Its characteristic equation
is supplied by the finite-state Perron count in the accompanying note. -/
theorem grid_perron_gap (k m : ℕ) (hk : 2≤k) (hm : 0<m) (hm9 : m≤9)
    (v : ℝ) (lo : 8≤v) (hi : v≤10)
    (eigen : (10-v)*v^k=(2*m-1)*v+10-2*m) :
    (9/5:ℝ)*(m:ℝ)/10^k ≤ Real.log 10 - Real.log v := by
  have vp : 0<v := by linarith
  have mp : 1≤(m:ℝ) := by exact_mod_cast hm
  have m9 : (m:ℝ)≤9 := by exact_mod_cast hm9
  let P := (2*(m:ℝ)-1)*v+10-2*m
  have hp : 0≤P := by change 0≤(2*(m:ℝ)-1)*v+10-2*m; rw [←eigen]; exact mul_nonneg (sub_nonneg.mpr hi) (pow_nonneg vp.le _)
  have poly : 18*(m:ℝ)*v^2 ≤ 100*P := by
    have nn : 0 ≤ 18*(m:ℝ)*v+100-20*m := by
      nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0≤(m:ℝ) by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) nn,show P=(2*(m:ℝ)-1)*v+10-2*m from rfl]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  have lpow := pow_le_pow_left₀ vp.le hi r
  have h : 18*(m:ℝ)*v^(2+r) ≤ 10^(2+r)*P := by
    rw [pow_add,pow_add]
    calc 18*(m:ℝ)*(v^2*v^r) ≤ 100*P*v^r := by
           nlinarith only [mul_le_mul_of_nonneg_right poly (pow_nonneg vp.le r)]
         _ ≤ 100*P*(10:ℝ)^r := mul_le_mul_of_nonneg_left lpow (by positivity)
         _ = _ := by ring
  rw [show P=(10-v)*v^(2+r) from eigen.symm,←mul_assoc] at h
  have h' := le_of_mul_le_mul_right h (pow_pos vp (2+r))
  have logh := Real.log_le_sub_one_of_pos (div_pos vp (by norm_num : (0:ℝ)<10))
  rw [Real.log_div vp.ne' (by norm_num)] at logh
  apply (div_le_iff₀ (by positivity : (0:ℝ)<10^(2+r))).mpr
  nlinarith only [h',mul_le_mul_of_nonneg_right logh (by positivity : (0:ℝ)≤10^(2+r))]

end DecimalBlocks.ReturnEntropy
