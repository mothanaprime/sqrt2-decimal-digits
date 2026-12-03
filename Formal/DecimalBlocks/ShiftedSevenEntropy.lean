import DecimalBlocks.ReturnEntropy
import DecimalBlocks.AffineEntropy

namespace DecimalBlocks.ShiftedSevenEntropy

open Finset Filter SingleOrbitLanguage
open scoped Topology

/-- The permitted side of the decimal hole [7/10,787/990). -/
def outside (y : ℝ) : Prop := y < 7/10 ∨ 787/990 ≤ y

/-- States 0,1,2 encode respectively no lower threshold, 94/99, 49/99. -/
def state (s : Fin 3) (y : ℝ) : Prop :=
  if s.val=1 then 94/99≤y else if s.val=2 then 49/99≤y else True

def edge (s : Fin 3) (d : Fin 10) : Option (Fin 3) :=
  if s.val=1 then (if d.val=9 then some 2 else none)
  else if s.val=2 ∧ d.val<4 then none
  else if d.val=7 ∨ s.val=2 ∧ d.val=4 then some 1
  else some 0

set_option maxHeartbeats 1000000 in
/-- Exact one-step equivalence for the actual incoming digit. -/
theorem step_iff (s : Fin 3) (d : Fin 10) (y : ℝ)
    (lo : (d.val:ℝ)≤10*y) (hi : 10*y<(d.val:ℝ)+1) :
    outside y ∧ state s y ↔ ∃ t : Fin 3, edge s d=some t ∧ state t (10*y-d.val) := by
  have optic (o : Option (Fin 3)) (v : ℝ) :
      (∃ t : Fin 3, o=some t ∧ state t v) ↔ o.elim False (fun t => state t v) := by
    cases o <;> simp [Option.elim]
  rw [optic]
  clear optic
  fin_cases s <;> fin_cases d <;> norm_num [edge,state,outside,Option.elim] at * <;>
    (by_cases small : y<7/10 <;> simp [small] <;>
      (repeat' first | apply Iff.intro | apply And.intro | intro h) <;>
      (try casesm* _ ∧ _) <;> linarith)

private def polynomial (u : ℝ) : ℝ := (u-9)*(u^2-2)

/-- The cubic has exactly one root of the required equation in (9,10). -/
theorem root_exists_unique : ∃! u : ℝ, 9<u ∧ u<10 ∧ (u-9)*(u^2-2)=4 := by
  have cont : Continuous polynomial := by unfold polynomial; fun_prop
  have incl := intermediate_value_Icc (show (9:ℝ)≤10 by norm_num) cont.continuousOn
  obtain ⟨u,hu,eq⟩ := incl (show 4 ∈ Set.Icc (polynomial 9) (polynomial 10) by
    norm_num [polynomial, Set.mem_Icc])
  change (u-9)*(u^2-2)=4 at eq
  obtain ⟨lo,hi⟩ := hu
  have lo' : 9<u := lt_of_le_of_ne lo (by rintro rfl; norm_num at eq)
  have hi' : u<10 := lt_of_le_of_ne hi (by rintro rfl; norm_num at eq)
  refine ⟨u,⟨lo',hi',eq⟩,?_⟩
  rintro v ⟨vl,_,ve⟩
  have mono (a b : ℝ) (ha : 9<a) (hab : a<b) : polynomial a < polynomial b := by
    unfold polynomial
    have pos : 0<a^2-2 := by nlinarith [sq_nonneg (a-9)]
    have prod := mul_nonneg (sub_nonneg.mpr hab.le) (show 0≤a+b by linarith)
    have hsq : a^2-2 ≤ b^2-2 := by nlinarith only [prod]
    exact (mul_lt_mul_of_pos_right (by linarith : a-9<b-9) pos).trans_le
      (mul_le_mul_of_nonneg_left hsq (by linarith))
  rcases lt_trichotomy v u with h|h|h
  · have e := mono v u vl h; simp [polynomial,ve,eq] at e
  · exact h
  · have e := mono u v lo' h; simp [polynomial,ve,eq] at e

noncomputable def rate : ℝ := root_exists_unique.exists.choose

theorem rate_spec : 9<rate ∧ rate<10 ∧ (rate-9)*(rate^2-2)=4 :=
  root_exists_unique.exists.choose_spec

private def weight (u : ℝ) (s : Fin 3) : ℝ :=
  if s.val=0 then u^2-2 else if s.val=1 then 4 else 4*u

/-- Row sums of the weighted transition matrix, in order (9,1,0),
(0,0,1), (4,2,0). -/
theorem weighted_rows (s : Fin 3) :
    (∑ d : Fin 10, (edge s d).elim 0 (weight rate)) = weight rate s * rate := by
  have eq := rate_spec.2.2
  fin_cases s <;> norm_num [Fin.sum_univ_succ, edge, weight, Option.elim] <;> nlinarith only [eq]

private theorem weight_ge_one (s : Fin 3) : 1 ≤ weight rate s := by
  have lo := rate_spec.1
  fin_cases s <;> norm_num [weight] <;> nlinarith [sq_nonneg (rate-9)]

private noncomputable def language : (n : ℕ) → Fin 3 → Finset (Fin n → Fin 10)
  | 0, _ => univ
  | n+1, s => univ.biUnion fun d : Fin 10 =>
    match edge s d with
    | none => ∅
    | some t => (language n t).image (Fin.cons d)

private theorem language_bound (n : ℕ) (s : Fin 3) :
    ((language n s).card:ℝ) ≤ weight rate s * rate^n := by
  induction n generalizing s with
  | zero => simpa [language] using weight_ge_one s
  | succ n ih =>
    classical
    let F (d : Fin 10) : Finset (Fin (n+1) → Fin 10) :=
      match edge s d with
      | none => ∅
      | some t => (language n t).image (Fin.cons d)
    have part (d : Fin 10) : ((F d).card:ℝ) ≤ (edge s d).elim 0 (weight rate)*rate^n := by
      cases he : edge s d with
      | none => simp [F,he]
      | some t =>
        have c : (((language n t).image (Fin.cons (α:=fun _ : Fin (n+1) => Fin 10) d)).card:ℝ) ≤
            (language n t).card := by exact_mod_cast card_image_le
        simpa [F,he] using c.trans (ih t)
    calc
      ((language (n+1) s).card:ℝ) ≤ ∑ d : Fin 10, ((F d).card:ℝ) := by
        exact_mod_cast card_biUnion_le (s:=univ) (t:=F)
      _ ≤ _ := sum_le_sum (fun d _ => part d)
      _ = _ := by rw [←sum_mul,weighted_rows,pow_succ]; ring

private theorem covers (x : ℝ) (hx : 0≤x) (T : ℕ) (safe : ∀ n≥T, outside (decimalTail x n))
    (k : ℕ) : ∀ n≥T, ∀ s, state s (decimalTail x n) →
      wordAt (realDigitStream x) k n ∈ language k s := by
  induction k with
  | zero => intro n _ s _; exact mem_univ _
  | succ k ih =>
    intro n hn s hs
    let d := realDigitStream x n
    have dy : d.val = ⌊10*decimalTail x n⌋₊ := decimalDigit_eq_tail_floor hx _
    have nh : 0 ≤ 10*decimalTail x n := mul_nonneg (by norm_num) (Int.fract_nonneg _)
    have low : (d.val:ℝ) ≤ 10*decimalTail x n := dy ▸ Nat.floor_le nh
    have high : 10*decimalTail x n < (d.val:ℝ)+1 := dy ▸ Nat.lt_floor_add_one _
    obtain ⟨t,he,ok⟩ := (step_iff s d _ low high).mp ⟨safe n hn,hs⟩
    have shift : decimalTail x (n+1) = 10*decimalTail x n - (d.val:ℝ) := by
      rw [decimalTail_step,Int.fract,dy,←Int.natCast_floor_eq_floor nh]
      simp
    rw [←shift] at ok
    apply mem_biUnion.mpr
    refine ⟨d,mem_univ _,?_⟩
    rw [he]
    refine mem_image.mpr ⟨_,ih (n+1) (by omega) t ok,?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [d,wordAt]
    · simp [wordAt,Nat.add_assoc,add_comm 1]

/-- Bound for the actual recurrent words after eventual avoidance. -/
theorem recurrent_cap (x : ℝ) (hx : 0≤x) (T : ℕ)
    (safe : ∀ n≥T, outside (decimalTail x n)) (k : ℕ) :
    ((recurrentWords (realDigitStream x) k).card:ℝ) ≤ (rate^2-2)*rate^k := by
  classical
  have sub : recurrentWords (realDigitStream x) k ⊆ language k 0 := by
    intro w hw
    obtain ⟨i,hi,eq⟩ := (mem_filter.mp hw).2 T
    exact eq ▸ covers x hx T safe k i hi 0 (by simp [state])
  exact (show ((recurrentWords (realDigitStream x) k).card:ℝ) ≤ (language k 0).card
    by exact_mod_cast card_le_card sub).trans (by simpa [weight] using language_bound k 0)

private theorem fract_tail_eq (x : ℝ) (n : ℕ) : decimalTail (Int.fract x) n = decimalTail x n := by
  induction n with
  | zero => simp [decimalTail]
  | succ n h => rw [decimalTail_step,decimalTail_step,h]

/-- An actual individual real eventually avoiding [7/10,787/990) has
word entropy at most log(rate). -/
theorem entropy_le_of_eventual_avoidance (x : ℝ) (T : ℕ)
    (safe : ∀ n≥T, outside (decimalTail x n)) : AffineEntropy.entropy x ≤ Real.log rate := by
  by_contra! above
  let g := Real.log rate
  let h := AffineEntropy.entropy x
  have dif : 0<h-g := sub_pos.mpr above
  have pos : 0<rate := by linarith [rate_spec.1]
  have Cpos : 0<rate^2-2 := by nlinarith [rate_spec.1,sq_nonneg (rate-9)]
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (Real.log (rate^2-2)/(h-g)))
  have kp : 0<k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have large := (div_lt_iff₀ dif).mp ((le_max_right _ _).trans_lt hk)
  have ub := entropy_le_recurrent (realDigitStream (Int.fract x)) k kp (AffineEntropy.entropy_limit x)
  have rpos : 0 < (recurrentWords (realDigitStream (Int.fract x)) k).card := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,Nat.cast_zero,Real.log_zero] at ub
    exact (not_lt_of_ge ub) (mul_pos (by exact_mod_cast kp)
      ((Real.log_nonneg (by linarith [rate_spec.1] : 1≤rate)).trans_lt above))
  have upper := Real.log_le_log (by exact_mod_cast rpos)
    (recurrent_cap (Int.fract x) (Int.fract_nonneg _) T
      (by intro n hn; rw [fract_tail_eq]; exact safe n hn) k)
  rw [Real.log_mul Cpos.ne' (pow_pos pos _).ne', Real.log_pow] at upper
  change (k:ℝ)*h ≤ _ at ub
  change _ ≤ Real.log (rate^2-2)+k*g at upper
  nlinarith only [ub,upper,large]

/-- Above the threshold an irrational orbit enters the *open* centered
interval infinitely often. The center here is fixed at each reading time. -/
theorem centered_seven_hits (x : ℝ) (irr : Irrational x)
    (above : Real.log rate < AffineEntropy.entropy x) (T : ℕ) :
    ∃ n≥T, 7/10 < decimalTail x n ∧ decimalTail x n < 787/990 ∧
      |decimalTail x n-74/99| < 47/990 := by
  by_contra! miss
  have safe : ∀ n≥T, outside (decimalTail x n) := by
    intro n hn
    by_cases left : decimalTail x n < 7/10
    · exact Or.inl left
    right
    have neq : decimalTail x n ≠ (7:ℝ)/10 := by
      simpa using (decimalTail_irrational irr n).ne_rat (7/10 : ℚ)
    have lo : 7/10 < decimalTail x n := lt_of_le_of_ne (le_of_not_gt left) (Ne.symm neq)
    by_contra! hi
    have bound := miss n hn lo hi
    apply (not_lt_of_ge bound)
    rw [abs_lt]
    constructor <;> linarith
  exact (not_le_of_gt above) (entropy_le_of_eventual_avoidance x T safe)

end DecimalBlocks.ShiftedSevenEntropy
