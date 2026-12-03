import Mathlib.Tactic

namespace DecimalBlocks.ReflectedSevenEntropy

/-- Constant digit of the target decimal expansion, taking all zeros at
centre zero. The two Booleans specify exactly which digits equal seven. -/
def centrePairs (k : Fin 9) (leftSeven rightSeven : Bool) (j i : Fin 2) :
    Finset (Fin 10 × Fin 10) :=
  Finset.univ.filter fun ab =>
    decide (ab.1.val = 7) = leftSeven ∧ decide (ab.2.val = 7) = rightSeven ∧
    ab.1.val + ab.2.val + j.val = k.val + 10*i.val

/-- Rows are the known carry on the right, columns the carry on the left. -/
def digitPairs (j i : Fin 2) : Finset (Fin 10 × Fin 10) :=
  centrePairs 5 false false j i

/-- The four entries are computed from all one hundred possible pairs. -/
theorem carry_matrix :
    (digitPairs 0 0).card=6 ∧ (digitPairs 0 1).card=2 ∧
    (digitPairs 1 0).card=5 ∧ (digitPairs 1 1).card=4 := by decide

/-- Colour records which of the ordered digits equals seven. Each colour
explicitly requires the opposite digit to differ from seven. -/
def singleSeven (colour : Bool) (j i : Fin 2) : Finset (Fin 10 × Fin 10) :=
  centrePairs 5 colour (!colour) j i

theorem single_seven_pairs (c : Bool) (j i : Fin 2) :
    singleSeven c j i =
      if j=0 ∧ i=1 then {if c then (7,8) else (8,7)} else ∅ := by
  cases c <;> fin_cases j <;> fin_cases i <;> decide

theorem single_seven_matrix (c : Bool) (j i : Fin 2) :
    (singleSeven c j i).card = if j=0 ∧ i=1 then 1 else 0 := by
  rw [single_seven_pairs]
  split_ifs <;> simp

/-- With two sevens the carry equation holds only for the excluded edge
from one to one. Neither single-colour set above contains this pair. -/
theorem double_seven_carry (j i : Fin 2) :
    (7+7+j.val = 5+10*i.val ↔ j=1 ∧ i=1) ∧
    ∀ c : Bool, (7,7) ∉ singleSeven c j i := by
  fin_cases j <;> fin_cases i <;> decide

theorem centre_four_matrix :
    (centrePairs 4 false false 0 0).card=5 ∧ (centrePairs 4 false false 0 1).card=4 ∧
    (centrePairs 4 false false 1 0).card=4 ∧ (centrePairs 4 false false 1 1).card=4 := by
  decide

theorem centre_four_single (c : Bool) (j i : Fin 2) :
    centrePairs 4 c (!c) j i =
      if j=1 ∧ i=1 then {if c then (7,6) else (6,7)} else ∅ := by
  cases c <;> fin_cases j <;> fin_cases i <;> decide

theorem centre_four_double (j i : Fin 2) :
    centrePairs 4 true true j i = if j=0 ∧ i=1 then {(7,7)} else ∅ := by
  fin_cases j <;> fin_cases i <;> decide

/-- Number of possible next digit pairs with the specified exact
occurrence pattern, summed over both resulting carries. -/
def rowChoices (k : Fin 9) (l r : Bool) (j : Fin 2) : ℕ :=
  (centrePairs k l r j 0).card + (centrePairs k l r j 1).card

theorem ordinary_centre_rows (k : Fin 9) (hk₄ : k≠4) (hk₅ : k≠5) (j : Fin 2) :
    rowChoices k false false j = 8 ∧ rowChoices k true false j = 1 ∧
    rowChoices k false true j = 1 ∧ rowChoices k true true j = 0 := by
  fin_cases k <;> fin_cases j <;> first | contradiction | decide

/-- Weighted path enumeration with independent markers for the two
single-seven events. Double sevens are omitted. -/
def markedMass {R : Type*} [CommSemiring R] (k : Fin 9) (A B : R) : ℕ → Fin 2 → R
  | 0, _ => 1
  | n+1, j => ∑ i : Fin 2,
      (((centrePairs k false false j i).card : R) +
       ((centrePairs k true false j i).card : R)*A +
       ((centrePairs k false true j i).card : R)*B) * markedMass k A B n i

theorem ordinary_marked_mass {R : Type*} [CommSemiring R] (k : Fin 9) (hk₄ : k≠4)
    (hk₅ : k≠5) (A B : R) (n : ℕ) (j : Fin 2) :
    markedMass k A B n j = (8+A+B)^n := by
  induction n generalizing j with
  | zero => simp [markedMass]
  | succ n ih =>
    obtain ⟨hz,ha,hb,_⟩ := ordinary_centre_rows k hk₄ hk₅ j
    have castrow (l r : Bool) (v : ℕ) (h : rowChoices k l r j = v) :
        ((centrePairs k l r j 0).card : R) + ((centrePairs k l r j 1).card : R) = (v:R) := by
      simpa [rowChoices] using congrArg (fun a : ℕ => (a : R)) h
    have z := castrow _ _ _ hz
    have a := castrow _ _ _ ha
    have b := castrow _ _ _ hb
    simp only [markedMass, ih, Fin.sum_univ_two, pow_succ, ← add_mul]
    have row : ((centrePairs k false false j 0).card : R) +
        ((centrePairs k true false j 0).card : R)*A + ((centrePairs k false true j 0).card : R)*B +
        (((centrePairs k false false j 1).card : R) +
         ((centrePairs k true false j 1).card : R)*A +
         ((centrePairs k false true j 1).card : R)*B) = 8+A+B := calc
      _ = (((centrePairs k false false j 0).card : R) + (centrePairs k false false j 1).card) +
          (((centrePairs k true false j 0).card : R) + (centrePairs k true false j 1).card)*A +
          (((centrePairs k false true j 0).card : R) + (centrePairs k false true j 1).card)*B := by
            ring
      _ = _ := by rw [z,a,b]; simp
    rw [row, mul_comm]

/-- For the other seven centres the scalar renewal equation has a unique
root even at separation one (n=0), where the root is exactly ten. -/
theorem ordinary_rate_unique (n : ℕ) :
    ∃! x : ℝ, 9<x ∧ x≤10 ∧ x^n*(x-9)=8^n := by
  let f : ℝ → ℝ := fun x => x^n*(x-9)
  have mono {x y : ℝ} (hx : 9≤x) (hxy : x<y) : f x < f y := by
    have xpos : 0<x := by linarith
    have ygap : 0 ≤ y-9 := by linarith
    exact (mul_lt_mul_of_pos_left (by linarith : x-9<y-9) (pow_pos xpos n)).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ xpos.le hxy.le n) ygap)
  have cont : Continuous f := by dsimp [f]; fun_prop
  have incl := intermediate_value_Icc (show (9:ℝ)≤10 by norm_num) cont.continuousOn
  have lows : f 9 ≤ 8^n := by simp [f]
  have highs : (8:ℝ)^n ≤ f 10 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) (by norm_num : (8:ℝ)≤10) n
    simpa [f, show (10:ℝ)-9=1 by norm_num] using h
  obtain ⟨x,⟨lo,hi⟩,eq⟩ := incl (show (8:ℝ)^n ∈ Set.Icc (f 9) (f 10) from ⟨lows,highs⟩)
  have strict : 9<x := by
    refine lt_of_le_of_ne lo ?_
    rintro rfl
    simp [f] at eq
    exact (pow_pos (by norm_num : (0:ℝ)<8) n).ne' eq.symm
  refine ⟨x,⟨strict,hi,eq⟩,?_⟩
  rintro y ⟨yl,_,ye⟩
  change f y = _ at ye
  rcases lt_trichotomy y x with h|h|h
  · exact False.elim ((mono yl.le h).ne (ye.trans eq.symm))
  · exact h
  · exact False.elim ((mono lo h).ne (eq.trans ye.symm))

theorem ordinary_rate_gap {n : ℕ} {x : ℝ} (hx : 9<x) (eq : x^n*(x-9)=8^n) :
    x-9 ≤ (8/9:ℝ)^n := by
  have hn : 0<x := by linarith
  have e : x-9=(8/x)^n := by
    rw [div_pow, eq_div_iff (pow_ne_zero _ hn.ne')]
    simpa [mul_comm] using eq
  rw [e]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx.le) n

/-- A genuine path starting at a specified right carry. Each step records
the left carry and one of its permitted ordered pairs of decimal digits. -/
def Paths : ℕ → Fin 2 → Type
  | 0, _ => PUnit
  | n+1, j => (i : Fin 2) × (digitPairs j i) × Paths n i

instance instPathsFintype : (n : ℕ) → (j : Fin 2) → Fintype (Paths n j)
  | 0, _ => inferInstanceAs (Fintype PUnit)
  | n+1, j => by
      letI (i : Fin 2) : Fintype (Paths n i) := instPathsFintype n i
      exact inferInstanceAs (Fintype ((i : Fin 2) × (digitPairs j i) × Paths n i))

theorem count_succ (n : ℕ) (j : Fin 2) :
    Fintype.card (Paths (n+1) j) =
      ∑ i : Fin 2, (digitPairs j i).card * Fintype.card (Paths n i) := by
  change Fintype.card ((i : Fin 2) × (digitPairs j i) × Paths n i) = _
  simp [Fintype.card_sigma, Fintype.card_prod]

/-- Transfer may use arbitrary terminal weights, including an indicator
of a prescribed final carry. -/
def transfer {R : Type*} [CommSemiring R] (f : Fin 2 → R) (j : Fin 2) : R :=
  ∑ i : Fin 2, ((digitPairs j i).card : R) * f i

theorem transfer_square {R : Type*} [CommSemiring R] (f : Fin 2 → R) (j : Fin 2) :
    transfer (transfer f) j + 14*f j = 10*transfer f j := by
  obtain ⟨h00,h01,h10,h11⟩ := carry_matrix
  fin_cases j <;> simp [transfer,Fin.sum_univ_two,h00,h01,h10,h11] <;> ring

theorem transfer_recurrence {R : Type*} [CommRing R] (f : Fin 2 → R) (j : Fin 2) :
    transfer (transfer f) j = 10*transfer f j - 14*f j := by
  exact eq_sub_iff_add_eq.mpr (transfer_square f j)

theorem count_recurrence (n : ℕ) (j : Fin 2) :
    Fintype.card (Paths (n+2) j) =
      10*Fintype.card (Paths (n+1) j) - 14*Fintype.card (Paths n j) := by
  have step (m : ℕ) (k : Fin 2) :
      Fintype.card (Paths (m+1) k) = transfer (fun i => Fintype.card (Paths m i)) k :=
    count_succ m k
  let f : Fin 2 → ℕ := fun i => Fintype.card (Paths n i)
  have next : (fun i => Fintype.card (Paths (n+1) i)) = transfer f := funext (step n)
  have two : Fintype.card (Paths (n+2) j) = transfer (transfer f) j := by
    rw [step (n+1) j, next]
  have law := transfer_square f j
  rw [←two, ←step n j] at law
  change Fintype.card (Paths (n+2) j) + 14*Fintype.card (Paths n j) =
    10*Fintype.card (Paths (n+1) j) at law
  omega

noncomputable def rate : ℝ := 5 + Real.sqrt 11

noncomputable def weight (j : Fin 2) : ℝ := if j=0 then 2 else rate-6

theorem rate_bounds : 8 < rate ∧ rate < 9 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤11)
  have pos := Real.sqrt_nonneg (11:ℝ)
  unfold rate
  constructor <;> nlinarith

/-- The row action on the positive right eigenvector (2, λ−6). -/
theorem eigenvector (j : Fin 2) :
    (∑ i : Fin 2, ((digitPairs j i).card : ℝ) * weight i) = rate * weight j := by
  obtain ⟨h00,h01,h10,h11⟩ := carry_matrix
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤11)
  fin_cases j <;> simp [Fin.sum_univ_two,weight,h00,h01,h10,h11,rate] <;> nlinarith

theorem weight_bounds (j : Fin 2) : 2 ≤ weight j ∧ weight j < 3 := by
  have hr := rate_bounds
  fin_cases j
  · norm_num [weight]
  · norm_num [weight]
    constructor <;> linarith

/-- Dividing the eigenvector by its smallest entry preserves the growth
rate and dominates the terminal vector (1,1). -/
theorem path_count_weighted (m : ℕ) (j : Fin 2) :
    (Fintype.card (Paths m j) : ℝ) ≤ (weight j / 2) * rate^m := by
  induction m generalizing j with
  | zero =>
    have h0 : Fintype.card (Paths 0 j)=1 := rfl
    rw [h0,pow_zero,mul_one]
    have h := (weight_bounds j).1
    norm_num
    linarith
  | succ m ih =>
    rw [count_succ]
    push_cast
    calc
      _ ≤ ∑ i : Fin 2, ((digitPairs j i).card : ℝ)*((weight i/2)*rate^m) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i) (by positivity)
      _ = (∑ i : Fin 2, ((digitPairs j i).card : ℝ)*weight i) * (rate^m/2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [eigenvector,pow_succ]; ring

theorem path_count (m : ℕ) (j : Fin 2) :
    (Fintype.card (Paths m j) : ℝ) ≤ 2 * rate^m := by
  have hw := (weight_bounds j).2
  have hr : 0 ≤ rate := by linarith [rate_bounds.1]
  exact (path_count_weighted m j).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr _))

/-- The sum over binary colour paths with fixed initial colour, giving each
unchanged edge weight A and each changed edge weight B. -/
def colourMass {R : Type*} [CommSemiring R] (A B : R) : ℕ → Bool → R
  | 0, _ => 1
  | n+1, c => ∑ d : Bool, (if c=d then A else B) * colourMass A B n d

theorem colour_mass {R : Type*} [CommSemiring R] (A B : R) (n : ℕ) (c : Bool) :
    colourMass A B n c = (A+B)^n := by
  induction n generalizing c with
  | zero => simp [colourMass]
  | succ n ih =>
    cases c <;> simp [colourMass,ih,pow_succ,Fintype.sum_bool] <;> ring

end DecimalBlocks.ReflectedSevenEntropy
