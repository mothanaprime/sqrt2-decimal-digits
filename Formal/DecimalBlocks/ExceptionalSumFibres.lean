import DecimalBlocks.ExceptionalWindows
import Mathlib.Tactic

namespace DecimalBlocks.ExceptionalSumFibres

open Matrix

/-- The right carry is read from the two genuine next tails. This includes
a terminating sum and does not assume a zero carry at a finite window edge. -/
theorem actual_sum_carry (u v : ℝ) :
    ⌊10*u⌋ + ⌊10*v⌋ + ⌊Int.fract (10*u)+Int.fract (10*v)⌋ =
      ⌊10*Int.fract (u+v)⌋ + 10*⌊u+v⌋ := by
  have left : 10*(u+v) = Int.fract (10*u)+Int.fract (10*v) +
      ((⌊10*u⌋+⌊10*v⌋ : ℤ):ℝ) := by
    simp only [Int.fract, Int.cast_add]; ring
  have right : 10*(u+v) = 10*Int.fract (u+v) + ((10*⌊u+v⌋ : ℤ):ℝ) := by
    simp only [Int.fract, Int.cast_mul, Int.cast_ofNat]; ring
  have eq := congrArg Int.floor (left.symm.trans right)
  rw [Int.floor_add_intCast, Int.floor_add_intCast] at eq
  omega

theorem actual_carry_states (u v : ℝ) :
    ⌊Int.fract u + Int.fract v⌋ = 0 ∨ ⌊Int.fract u + Int.fract v⌋ = 1 := by
  have lo := Int.floor_nonneg.mpr (add_nonneg (Int.fract_nonneg u) (Int.fract_nonneg v))
  have hi := Int.floor_le (Int.fract u + Int.fract v)
  have h : ((⌊Int.fract u+Int.fract v⌋ : ℤ):ℝ) < 2 := by
    linarith only [hi,Int.fract_lt_one u,Int.fract_lt_one v]
  have z : ⌊Int.fract u+Int.fract v⌋ < (2:ℤ) := by exact_mod_cast h
  omega

/-- Entry rows correspond to the carry on the right; columns to the left. -/
def pairs (d : Fin 10) (j i : Fin 2) : Finset (Fin 10 × Fin 10) :=
  Finset.univ.filter (fun ab => ab.1 ≠ 7 ∧ ab.2 ≠ 7 ∧ ab.1.val+ab.2.val+j.val = d.val+10*i.val)

def countDigit (d : Fin 10) (j i : Fin 2) : ℕ := (pairs d j i).card

def table (d : Fin 10) (j i : Fin 2) : ℕ :=
  match d.val, j.val, i.val with
  | 0, 0, 0 => 1
  | 0, 0, 1 => 7
  | 0, 1, 0 => 0
  | 0, 1, 1 => 8
  | 1, 0, 0 => 2
  | 1, 0, 1 => 6
  | 1, 1, 0 => 1
  | 1, 1, 1 => 7
  | 2, 0, 0 => 3
  | 2, 0, 1 => 5
  | 2, 1, 0 => 2
  | 2, 1, 1 => 6
  | 3, 0, 0 => 4
  | 3, 0, 1 => 4
  | 3, 1, 0 => 3
  | 3, 1, 1 => 5
  | 4, 0, 0 => 5
  | 4, 0, 1 => 4
  | 4, 1, 0 => 4
  | 4, 1, 1 => 4
  | 5, 0, 0 => 6
  | 5, 0, 1 => 2
  | 5, 1, 0 => 5
  | 5, 1, 1 => 4
  | 6, 0, 0 => 7
  | 6, 0, 1 => 1
  | 6, 1, 0 => 6
  | 6, 1, 1 => 2
  | 7, 0, 0 => 6
  | 7, 0, 1 => 2
  | 7, 1, 0 => 7
  | 7, 1, 1 => 1
  | 8, 0, 0 => 7
  | 8, 0, 1 => 1
  | 8, 1, 0 => 6
  | 8, 1, 1 => 2
  | 9, 0, 0 => 8
  | 9, 0, 1 => 0
  | 9, 1, 0 => 7
  | 9, 1, 1 => 1
  | _, _, _ => 0

theorem digit_table : ∀ d j i, countDigit d j i = table d j i := by decide

/-- Three positive generators of a downward closed invariant polygon. -/
def vertex {R : Type*} [Ring R] (t : R) (i : Fin 3) (j : Fin 2) : R :=
  match i.val, j.val with
  | 0,0 => 26*t
  | 0,_ => t*(t*t-50)
  | 1,0 => 4*(t*t)-70
  | 1,_ => 4*(t*t)-96
  | _,0 => 2*(t*t)+56
  | _,_ => 4*(t*t)-70

def step {R : Type*} [Semiring R] (d : Fin 10) (v : Fin 2 → R) (j : Fin 2) : R :=
  (table d j 0:R)*v 0 + (table d j 1:R)*v 1

/-- For ordinary digits the midpoint of generators 0 and 2 is a common majorant. -/
def target (d : Fin 10) (i : Fin 3) : Fin 3 × Fin 3 :=
  match d.val, i.val with
  | 4,0 => (1,1)
  | 4,_ => (0,0)
  | 5,_ => (2,2)
  | _,_ => (0,2)

def tight (d : Fin 10) (i : Fin 3) : Prop :=
  (d=4 ∧ (i=0 ∨ i=2)) ∨ (d=5 ∧ i=0)

instance (d : Fin 10) (i : Fin 3) : Decidable (tight d i) := by unfold tight; infer_instance

def lower : ℚ := 855776 / 100000
def upper : ℚ := 855777 / 100000

/-- All strict comparisons are rational and simultaneously checked over the finite table. -/
theorem rational_certificate : ∀ (d : Fin 10) (i : Fin 3) (j : Fin 2), ¬tight d i →
    2*step d (vertex upper i) j ≤
    lower*(vertex lower (target d i).1 j + vertex lower (target d i).2 j) := by
  intro d i j
  fin_cases d <;> fin_cases i <;> fin_cases j <;>
    norm_num [tight,step,vertex,table,target,upper,lower,Fin.ext_iff] <;> decide

noncomputable def rate : ℝ := Real.sqrt (37+Real.sqrt 1313)

theorem rate_bounds : (lower:ℝ) ≤ rate ∧ rate ≤ (upper:ℝ) := by
  have sl : 3623534/100000 ≤ Real.sqrt 1313 := Real.le_sqrt_of_sq_le (by norm_num)
  have sr : Real.sqrt 1313 ≤ 3623535/100000 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num [lower] at *
    linarith
  · apply (Real.sqrt_le_left (by norm_num [upper])).mpr
    norm_num [upper] at *
    linarith

theorem rate_quartic : rate^4 = 74*rate^2-56 := by
  have a : rate^2 = 37 + Real.sqrt 1313 := Real.sq_sqrt (by positivity)
  have b := Real.sq_sqrt (show (0:ℝ) ≤ 1313 by norm_num)
  rw [show rate^4 = (rate^2)^2 by ring, a]
  nlinarith only [b]

private theorem vertex_mono {s t : ℝ} (hs : 8≤s) (hst : s≤t) (i : Fin 3) (j : Fin 2) :
    vertex s i j ≤ vertex t i j := by
  have sq : s*s ≤ t*t := mul_self_le_mul_self (by linarith) hst
  have pos : 0 ≤ s*s-50 := by nlinarith only [hs,sq_nonneg (s-8)]
  have cub := mul_le_mul hst (by linarith only [sq] : s*s-50 ≤ t*t-50) pos (by linarith : 0≤t)
  fin_cases i <;> fin_cases j <;> norm_num [vertex] <;> linarith

private theorem step_mono (d : Fin 10) {u v : Fin 2 → ℝ} (h : ∀ k, u k ≤ v k) (j : Fin 2) :
    step d u j ≤ step d v j := by
  unfold step
  gcongr <;> apply h

theorem vertex_certificate (d : Fin 10) (i : Fin 3) (j : Fin 2) :
    2*step d (vertex rate i) j ≤
      rate*(vertex rate (target d i).1 j+vertex rate (target d i).2 j) := by
  by_cases ht : tight d i
  · rcases ht with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩) <;> fin_cases j <;>
      norm_num [step,table,vertex,target] <;> nlinarith only [rate_quartic]
  · obtain ⟨rl,ru⟩ := rate_bounds
    have ls : (8:ℝ) ≤ (lower:ℝ) := by norm_num [lower]
    have rs : 8 ≤ rate := ls.trans rl
    have U := step_mono d (fun k => vertex_mono rs ru i k) j
    have caststep (v : Fin 2 → ℚ) : ((step d v j:ℚ):ℝ) = step d (fun k=>(v k:ℝ)) j := by
      simp only [step]; push_cast; rfl
    have castvertex (v : ℚ) (i : Fin 3) (j : Fin 2) :
        ((vertex v i j:ℚ):ℝ) = vertex (v:ℝ) i j := by
      fin_cases i <;> fin_cases j <;> norm_num [vertex]
    have cert := Rat.cast_le (K:=ℝ).mpr (rational_certificate d i j ht)
    push_cast at cert
    rw [caststep,castvertex,castvertex] at cert
    simp only [castvertex] at cert
    have lim := add_le_add (vertex_mono ls rl (target d i).1 j) (vertex_mono ls rl (target d i).2 j)
    have nn (i : Fin 3) : 0 ≤ vertex (lower:ℝ) i j := by
      fin_cases i <;> fin_cases j <;> norm_num [vertex, lower]
    have final := mul_le_mul rl lim (add_nonneg (nn _) (nn _)) (by linarith : 0≤rate)
    linarith only [U,cert,final]

/-- Apply one matrix at a time in reading order. -/
def run : List (Fin 10) → (Fin 2 → ℝ) → Fin 2 → ℝ
  | [], v => v
  | d::ds, v => run ds (step d v)

private theorem run_mono (ds : List (Fin 10)) {v w : Fin 2 → ℝ} (le : ∀ j, v j ≤ w j) :
    ∀ j, run ds v j ≤ run ds w j := by
  induction ds generalizing v w with
  | nil => exact le
  | cons d ds ih => exact ih (step_mono d le)

private theorem run_mix (ds : List (Fin 10)) (k : ℝ) (v w : Fin 2 → ℝ) :
    ∀ j, run ds (fun i => k*(v i+w i)) j = k*(run ds v j+run ds w j) := by
  induction ds generalizing v w with
  | nil => intro j; rfl
  | cons d ds ih =>
    intro j
    have h : step d (fun i=>k*(v i+w i)) = fun i=>k*(step d v i+step d w i) := by
      funext i
      simp only [step]; ring
    simp only [run,h]
    exact ih _ _ _

private theorem generators_bound (ds : List (Fin 10)) (i : Fin 3) (j : Fin 2) :
    run ds (vertex rate i) j ≤ 300*rate^ds.length := by
  induction ds generalizing i j with
  | nil =>
    obtain ⟨rl,ru⟩ := rate_bounds
    have h := vertex_mono (show 8≤rate by norm_num [lower] at rl; linarith) ru i j
    have b : vertex (upper:ℝ) i j ≤ 300 := by
      fin_cases i <;> fin_cases j <;> norm_num [vertex,upper]
    simpa [run] using h.trans b
  | cons d ds ih =>
    let L := (target d i).1
    let R := (target d i).2
    have le (t : Fin 2) : step d (vertex rate i) t ≤ rate/2*(vertex rate L t + vertex rate R t) := by
      dsimp only [L,R]
      linarith only [vertex_certificate d i t]
    have h := run_mono ds le j
    rw [run_mix] at h
    have nonneg : 0 ≤ rate/2 := by unfold rate; positivity
    have sum := mul_le_mul_of_nonneg_left (add_le_add (ih L j) (ih R j)) nonneg
    simp only [run,List.length_cons,pow_succ]
    linarith only [h,sum]

/-- Uniform arbitrary-digit product estimate. The terminal all-ones vector
counts every possible last carry without a boundary restriction. -/
theorem word_product_bound (ds : List (Fin 10)) (j : Fin 2) :
    run ds (fun _ => 1) j ≤ 300*rate^ds.length := by
  obtain ⟨rl,_⟩ := rate_bounds
  have one (k : Fin 2) : 1 ≤ vertex rate 0 k := by
    apply le_trans _ (vertex_mono (s:=8) le_rfl (by norm_num [lower] at rl; linarith) 0 k)
    fin_cases k <;> norm_num [vertex]
  exact (run_mono ds one j).trans (generators_bound ds 0 j)

/-- First-coordinate words read from the least significant digit of the window.
The terminal carry may take either value. -/
def words : List (Fin 10) → Fin 2 → Finset (List (Fin 10))
  | [], _ => {[]}
  | d::ds, j => Finset.univ.biUnion fun i =>
      (pairs d j i).biUnion fun ab => (words ds i).image (List.cons ab.1)

theorem mem_words_step {d a b : Fin 10} {i j : Fin 2} {ds : List (Fin 10)} {xs : List (Fin 10)}
    (ha : a ≠ 7) (hb : b ≠ 7) (carry : a.val+b.val+j.val=d.val+10*i.val) (tail : xs ∈ words ds i) :
    a::xs ∈ words (d::ds) j := by
  apply Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
  apply Finset.mem_biUnion.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hb,carry⟩,?_⟩
  exact Finset.mem_image.mpr ⟨xs,tail,rfl⟩

private theorem run_append (ds es : List (Fin 10)) (v : Fin 2 → ℝ) :
    run (ds++es) v = run es (run ds v) := by
  induction ds generalizing v with
  | nil => rfl
  | cons d ds ih => exact ih (step d v)

private theorem prefix_card (ds : List (Fin 10)) (j : Fin 2) :
    ((words ds j).card:ℝ) ≤ run ds.reverse (fun _ => 1) j := by
  induction ds generalizing j with
  | nil => simp [words,run]
  | cons d ds ih =>
    have one (i : Fin 2) : ((pairs d j i).biUnion fun ab =>
        (words ds i).image (List.cons ab.1)).card ≤ countDigit d j i*(words ds i).card :=
      Finset.card_biUnion_le_card_mul (pairs d j i) _ _ (fun _ _=>Finset.card_image_le)
    have cap : (words (d::ds) j).card ≤ ∑ i : Fin 2, countDigit d j i*(words ds i).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => one i)
    rw [Fin.sum_univ_two,digit_table,digit_table] at cap
    have rc : ((words (d::ds) j).card:ℝ) ≤ step d (fun i => ((words ds i).card:ℝ)) j := by
      change ((words (d::ds) j).card:ℝ) ≤
        (table d j 0:ℝ) * ((words ds 0).card:ℝ) + (table d j 1:ℝ) * ((words ds 1).card:ℝ)
      exact_mod_cast cap
    simp only [List.reverse_cons,run_append,run]
    exact rc.trans (step_mono d ih j)

theorem word_count_bound (ds : List (Fin 10)) (j : Fin 2) :
    ((words ds j).card:ℝ) ≤ 300*rate^ds.length := by
  apply (prefix_card ds j).trans
  simpa using word_product_bound ds.reverse j

/-- The tolerated family of prefixes may depend on the chosen packing time.
This is needed for a nonperiodic word of the fixed multiplier sum. -/
theorem moving_word_windows (x : ℝ) (hx : 0≤x) (irr : Irrational x)
    (a k cap : ℕ) (S : Finset ℕ) (short : ∀ i ∈ S, i<10^k) (N : ℕ)
    (allowed : ∀ n ≥ N, ∃ W : Finset (Fin k → Fin 10), W.card ≤ cap ∧
      ∀ i ∈ S, wordAt (realDigitStream (((a+i:ℕ):ℝ)*x)) k n ∈ W) :
    S.card ≤ 11*cap := by
  obtain ⟨n,hn,r,lo,hi,close⟩ := decimalTail_linear_approximation (10^k) (by positivity) irr N
  obtain ⟨W,card,valid⟩ := allowed n hn
  exact (word_windows_at x hx n k r lo hi close a W S short valid).trans (Nat.mul_le_mul_left 11 card)

def energyPair (v : Fin 19) : ℕ :=
  (Finset.univ.filter (fun ab : Fin 10 × Fin 10 =>
    ab.1 ≠ 7 ∧ ab.2 ≠ 7 ∧ ab.1.val+ab.2.val=v.val)).card

/-- Enumerating two ordered digit sums first avoids duplicating a 10^4 table. -/
def energyEntry (j i : Fin 3) : ℕ :=
  ∑ a : Fin 19, ∑ b : Fin 19,
    if (a.val:ℤ)-b.val+((j.val:ℤ)-1)=10*((i.val:ℤ)-1)
    then energyPair a * energyPair b else 0

def energyTable : Fin 3 → Fin 3 → ℕ := ![![146,430,80],![108,441,108],![80,430,146]]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
theorem energy_table : ∀ j i, energyEntry j i = energyTable j i := by decide

noncomputable def energyRate : ℝ := (667+Real.sqrt 417745)/2

theorem energy_eigen :
    226*430+430*(energyRate-226)=energyRate*430 ∧
    216*430+441*(energyRate-226)=energyRate*(energyRate-226) := by
  unfold energyRate
  constructor
  · ring
  · nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 417745 by norm_num)]

end DecimalBlocks.ExceptionalSumFibres
