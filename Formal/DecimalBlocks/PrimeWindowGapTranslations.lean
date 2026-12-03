import DecimalBlocks.PrimeWindowGapGraph

namespace DecimalBlocks.PrimeWindowGapTranslations

/-- Labels use the same order as the transition table modulo 231. -/
def evenLap : List ℕ :=
  [0,0,4,0,4,0,0,0,0,4]

def oddLap : List ℕ :=
  [0,4,0,0,0,0,7,0,0,7,0,0,4,0,0,0,0,7,0,0,7,0,0,3,0,0,0,4,0,0,4,0,4,0,0,0,0,7,0,0,7,0,0,3,0,0,0,7,0,0,7,0,0,3,0,0,0,7,0,0,7,0]

def advance (m N : ℕ) (w j : ℕ) : ℕ :=
  let (g,h,same) := PrimeWindowGapGraph.labels[j]!
  let t := (N*10^g*w + m - h)%m
  if same then t else (m-t)%m

theorem even_lap : evenLap.length = 10 ∧
    ∀ w : Fin 79, evenLap.foldl (advance 79 10) w.val = (w.val+54)%79 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem odd_lap : oddLap.length = 62 ∧
    ∀ w : Fin 113, oddLap.foldl (advance 113 93) w.val = (w.val+103)%113 := by decide

theorem residues : (10:ℕ)^13%79=1 ∧ 10^112%113=1 ∧
    4368%13=0 ∧ 3693%13=1 ∧ 4368%112=0 ∧ (10^(3693%112))%113=93 ∧
    10^(10+3)%79=1 ∧ ((93:ℕ)^62*10^18)%113=112 ∧
    9^2%79=2 ∧ 51^2%113=2 ∧ Nat.Prime 79 ∧ Nat.Prime 113 := by decide

theorem block_lengths : (79-2)*10+2*(28+1)+1=829 ∧
    (113-2)*62+2*(72+1)+1=7029 ∧ 31*7029=217899 := by decide

def sixLap0 : List ℕ := [0,4,0,0,7,0,0,0,0,0,7,0,0,0,0]
def sixLap1 : List ℕ := [4,0,0,0,0,4,0,0,0,0]

/-- Values are longest possible counts of completed return words modulo 23. -/
def sixRow : ℕ → ℕ
  | 0 => 330241538445743821536
  | 1 => 12682704475274613264
  | 2 => 9367557800135852546
  | 3 => 9369747832656888841
  | 4 => 148042610693644517449
  | 5 => 298665217605054505482
  | 6 => 148762938153420194944
  | 7 => 167173623117980381184
  | 8 => 83155343267718045760
  | 9 => 11535974913485607489
  | 10 => 3461099945238200529
  | 11 => 76110834271651373208
  | 12 => 76110834271651373208
  | 13 => 3461099945238200529
  | 14 => 11535974913485607489
  | 15 => 83155343267718045760
  | 16 => 167173623117980381184
  | 17 => 148762938153420194944
  | 18 => 298665217605054505482
  | 19 => 148042610693644517449
  | 20 => 9369747832656888841
  | 21 => 9367557800135852546
  | 22 => 12682704475274613264
  | _ => 0

def sixRank (w z : ℕ) : ℕ := (sixRow z >>> (3*w))%8

def normOK (w z : ℕ) := w^2%23 != 2*z^2%23

def sixReturn : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], w, z => if normOK w z then some (w,z) else none
  | j::tail, w, z => if normOK w z then
      sixReturn tail (advance 23 7 w j) ((7*10^(PrimeWindowGapGraph.labels[j]!).1*z)%23)
    else none

def rankFalls (word : List ℕ) (w z : ℕ) : Bool :=
  match sixReturn word w z with
  | none => true
  | some (v,u) => decide (sixRank v u < sixRank w z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem six_return_certificate : ∀ (w z : Fin 23),
    sixRank w z ≤ 6 ∧ rankFalls sixLap0 w z = true ∧ rankFalls sixLap1 w z = true := by decide

theorem six_residues : (10:ℕ)^22%23=1 ∧ 10^21%23=7 ∧ 5^2%23=2 ∧
    12429%4368=3693 ∧ 12429%22=21 ∧ 48048%4368=0 ∧ 48048%22=0 ∧
    6*15+2*(21+1)+1=135 := by decide

/-- Each split coordinate follows this same recurrence up to relabelling the pair. -/
def nonzeroReturn (p N : ℕ) : List ℕ → ℕ → Option ℕ
  | [], x => if x = 0 then none else some x
  | j::tail, x => if x = 0 then none else nonzeroReturn p N tail (advance p N x j)

def encodedRank (row x : ℕ) : ℕ := (row >>> (4*x))%16

def checkedSplitRank (p N row cap : ℕ) (word : List ℕ) (x : ℕ) : Bool :=
  encodedRank row x ≤ cap && match nonzeroReturn p N word x with
  | none => true
  | some y => decide (encodedRank row y < encodedRank row x)

def evenRanks : ℕ := 29533734026455255378316496416489501017427773019080354465365175085130694260973987143984775103856
def oddRanks : ℕ := 3682738914404793869258943703140934781745745942118776061696368070403122949703682355004223068409007503592719691751923309582153207508897824

set_option maxRecDepth 8192 in
theorem split_rank_even : ∀ x : Fin 79, checkedSplitRank 79 10 evenRanks 15 evenLap x = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem split_rank_odd : ∀ x : Fin 113, checkedSplitRank 113 93 oddRanks 9 oddLap x = true := by
  decide +kernel

theorem split_block_lengths : 15*10+2*(28+1)+1=209 ∧
    9*62+2*(72+1)+1=705 ∧ 3*10*209=6270 ∧ 2*31*705=43710 := by decide

end DecimalBlocks.PrimeWindowGapTranslations
