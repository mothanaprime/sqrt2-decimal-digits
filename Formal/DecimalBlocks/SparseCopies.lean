import DecimalBlocks.ExceptionalLower
import DecimalBlocks.Realization
import DecimalBlocks.ThirtyFour

namespace DecimalBlocks.SparseCopies
open Finset
noncomputable section

/-- The recurring nonzero digit is 1 and the distance between ones tends to infinity. -/
structure UnitPulses (x : ℝ) : Prop where
  binary : ∃ N, ∀ n ≥ N, decimalDigit x n = 0 ∨ decimalDigit x n = 1
  frequent : ∀ N, ∃ n ≥ N, decimalDigit x n = 1
  gaps : ∀ L : ℕ, ∃ N, ∀ i ≥ N, ∀ j > i, decimalDigit x i = 1 → decimalDigit x j = 1 → i+L ≤ j

private theorem step (x : ℝ) (n : ℕ) :
    decimalPrefix x (n+1) = 10*decimalPrefix x n + decimalDigit x n := by
  have h := decimalPrefix_succ_div x n
  unfold decimalDigit
  omega

private theorem zeros (x : ℝ) (s k : ℕ) (hs : ∀ i, s ≤ i → i < s+k → decimalDigit x i=0) :
    decimalPrefix x (s+k) = 10^k*decimalPrefix x s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc,step x (s+k),hs _ (by omega) (by omega),Nat.add_zero,
      ih (fun i h l => hs _ h (by omega)),pow_succ']
    ring

/-- A run of zeros longer than the multiplier eliminates every carry into the prefix. -/
theorem prefix_mul_of_zeros (x : ℝ) (hx : 0 ≤ x) (m s k : ℕ) (hm : m<10^k)
    (hz : ∀ i, s ≤ i → i < s+k → decimalDigit x i=0) :
    decimalPrefix ((m:ℝ)*x) s=m*decimalPrefix x s := by
  have high := Nat.lt_floor_add_one ((10:ℝ)^(s+k)*x)
  change _ < (decimalPrefix x (s+k):ℝ)+1 at high
  rw [zeros x s k hz,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] at high
  have low := Nat.floor_le (by positivity : 0 ≤ (10:ℝ)^s*x)
  change (decimalPrefix x s:ℝ) ≤ _ at low
  have kpos : 0<(10:ℝ)^k := by positivity
  have err : (10:ℝ)^s*x-(decimalPrefix x s:ℝ)<1/(10:ℝ)^k := by
    apply (lt_div_iff₀ kpos).mpr
    linarith only [high]
  have e : (m:ℝ)*((10:ℝ)^s*x-(decimalPrefix x s:ℝ))<1 := by
    calc _ ≤ (m:ℝ)*(1/(10:ℝ)^k) := mul_le_mul_of_nonneg_left err.le (by positivity)
         _ < _ := by rw [mul_one_div,div_lt_one kpos]; exact_mod_cast hm
  apply (Nat.floor_eq_iff (by positivity)).mpr
  push_cast
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left low (show 0 ≤ (m:ℝ) by positivity)],
    by linarith only [e]⟩

/-- A pulse at position n+j writes the j-th digit of m at position n of mx. -/
theorem copy_at_digit (x : ℝ) (hx : 0 ≤ x) (m n j k a : ℕ) (hm : m<10^k)
    (zbefore : ∀ i, n ≤ i → i<n+j → decimalDigit x i=0)
    (hit : decimalDigit x (n+j)=a)
    (zafter : ∀ i, n+j+1 ≤ i → i<n+j+1+k → decimalDigit x i=0) :
    decimalDigit ((m:ℝ)*x) n=(m*a)/10^j%10 := by
  have atEnd := prefix_mul_of_zeros x hx m (n+j+1) k hm zafter
  rw [step x (n+j),hit,zeros x n j zbefore] at atEnd
  have drop := decimalPrefix_dropPlaces ((m:ℝ)*x) (n+1) j
  rw [show n+1+j=n+j+1 by omega,atEnd] at drop
  rw [decimalDigit,←drop]
  have rearr : m*(10*(10^j*decimalPrefix x n)+a)=
      10^j*(10*(m*decimalPrefix x n))+m*a := by ring
  rw [rearr,Nat.mul_add_div (by positivity)]
  omega

private theorem copy_at (x : ℝ) (hx : 0 ≤ x) (m n j k : ℕ) (hm : m<10^k)
    (zbefore : ∀ i, n ≤ i → i<n+j → decimalDigit x i=0)
    (hit : decimalDigit x (n+j)=1)
    (zafter : ∀ i, n+j+1 ≤ i → i<n+j+1+k → decimalDigit x i=0) :
    decimalDigit ((m:ℝ)*x) n=m/10^j%10 := by
  simpa using copy_at_digit x hx m n j k 1 hm zbefore hit zafter

theorem eventually_avoids_iff (x : ℝ) (hx : 0 ≤ x) (pulse : UnitPulses x)
    (m d : ℕ) :
    (∃ N, ∀ n ≥ N, decimalDigit ((m:ℝ)*x) n ≠ d) ↔ ∀ j : ℕ, m/10^j%10 ≠ d := by
  classical
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt m (by decide : (1:ℕ)<10)
  obtain ⟨t,bt⟩ := pulse.binary
  constructor
  · rintro ⟨N,after⟩ j
    obtain ⟨s,gs⟩ := pulse.gaps (k+j+2)
    obtain ⟨p,hp,hit⟩ := pulse.frequent (max (max s t) N+j)
    let n := p-j
    have pos : n+j=p := by dsimp [n]; omega
    have nm : s ≤ n ∧ t ≤ n ∧ N ≤ n := by dsimp [n]; omega
    have copy := copy_at x hx m n j k hk (fun i hi lt => ?_) (by rwa [pos]) (fun i hi lt => ?_)
    · rw [←copy]; exact after n nm.2.2
    · rcases bt i (by omega) with h | h
      · exact h
      · have := gs i (by omega) p (by omega) h hit
        omega
    · rcases bt i (by omega) with h | h
      · exact h
      · have := gs p (by omega) i (by omega) hit h
        omega
  · intro clean
    obtain ⟨s,gs⟩ := pulse.gaps (k+2)
    refine ⟨max t s,fun n hn => ?_⟩
    let pred := fun j : ℕ => decimalDigit x (n+j)=1
    have ex : ∃ j, pred j := by
      obtain ⟨p,hp,hit⟩ := pulse.frequent n
      exact ⟨p-n,by simpa [pred,Nat.add_sub_cancel' hp] using hit⟩
    let j := Nat.find ex
    have hit : decimalDigit x (n+j)=1 := Nat.find_spec ex
    have copy := copy_at x hx m n j k hk (fun i hi lt => ?_) hit (fun i hi lt => ?_)
    · rw [copy]; exact clean j
    · rcases bt i (by omega) with h | h
      · exact h
      · have p : pred (i-n) := by simpa [pred,Nat.add_sub_cancel' hi] using h
        have := Nat.find_min' ex p
        change j ≤ i-n at this
        omega
    · rcases bt i (by omega) with h | h
      · exact h
      · have := gs (n+j) (by omega) i (by omega) hit h
        omega

def clean (m : ℕ) : Prop := ∀ j : ℕ, m/10^j%10 ≠ 7

theorem clean_count (r : ℕ) :
    (by classical exact ((range (10^r)).filter clean).card) = 9^r := by
  classical
  let D := {d : Fin 10 // d ≠ 7}
  let f := fun (w : Fin r → D) => wordValue (fun i => (w i).val)
  have finj : Function.Injective f := by
    intro u v eq
    have e := wordValue_injective r eq
    funext i; exact Subtype.ext (congrFun e i)
  have onto (m : ℕ) (hm : m < 10^r) : ∃ w : Fin r → Fin 10, wordValue w=m := by
    let g := fun w : Fin r → Fin 10 => (⟨wordValue w,wordValue_lt_ten_pow w⟩ : Fin (10^r))
    have hg : Function.Bijective g := (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => wordValue_injective r (congrArg Fin.val h),by simp [Fintype.card_fun]⟩
    obtain ⟨w,h⟩ := hg.2 ⟨m,hm⟩
    exact ⟨w,congrArg Fin.val h⟩
  have sets : (range (10^r)).filter clean=univ.image f := by
    ext m
    constructor
    · intro h
      obtain ⟨hm,ok⟩ := mem_filter.mp h
      obtain ⟨w,rfl⟩ := onto m (mem_range.mp hm)
      have hd (i : Fin r) : w i ≠ 7 := by
        intro same
        have b := ok (r-1-i.val)
        rw [wordValue_digit w i,same] at b
        exact b rfl
      exact mem_image.mpr ⟨fun i => ⟨w i,hd i⟩,mem_univ _,rfl⟩
    · intro h
      obtain ⟨w,_,rfl⟩ := mem_image.mp h
      let v := fun i => (w i).val
      have size := wordValue_lt_ten_pow v
      refine mem_filter.mpr ⟨mem_range.mpr size,?_⟩
      intro j
      by_cases jr : j<r
      · let i : Fin r := ⟨r-1-j,by omega⟩
        have pos : r-1-i.val=j := by dsimp [i]; omega
        have val := wordValue_digit v i
        rw [pos] at val
        change wordValue v/10^j%10 ≠ 7
        rw [val]
        exact fun eq => (w i).property (Fin.ext eq)
      · change wordValue v/10^j%10 ≠ 7
        have cap := Nat.pow_le_pow_right (by decide : 0<10) (show r ≤ j by omega)
        simp [Nat.div_eq_of_lt (size.trans_le cap)]
  rw [sets,card_image_of_injective _ finj]
  have card : Fintype.card D=9 := by simp [D]
  simp [Fintype.card_fun,card]

private theorem suffix_clean {r m : ℕ} (ok : clean m) : clean (m % 10^r) := by
  intro j
  by_cases jr : j<r
  · have split : 10^r=10^j*(10*10^(r-(j+1))) := by
      rw [←pow_succ',←pow_add]; congr 1; omega
    rw [split,Nat.mod_mul_right_div_self]
    have d : 10 ∣ 10*10^(r-(j+1)) := dvd_mul_right _ _
    rw [Nat.mod_mod_of_dvd _ d]
    exact ok j
  · have cap := Nat.pow_le_pow_right (by decide : 0<10) (show r ≤ j by omega)
    have sm := Nat.mod_lt m (by positivity : 0<10^r)
    simp [Nat.div_eq_of_lt (sm.trans_le cap)]

private theorem one_prefix {r i : ℕ} (hi : i<10^r) : clean (10^r+i) ↔ clean i := by
  constructor
  · intro h
    simpa [Nat.mod_eq_of_lt hi] using suffix_clean (r:=r) h
  · intro h j
    rcases lt_trichotomy j r with small | rfl | large
    · have split : 10^r=10^j*(10*10^(r-(j+1))) := by
        rw [←pow_succ',←pow_add]; congr 1; omega
      rw [split,Nat.mul_add_div (by positivity)]
      have := h j
      omega
    · rw [show 10^j+i=10^j*1+i by omega,Nat.mul_add_div (by positivity),
          Nat.div_eq_of_lt hi]; decide
    · have p : 10^(r+1) ≤ 10^j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at p
      simp [Nat.div_eq_of_lt (show 10^r+i<10^j by omega)]

/-- Actual exceptional offsets i in [0,10^r) for multipliers a+i. -/
noncomputable def badOffsets (x : ℝ) (a r : ℕ) : Finset ℕ := by
  classical
  exact (range (10^r)).filter (fun i => ∃ N, ∀ n ≥ N, decimalDigit (((a+i:ℕ):ℝ)*x) n ≠ 7)

/-- The uniform worst translated interval for every separated unit-pulse
decimal contains exactly 9^r exceptions, achieved by the interval starting at 10^r. -/
theorem exact_window (x : ℝ) (hx : 0 ≤ x) (pulse : UnitPulses x) (r : ℕ) :
    (∀ a, (badOffsets x a r).card ≤ 9^r) ∧ (badOffsets x (10^r) r).card=9^r := by
  classical
  have mem (a i : ℕ) : i∈badOffsets x a r ↔ i<10^r ∧ clean (a+i) := by
    simp only [badOffsets,mem_filter,mem_range]
    exact and_congr_right (fun _ => eventually_avoids_iff x hx pulse (a+i) 7)
  constructor
  · intro a
    rw [←clean_count r]
    apply card_le_card_of_injOn (fun i => (a+i)%10^r)
    · intro i h
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),suffix_clean ((mem _ _).mp h).2⟩
    · intro i hi j hj eq
      have di := ((mem _ _).mp hi).1
      have dj := ((mem _ _).mp hj).1
      have cancel : i ≡ j [MOD 10^r] :=
        Nat.ModEq.add_left_cancel' a eq
      simpa [Nat.ModEq,Nat.mod_eq_of_lt di,Nat.mod_eq_of_lt dj] using cancel
  · have same : badOffsets x (10^r) r=(range (10^r)).filter clean := by
      ext i
      rw [mem,mem_filter,mem_range]
      exact and_congr_right (fun h => one_prefix h)
    rw [same,clean_count]

/-- The decimal with ones at (one-based) positions 2, 4, 9, 19, 39, ... . -/
private def foldedStream (i : ℕ) : Fin 10 := by
  classical
  exact if i = 1 ∨ ∃ a : ℕ, i+2=5*2^a then 1 else 0

def foldedReal : ℝ := Rotations.digitTail foldedStream 0

theorem folded_pulses : UnitPulses foldedReal := by
  classical
  have small (i : ℕ) : (foldedStream i).val = 0 ∨ (foldedStream i).val = 1 := by
    unfold foldedStream
    split <;> simp
  have digits (i : ℕ) : decimalDigit foldedReal i = (foldedStream i).val := by
    have h := Rotations.realDigitStream_digitTail foldedStream
      (fun n => ⟨n,le_rfl,by rcases small n with h|h <;> omega⟩)
    exact congrArg Fin.val (congrFun h i)
  have marker (i : ℕ) : decimalDigit foldedReal i=1 ↔
      i=1 ∨ ∃ a : ℕ, i+2=5*2^a := by
    rw [digits,foldedStream]
    split <;> simp_all
  refine ⟨⟨0,fun i _ => (digits i) ▸ small i⟩,?_,?_⟩
  · intro N
    obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (N+2) (by decide : (1:ℕ)<2)
    exact ⟨5*2^a-2,by omega,(marker _).mpr (Or.inr ⟨a,by omega⟩)⟩
  · intro L
    refine ⟨max 2 L,fun i hi j hj h1 h2 => ?_⟩
    rcases (marker i).mp h1 with e|⟨a,ha⟩
    · omega
    rcases (marker j).mp h2 with e|⟨b,hb⟩
    · omega
    have hab : a < b := by
      by_contra! rev
      have h := Nat.pow_le_pow_right (by decide : 0<2) rev
      omega
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤b by omega)
    rw [pow_succ] at h
    omega

/-- The same explicit real realizes equality at every scale. -/
theorem folded_exact (r : ℕ) :
    (∀ a, (badOffsets foldedReal a r).card ≤ 9^r) ∧
      (badOffsets foldedReal (10^r) r).card = 9^r := by
  apply exact_window foldedReal _ folded_pulses
  unfold foldedReal Rotations.digitTail
  apply tsum_nonneg
  intro i
  positivity

/-- Two different reduced fractions with numerator divisible by u and
denominator divisible by v are separated on the improved scale uv/(q₁q₂).
Reducedness is unnecessary once the integer cross-products differ. -/
theorem rational_spacing (u v a b c d : ℕ) (hv : 0 < v) (hc : 0 < c) (hd : 0 < d)
    (neq : a*d ≠ b*c) :
    (u:ℝ)*v / ((v*c:ℕ)*(v*d:ℕ) : ℕ) ≤
      |((u*a:ℕ):ℝ)/(v*c:ℕ) - ((u*b:ℕ):ℝ)/(v*d:ℕ)| := by
  have hr : (0:ℝ)<v := by exact_mod_cast hv
  have hcr : (0:ℝ)<c := by exact_mod_cast hc
  have hdr : (0:ℝ)<d := by exact_mod_cast hd
  have det : (1:ℝ) ≤ |(a:ℝ)*d-b*c| := by
    rcases lt_or_gt_of_ne neq with lt|gt
    · have h : (a:ℝ)*d+1 ≤ b*c := by exact_mod_cast (show a*d+1 ≤ b*c by omega)
      rw [abs_of_neg (by linarith)]; linarith
    · have h : (b:ℝ)*c+1 ≤ a*d := by exact_mod_cast (show b*c+1 ≤ a*d by omega)
      rw [abs_of_pos (by linarith)]; linarith
  push_cast
  have eq : (u:ℝ)*a/(v*c)-(u:ℝ)*b/(v*d) =
      ((u:ℝ)*v)*((a:ℝ)*d-b*c)/(((v:ℝ)*c)*(v*d)) := by field_simp; ring
  rw [eq,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (u:ℝ)*v),
    abs_of_nonneg (by positivity : 0 ≤ ((v:ℝ)*c)*(v*d))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa using mul_le_mul_of_nonneg_left det (show 0 ≤ (u:ℝ)*v by positivity)

/-- Halving a tail of zeros and widely separated twos gives unit pulses.
One digit after the beginning of the tail suffices to clear any prefix carry. -/
theorem unitPulses_half (x : ℝ)
    (binary : ∃ N, ∀ n ≥ N, decimalDigit x n=0 ∨ decimalDigit x n=2)
    (frequent : ∀ N, ∃ n ≥ N, decimalDigit x n=2)
    (gaps : ∀ L : ℕ, ∃ N, ∀ i ≥ N, ∀ j > i,
      decimalDigit x i=2 → decimalDigit x j=2 → i+L ≤ j) : UnitPulses (x/2) := by
  obtain ⟨N,after⟩ := binary
  have half (s : ℕ) : decimalPrefix (x/2) s = decimalPrefix x s/2 := by
    unfold decimalPrefix
    rw [← Nat.floor_div_ofNat]
    congr 1
    ring
  have read (n : ℕ) (hn : N<n) : decimalDigit (x/2) n=decimalDigit x n/2 := by
    obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
    have prev := after j (by omega)
    have split := decimalPrefix_succ_div x (j+1)
    unfold decimalDigit at prev ⊢
    rw [half]
    omega
  refine ⟨⟨N+1,fun n hn => ?_⟩,fun M => ?_,fun L => ?_⟩
  · rw [read n (by omega)]
    have := after n (by omega)
    omega
  · obtain ⟨n,hn,hit⟩ := frequent (max M (N+1))
    exact ⟨n,by omega,by rw [read n (by omega),hit]⟩
  · obtain ⟨M,g⟩ := gaps L
    refine ⟨max (N+1) M,fun i hi j hj d e => g i (by omega) j hj ?_ ?_⟩
    · rw [read i (by omega)] at d
      have := after i (by omega)
      omega
    · rw [read j (by omega)] at e
      have := after j (by omega)
      omega

/-- When x/2 has separated unit pulses, m is exceptional for x exactly
when the integer 2m has no digit seven. -/
theorem double_pulses_iff (x : ℝ) (hx : 0 ≤ x) (p : UnitPulses (x/2)) (m : ℕ) :
    (∃ N, ∀ n ≥ N, decimalDigit ((m:ℝ)*x) n ≠ 7) ↔ clean (2*m) := by
  have h := eventually_avoids_iff (x/2) (by positivity) p (2*m) 7
  have e : ((2*m:ℕ):ℝ)*(x/2)=m*x := by push_cast; ring
  rwa [e] at h

private theorem even_suffix_clean (n d : ℕ) (hd : d<5) :
    clean (10*n+2*d) ↔ clean n := by
  have succ_eq (j : ℕ) : (10*n+2*d)/10^(j+1) = n/10^j := by
    rw [pow_succ',←Nat.div_div_eq_div_mul]
    have h : (10*n+2*d)/10=n := by omega
    rw [h]
  constructor
  · intro h j
    have s := h (j+1)
    rwa [succ_eq] at s
  · intro h j
    cases j with
    | zero => simp; omega
    | succ j => rw [succ_eq]; exact h j

private theorem prefix_clean_lt_seven (r a i : ℕ) (ha : a<7) (hi : i<10^r) :
    clean (10^r*a+i) ↔ clean i := by
  constructor
  · intro h
    simpa [Nat.mul_add_mod,Nat.mod_eq_of_lt hi] using suffix_clean (r:=r) h
  · intro h j
    rcases lt_trichotomy j r with small | rfl | large
    · have split : 10^r=10^j*(10*10^(r-(j+1))) := by
        rw [←pow_succ',←pow_add]; congr 1; omega
      rw [split,Nat.mul_assoc,Nat.mul_add_div (by positivity),Nat.mul_assoc]
      have := h j
      omega
    · rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hi]
      omega
    · have p : 10^(r+1) ≤ 10^j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at p
      have mulBound := Nat.mul_le_mul_left (10^r) (show a≤6 by omega)
      simp [Nat.div_eq_of_lt (show 10^r*a+i<10^j by omega)]

/-- The interval [10^(r+1),2*10^(r+1)) has exactly 10*9^r exceptions
when x/2 has separated unit pulses. -/
theorem double_pulses_exact (x : ℝ) (hx : 0 ≤ x) (p : UnitPulses (x/2)) (r : ℕ) :
    (badOffsets x (10^(r+1)) (r+1)).card=10*9^r := by
  classical
  let P := 10^r
  let T := (range P).filter clean
  have hP : 0<P := by dsimp [P]; positivity
  have size : 10^(r+1)=10*P := pow_succ' _ _
  have ht {i : ℕ} : i∈T ↔ i<P ∧ clean i := by simp [T]
  let pack (s : Fin 2 × T × Fin 5) : ℕ :=
    5*(P*s.1.val+s.2.1.val)+s.2.2.val
  have legal (b t d : ℕ) (hb : b<2) (hi : t<P) (hd : d<5) :
      clean (2*(10^(r+1)+(5*(P*b+t)+d))) ↔ clean t := by
    have eq : 2*(10^(r+1)+(5*(P*b+t)+d)) = 10*(P*(2+b)+t)+2*d := by rw [size]; ring
    rw [eq,even_suffix_clean _ _ hd]
    exact prefix_clean_lt_seven _ _ _ (by omega) hi
  have segments (b : Fin 2) : b.val=0 ∨ b.val=1 := by omega
  have injective : Function.Injective pack := by
    rintro ⟨b,t,d⟩ ⟨c,u,e⟩ eq
    change 5*(P*b.val+t.val)+d.val=5*(P*c.val+u.val)+e.val at eq
    have tP := (ht.mp t.property).1
    have uP := (ht.mp u.property).1
    have dr := d.isLt
    have er := e.isLt
    have bc : b.val=c.val := by
      rcases segments b with h|h <;> rcases segments c with g|g <;> simp_all <;> omega
    rw [bc] at eq
    have tu : t.val=u.val := by omega
    have de : d.val=e.val := by omega
    exact Prod.ext (Fin.ext bc) (Prod.ext (Subtype.ext tu) (Fin.ext de))
  have sets : badOffsets x (10^(r+1)) (r+1) = univ.image pack := by
    ext i
    simp only [badOffsets,mem_filter,mem_range,double_pulses_iff x hx p]
    constructor
    · rintro ⟨hi,hclean⟩
      rw [size] at hi
      let b := if i/5<P then 0 else 1
      let t := i/5-P*b
      have hb : b<2 := by dsimp [b]; split <;> decide
      have tP : t<P := by dsimp [b,t]; split <;> simp_all; omega
      have rep : 5*(P*b+t)+i%5=i := by dsimp [b,t]; split <;> simp_all <;> omega
      have same := legal b t (i%5) hb tP (by omega)
      rw [rep] at same
      have good := same.mp hclean
      exact mem_image.mpr ⟨⟨⟨b,hb⟩,⟨t,ht.mpr ⟨tP,good⟩⟩,⟨i%5,by omega⟩⟩,mem_univ _,rep⟩
    · intro mem
      obtain ⟨⟨b,t,d⟩,_,rfl⟩ := mem_image.mp mem
      obtain ⟨tP,hclean⟩ := ht.mp t.property
      change 5*(P*b.val+t.val)+d.val < _ ∧ _
      refine ⟨?_,(legal _ _ _ b.isLt tP d.isLt).mpr hclean⟩
      rw [size]
      have := d.isLt
      rcases segments b with h|h <;> rw [h] <;> omega
  rw [sets,card_image_of_injective _ injective,card_univ]
  have cT : T.card=9^r := clean_count r
  simp [cT]
  ring

/-- The old 34-multiplier obstruction, if its twos drift apart, has
exactly (10/9) times 9^k exceptions on the displayed intervals. -/
theorem sqrt_two_sparse_34_exact
    (miss : ¬HasBlockMultiplier 10 1 34 7 (Real.sqrt 2))
    (gaps : ∀ L : ℕ, ∃ N, ∀ i ≥ N, ∀ j > i,
      decimalDigit (Real.sqrt 2) i=2 → decimalDigit (Real.sqrt 2) j=2 → i+L ≤ j)
    (r : ℕ) :
    (badOffsets (Real.sqrt 2) (10^(r+1)) (r+1)).card=10*9^r := by
  obtain ⟨t,after⟩ := ThirtyFour.sqrt_two_no_multiplier_seven_iff.mp miss
  apply double_pulses_exact _ (Real.sqrt_nonneg _) _ r
  apply unitPulses_half _ ⟨t,fun j hj => (after j hj).1⟩ _ gaps
  intro N
  by_contra! absent
  apply not_irrational_of_eventuallyConstant_decimalDigit (Real.sqrt_nonneg _) _ irrational_sqrt_two
  exact ⟨max N t,0,fun j hj => ((after j (by omega)).1).resolve_right (absent j (by omega))⟩

end
end DecimalBlocks.SparseCopies
