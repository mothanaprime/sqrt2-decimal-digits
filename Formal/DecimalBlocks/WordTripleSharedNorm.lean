import DecimalBlocks.WordSumTriples

namespace DecimalBlocks.WordTripleSharedNorm

open WordSumTriples WordLibrarySums

private theorem exact_cell (x : ℝ) (n j : ℕ) :
    (cell x n j : ℝ) + tail x n j =
      (10:ℝ)^n * ((10:ℝ)^j*x - ⌊(10:ℝ)^j*x⌋) := by
  rw [cell_eq_block]
  simp only [radixBlock, tail, Int.fract, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat,Nat.cast_ofNat, pow_add]
  ring

/-- A collision of two actual word pairs determines a signed integer return;
its scaled error is exactly a difference of the two post-window tail sums. -/
theorem pair_return {x : ℝ} {n i j k l : ℕ}
    (h : cell x n i + cell x n j ≡ cell x n k + cell x n l [ZMOD (10:ℤ)^n]) :
    ∃ z : ℤ, |(10:ℝ)^n * ((frequency i j k l : ℝ)*x-z)| < 2 := by
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp h.symm
  refine ⟨⌊(10:ℝ)^i*x⌋ + ⌊(10:ℝ)^j*x⌋ - (⌊(10:ℝ)^k*x⌋ + ⌊(10:ℝ)^l*x⌋) + q, ?_⟩
  have hr : (cell x n i:ℝ) + cell x n j - (cell x n k+cell x n l) = (10:ℝ)^n*q := by
    exact_mod_cast hq
  have eq : (10:ℝ)^n * ((frequency i j k l:ℝ)*x -
      ((⌊(10:ℝ)^i*x⌋ + ⌊(10:ℝ)^j*x⌋ - (⌊(10:ℝ)^k*x⌋ + ⌊(10:ℝ)^l*x⌋) + q : ℤ):ℝ)) =
      tail x n i + tail x n j - (tail x n k + tail x n l) := by
    simp only [frequency, Int.cast_add, Int.cast_sub, Int.cast_pow,Int.cast_ofNat]
    linear_combination -exact_cell x n i - exact_cell x n j + exact_cell x n k + exact_cell x n l + hr
  rw [eq,abs_lt]
  have lb (v : ℕ) : 0 ≤ tail x n v := Int.fract_nonneg _
  have ub (v : ℕ) : tail x n v < 1 := Int.fract_lt_one _
  constructor <;> linarith [lb i,lb j,lb k,lb l,ub i,ub j,ub k,ub l]

/-- A common far-off starting time cancels from the determinant. -/
theorem frequency_elimination (I a b i j k : ℕ) :
    ((10:ℤ)^b-1)*frequency (I+a) j I i - ((10:ℤ)^a-1)*frequency (I+b) k I i =
    ((10:ℤ)^b-1)*(10^j-10^i) - ((10:ℤ)^a-1)*(10^k-10^i) := by
  simp only [frequency, pow_add]
  ring

theorem combine_errors {D x : ℝ} {A B t u s v : ℤ} (a : 0 ≤ A) (b : 0 < B)
    (first : |D*((t:ℝ)*x-u)| < 2) (second : |D*((s:ℝ)*x-v)| < 2) :
    |D*((((B*t-A*s:ℤ):ℝ)*x)-((B*u-A*v:ℤ):ℝ))| < 2*(A+B:ℝ) := by
  have hr : D*((((B*t-A*s:ℤ):ℝ)*x)-((B*u-A*v:ℤ):ℝ)) =
      (B:ℝ)*(D*((t:ℝ)*x-u))-(A:ℝ)*(D*((s:ℝ)*x-v)) := by push_cast; ring
  have ar : 0 ≤ (A:ℝ) := by exact_mod_cast a
  have br : 0 < (B:ℝ) := by exact_mod_cast b
  rw [hr]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul (B:ℝ), abs_mul (A:ℝ), abs_of_nonneg ar,abs_of_pos br]
  nlinarith [mul_lt_mul_of_pos_left first br,mul_le_mul_of_nonneg_left second.le ar]

def shortFreq (a b i j k : ℕ) : ℤ :=
  ((10:ℤ)^b-1)*(10^j-10^i) - ((10:ℤ)^a-1)*(10^k-10^i)

private theorem power_member (u v w X Y Z : ℕ)
    (eq : (10:ℤ)^u + 10^v + 10^w = 10^X + 10^Y + 10^Z) : u=X ∨ u=Y ∨ u=Z := by
  let M := u+v+w+X+Y+Z+1
  let U : Fin M := ⟨u,by dsimp [M]; omega⟩
  let V : Fin M := ⟨v,by dsimp [M]; omega⟩
  let W : Fin M := ⟨w,by dsimp [M]; omega⟩
  let X' : Fin M := ⟨X,by dsimp [M]; omega⟩
  let Y' : Fin M := ⟨Y,by dsimp [M]; omega⟩
  let Z' : Fin M := ⟨Z,by dsimp [M]; omega⟩
  let pos (i t : Fin M) : ℤ := if t=i then 1 else 0
  let coef (t : Fin M) := pos U t + pos V t + pos W t - (pos X' t + pos Y' t + pos Z' t)
  have range1 (i t : Fin M) : 0 ≤ pos i t ∧ pos i t ≤ 1 := by
    dsimp [pos]; split <;> decide
  have bound (t : Fin M) : |coef t| ≤ 9 := by
    have := range1 U t; have := range1 V t; have := range1 W t
    have := range1 X' t; have := range1 Y' t; have := range1 Z' t
    rw [abs_le]; dsimp only [coef]; omega
  have sum1 (i : Fin M) : ∑ t, pos i t * 10^t.val = (10:ℤ)^i.val := by simp [pos,ite_mul]
  have sum0 : ∑ t, coef t * (10:ℤ)^t.val = 0 := by
    simp only [coef, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum1]
    exact sub_eq_zero.mpr eq
  have z := WordLibrarySparseTransfer.balanced10_zero coef bound sum0 U
  by_contra! ne
  have nX : U≠X' := fun e => ne.1 (congrArg Fin.val e)
  have nY : U≠Y' := fun e => ne.2.1 (congrArg Fin.val e)
  have nZ : U≠Z' := fun e => ne.2.2 (congrArg Fin.val e)
  have vp := (range1 V U).1
  have wp := (range1 W U).1
  have hu : pos U U=1 := by simp [pos]
  have lx : pos X' U=0 := by simp [pos,nX]
  have ly : pos Y' U=0 := by simp [pos,nY]
  have lz : pos Z' U=0 := by simp [pos,nZ]
  change pos U U + pos V U + pos W U - (pos X' U + pos Y' U + pos Z' U) = 0 at z
  rw [hu,lx,ly,lz] at z
  omega

/-- Exact classification of zero elimination frequency. Three powers per side
cannot carry, and the order of the near times is recovered automatically. -/
theorem zero_shortFreq {a b i j k : ℕ} (ha : 0 < a) (hab : a < b) (hij : i ≠ j)
    (zero : shortFreq a b i j k = 0) : a+i=j ∧ b+i=k := by
  have exp : (10:ℤ)^(b+j) + 10^(a+i) + 10^k = 10^(b+i) + 10^(a+k) + 10^j := by
    simp only [shortFreq] at zero
    simp only [pow_add]; linear_combination zero
  have hbk : b+j=a+k := by rcases power_member _ _ _ _ _ _ exp with h|h|h <;> omega
  have exp2 : (10:ℤ)^(a+i) + 10^k + 10^0 = 10^(b+i)+10^j+10^0 := by
    rw [hbk] at exp; linarith
  have hji : a+i=j := by rcases power_member _ _ _ _ _ _ exp2 with h|h|h <;> omega
  exact ⟨hji,by omega⟩

/-- Starting with two congruences, the resulting approximation has six short
powers in the frequency, irrespective of the size of I. -/
theorem shared_pair_eliminate {x : ℝ} {n I a b i j k : ℕ} (hb : 0 < b)
    (h1 : cell x n (I+a) + cell x n j ≡ cell x n I + cell x n i [ZMOD (10:ℤ)^n])
    (h2 : cell x n (I+b) + cell x n k ≡ cell x n I + cell x n i [ZMOD (10:ℤ)^n]) :
    ∃ z : ℤ, |(10:ℝ)^n*((shortFreq a b i j k:ℝ)*x-z)| <
      2*((((10:ℤ)^a-1:ℤ):ℝ)+(((10:ℤ)^b-1:ℤ):ℝ)) := by
  obtain ⟨u,hu⟩ := pair_return h1
  obtain ⟨v,hv⟩ := pair_return h2
  have hA : 0 ≤ (10:ℤ)^a-1 := by have := one_le_pow₀ (show (1:ℤ) ≤ 10 by norm_num) (n:=a); omega
  have hB : 0 < (10:ℤ)^b-1 := by have := one_lt_pow₀ (show (1:ℤ) < 10 by norm_num) (Nat.ne_of_gt hb); omega
  refine ⟨(10^b-1)*u-(10^a-1)*v,?_⟩
  have h := combine_errors hA hB hu hv
  rw [frequency_elimination] at h
  exact h

/-- Fully explicit quadratic certificate for the translated shape of a triple.
The size condition involves only short exponents. -/
theorem sqrt_two_clustered {n I a b i j k : ℕ} (ha : 0<a) (hab : a<b) (hij : i≠j)
    (small : 8*|(shortFreq a b i j k:ℝ)| *
      ((((10:ℤ)^a-1:ℤ):ℝ)+(((10:ℤ)^b-1:ℤ):ℝ)) ≤ (10:ℝ)^n)
    (h1 : cell (Real.sqrt 2) n (I+a) + cell (Real.sqrt 2) n j ≡
      cell (Real.sqrt 2) n I + cell (Real.sqrt 2) n i [ZMOD (10:ℤ)^n])
    (h2 : cell (Real.sqrt 2) n (I+b) + cell (Real.sqrt 2) n k ≡
      cell (Real.sqrt 2) n I + cell (Real.sqrt 2) n i [ZMOD (10:ℤ)^n]) :
    a+i=j ∧ b+i=k := by
  apply zero_shortFreq ha hab hij
  by_contra hn
  let t := shortFreq a b i j k
  obtain ⟨z,hz⟩ := shared_pair_eliminate (ha.trans hab) h1 h2
  have gap := PrimeStrideMoments.sqrt_two_gap (-z) t hn
  rw [Int.cast_neg,neg_add_eq_sub,mul_comm (Real.sqrt 2) (t:ℝ)] at gap
  have tp : 0 < |(t:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have Dpos : 0 < (10:ℝ)^n := by positivity
  rw [abs_mul,abs_of_pos Dpos] at hz
  have gD := mul_le_mul_of_nonneg_left gap Dpos.le
  have strict := mul_lt_mul_of_pos_left hz (show 0 < 4*|(t:ℝ)| by positivity)
  change (10:ℝ)^n * |(t:ℝ)*Real.sqrt 2-z| < _ at hz
  change 8*|(t:ℝ)| * _ ≤ _ at small
  change 4*|(t:ℝ)| * ((10:ℝ)^n * |(t:ℝ)*Real.sqrt 2-z|) < _ at strict
  nlinarith only [gD,strict,small]

/-- In the aligned case the two reduced integer numerators must have exactly
the same ratio as the reduced denominator multipliers. -/
theorem aligned_recovery {D x : ℝ} {A B Q u v : ℤ} (a : 0 < A) (b : 0 < B)
    (co : IsCoprime A B) (precision : 2*(A+B:ℝ) ≤ D)
    (first : |D*(((A*Q:ℤ):ℝ)*x-u)| < 2)
    (second : |D*(((B*Q:ℤ):ℝ)*x-v)| < 2) :
    ∃ w : ℤ, u=A*w ∧ v=B*w ∧ (B:ℝ)*|D*((Q:ℝ)*x-w)| < 2 := by
  have h := combine_errors a.le b first second
  rw [show B*(A*Q)-A*(B*Q)=0 by ring] at h
  have dpos : 0 < D := by
    have a' : (0:ℝ) < A := by exact_mod_cast a
    have b' : (0:ℝ) < B := by exact_mod_cast b
    linarith
  simp only [Int.cast_zero,zero_mul,zero_sub,abs_mul,abs_neg,abs_of_pos dpos] at h
  have det : B*u-A*v=0 := by
    by_contra hn
    have one : 1 ≤ |B*u-A*v| := Int.one_le_abs hn
    have one' : (1:ℝ) ≤ |((B*u-A*v:ℤ):ℝ)| := by exact_mod_cast one
    nlinarith [mul_le_mul_of_nonneg_left one' dpos.le]
  have eq := sub_eq_zero.mp det
  have dv : A ∣ B*u := ⟨v,eq⟩
  obtain ⟨w,hw⟩ := co.dvd_of_dvd_mul_left dv
  have hv : v = B*w := by
    rw [hw] at eq
    exact mul_left_cancel₀ a.ne' (by linear_combination -eq : A*v=A*(B*w))
  refine ⟨w,hw,hv,?_⟩
  rw [hv] at second
  have hmul : ((B*Q:ℤ):ℝ)*x-((B*w:ℤ):ℝ) = B*((Q:ℝ)*x-w) := by push_cast; ring
  rw [hmul, mul_left_comm,abs_mul,abs_of_pos (show 0 < (B:ℝ) by exact_mod_cast b)] at second
  exact second

/-- A phase shadow for the multiplier 1+10^L has only three possible
integer labels, including all tail carries of the two original words. -/
theorem three_phase_labels {x θ : ℝ} {n L i : ℕ} {w : ℤ}
    (near : |(10:ℝ)^n*((10:ℝ)^i*((1+10^L)*x)-(w:ℝ)-θ)| ≤ 1/4) :
    ∃ z : ℤ, (cell x n i+cell x n (L+i)) ≡ z [ZMOD (10:ℤ)^n] ∧
      z ≤ ⌊(10:ℝ)^n*θ+1/4⌋ ∧ ⌊(10:ℝ)^n*θ+1/4⌋ ≤ z+2 := by
  let d : ℤ := w-⌊(10:ℝ)^i*x⌋-⌊(10:ℝ)^(L+i)*x⌋
  let z : ℤ := cell x n i+cell x n (L+i)-(10:ℤ)^n*d
  refine ⟨z,Int.modEq_iff_dvd.mpr ⟨-d,by dsimp [z]; ring⟩,?_⟩
  have h : (z:ℝ) + tail x n i + tail x n (L+i) - (10:ℝ)^n*θ =
      (10:ℝ)^n*((10:ℝ)^i*((1+10^L)*x)-(w:ℝ)-θ) := by
    simp only [z,d,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
    have h1 := exact_cell x n i
    have h2 := exact_cell x n (L+i)
    rw [pow_add] at h2
    rw [pow_add]
    linear_combination h1+h2
  rw [← h,abs_le] at near
  have lo (v : ℕ) : 0 ≤ tail x n v := Int.fract_nonneg _
  have hi (v : ℕ) : tail x n v < 1 := Int.fract_lt_one _
  constructor
  · exact Int.le_floor.mpr (by linarith [lo i,lo (L+i)])
  · have lower : (⌊(10:ℝ)^n*θ+1/4⌋ : ℝ) < (z:ℝ)+3 := by
      linarith [Int.floor_le ((10:ℝ)^n*θ+1/4),hi i,hi (L+i)]
    have lower' : ⌊(10:ℝ)^n*θ+1/4⌋ < z+3 := by exact_mod_cast lower
    omega

/-- Any set of distinct inputs whose sums have been localized to Y contributes
at least its cardinality minus twice the size of Y to the mass of rich sums. -/
theorem rich_cover_mass {ι γ : Type*} [DecidableEq γ] (I : Finset ι) (Y : Finset γ)
    (f : ι → γ) (r : γ → ℕ) (covers : ∀ i ∈ I, f i ∈ Y)
    (embed : ∀ y ∈ Y, (I.filter (fun i => f i = y)).card ≤ r y) :
    I.card ≤ 2*Y.card + ∑ y ∈ Y.filter (fun y => 3 ≤ r y), r y := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise covers]
  calc
    _ ≤ ∑ y ∈ Y, (2 + if 3 ≤ r y then r y else 0) := by
      apply Finset.sum_le_sum
      intro y hy
      have h := embed y hy
      split_ifs <;> omega
    _ = _ := by simp [Finset.sum_add_distrib,Finset.sum_filter,mul_comm]

/-- The union lower bound with intersections of any two neighbourhoods
of size at most one. -/
theorem few_shared_neighbours {G J : Type*} [DecidableEq G] [DecidableEq J]
    (Y : Finset J) (N : J → Finset G)
    (overlap : ∀ y z, y ≠ z → ((N y) ∩ (N z)).card ≤ 1) :
    ∑ y ∈ Y, (N y).card ≤ (Y.biUnion N).card + Y.card.choose 2 := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert y Y hy ih =>
    have incl : N y ∩ Y.biUnion N ⊆ Y.biUnion (fun z => N y ∩ N z) := by
      intro v hv
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hv
      obtain ⟨z,hz,hv⟩ := Finset.mem_biUnion.mp hb
      exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_inter.mpr ⟨ha,hv⟩⟩
    have cap : (N y ∩ Y.biUnion N).card ≤ Y.card := by
      calc
        _ ≤ _ := Finset.card_le_card incl
        _ ≤ ∑ z ∈ Y, (N y ∩ N z).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Y, 1 := Finset.sum_le_sum (fun z hz => overlap y z (fun e => hy (e ▸ hz)))
        _ = _ := by simp
    have union := Finset.card_union_add_card_inter (N y) (Y.biUnion N)
    rw [Finset.sum_insert hy,Finset.biUnion_insert,Finset.card_insert_of_not_mem hy,
        Nat.choose_succ_succ, Nat.choose_one_right]
    change (N y).card + _ ≤ _ + (Y.card + Y.card.choose 2)
    omega

/-- The actual four-sum colour condition forces the almost-disjoint bound
for arbitrary selected modular targets. -/
theorem sidon_target_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A S Y : Finset G) (recover : WordSumCoreCount.PositiveRecovery S) :
    ∑ y ∈ Y, reps A S y ≤ A.card + Y.card.choose 2 := by
  classical
  let N (y : G) := A.filter (fun a => y-a ∈ S)
  have overlap (y z : G) (hne : y ≠ z) : (N y ∩ N z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨hay,haz⟩ := Finset.mem_inter.mp ha
    obtain ⟨hby,hbz⟩ := Finset.mem_inter.mp hb
    have ca := (Finset.mem_filter.mp hay).2
    have da := (Finset.mem_filter.mp haz).2
    have cb := (Finset.mem_filter.mp hby).2
    have db := (Finset.mem_filter.mp hbz).2
    have na : y-a ≠ z-a := fun h => hne (sub_left_inj.mp h)
    have nb : y-b ≠ z-b := fun h => hne (sub_left_inj.mp h)
    have eq := recover (y-a) ca _ ca (z-a) da _ da (y-b) cb _ cb (z-b) db _ db
      ⟨na,na,na,na⟩ ⟨nb,nb,nb,nb⟩ (by abel)
    rcases eq with h|h <;> exact sub_right_inj.mp h.1
  have incl : Y.biUnion N ⊆ A := by
    intro t ht; obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp ht
    exact (Finset.mem_filter.mp hw).1
  exact (few_shared_neighbours Y N overlap).trans (Nat.add_le_add_right (Finset.card_le_card incl) _)

end DecimalBlocks.WordTripleSharedNorm
