import DecimalBlocks.ThirtyFourCarry
import Mathlib.Data.Finset.Sort

namespace DecimalBlocks.GapMultiplicity
open Finset SparseCarry ThirtyFour
noncomputable section

/-- A finite list of positive integers with at most M copies of each value
has sum at least its squared length divided by 2M. -/
theorem square_card_le (G : Finset ℕ) (g : ℕ → ℕ) (M : ℕ)
    (pos : ∀ j ∈ G, 0 < g j) (cap : ∀ d, (G.filter (fun j => g j=d)).card ≤ M) :
    G.card^2 ≤ 2*M*∑ j ∈ G, g j := by
  classical
  have bound (d : ℕ) : (G.filter (fun j => g j ≤ d)).card ≤ M*d := by
    let K := G.filter (fun j => g j ≤ d)
    have image : K.toSet.MapsTo g (Icc 1 d) := fun j hj =>
      mem_Icc.mpr ⟨pos _ (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
    calc K.card = ∑ t ∈ Icc 1 d, (K.filter (fun j => g j=t)).card :=
           card_eq_sum_card_fiberwise image
         _ ≤ ∑ _ ∈ Icc 1 d, M := sum_le_sum (fun t _ =>
           (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (cap t))
         _ = _ := by simp [Nat.mul_comm]
  let f := fun j i => if g i ≤ g j then 1 else 0
  have first : (∑ j ∈ G, ∑ i ∈ G, f j i) ≤ M*∑ j ∈ G, g j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    simpa [f] using bound (g j)
  have second : (∑ j ∈ G, ∑ i ∈ G, f i j) ≤ M*∑ j ∈ G, g j := by
    rwa [sum_comm]
  have both := sum_le_sum (s:=G) (fun j _ => sum_le_sum (s:=G)
    (fun i _ => show 1 ≤ f j i+f i j by dsimp [f]; split <;> split <;> omega))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at both
  rw [pow_two]
  linarith only [first,second,both]

/-- Increasing enumeration of A on indices below its cardinality. -/
def atIndex (A : Finset ℕ) (j : ℕ) : ℕ :=
  if h : j<A.card then A.orderEmbOfFin rfl ⟨j,h⟩ else 0

def gap (A : Finset ℕ) (j : ℕ) : ℕ := atIndex A (j+1)-atIndex A j

private theorem step (A : Finset ℕ) {j : ℕ} (h : j+1 < A.card) :
    atIndex A j < atIndex A (j+1) := by
  simp only [atIndex,dif_pos h,dif_pos (show j<A.card by omega)]
  exact (A.orderEmbOfFin rfl).strictMono (by simp)

private theorem rank_bound (A G : Finset ℕ)
    (sub : G ⊆ range (A.card-1))
    (cap : ∀ d, (G.filter (fun j => gap A j=d)).card ≤ 11)
    (j : ℕ) (hj : j < A.card) :
    (j-(A.card-1-G.card))^2 ≤ 22*atIndex A j := by
  let S := (range j) ∩ G
  have subG : S ⊆ G := inter_subset_right
  have pos (i : ℕ) (hi : i∈S) : 0<gap A i := by
    have lt := mem_range.mp (mem_inter.mp hi).1
    exact Nat.sub_pos_of_lt (step A (by omega))
  have sq := square_card_le S (gap A) 11 pos (fun d =>
    (card_le_card (filter_subset_filter _ subG)).trans (cap d))
  have comp : range j \ G ⊆ range (A.card-1) \ G :=
    sdiff_subset_sdiff (range_mono (by omega)) (Subset.refl _)
  have cc := card_le_card comp
  rw [card_sdiff sub,card_range] at cc
  have split := card_sdiff_add_card_inter (range j) G
  rw [card_range] at split
  have amount : j-(A.card-1-G.card) ≤ S.card := by dsimp [S]; omega
  have sums : ∀ n ≤ j, ∑ i ∈ range n, gap A i ≤ atIndex A n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have prior := ih (by omega)
      have asc := step A (show n+1<A.card by omega)
      rw [sum_range_succ]
      dsimp only [gap] at *
      omega
  have total := (sum_le_sum_of_subset (s:=S) (t:=range j) (f:=gap A) inter_subset_left).trans (sums j le_rfl)
  exact (Nat.pow_le_pow_left amount 2).trans (sq.trans (Nat.mul_le_mul_left 22 total))

private def cells := ((range 65) ×ˢ (range 65)).filter
  (fun p : ℕ × ℕ => p.1^2+p.2^2 ≤ 64^2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem cell_count : cells.card = 3278 := by decide +kernel

set_option maxRecDepth 2000 in
/-- Count ordered sums by locating the two ranks on a rational grid in the
quarter disk. Rows and columns of low rank account for the extra copies of a gap value. -/
theorem triangle_upper (A G : Finset ℕ) (t : ℕ) (ht : 0<t)
    (sub : G ⊆ range (A.card-1))
    (cap : ∀ d, (G.filter (fun j => gap A j=d)).card ≤ 11) :
    ((A ×ˢ A).filter (fun p => p.1+p.2 ≤ 90112*t^2)).card ≤
      3278*(22*t)^2+2*(A.card-1-G.card)*A.card := by
  classical
  let B := A.card-1-G.card
  let H := 22*t
  have hH : 0<H := by dsimp [H]; omega
  let rank (a : ℕ) := if h : a∈A then ((A.orderIsoOfFin rfl).symm ⟨a,h⟩).val else 0
  have index {a : ℕ} (ha : a∈A) : atIndex A (rank a)=a := by
    simp only [rank,dif_pos ha,atIndex,dif_pos (Fin.isLt _)]
    exact congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply ⟨a,ha⟩)
  let u (a : ℕ) := rank a - B
  have proj {a : ℕ} (ha : a∈A) : (H*(u a/H))^2 ≤ 22*a := by
    have rk : rank a<A.card := by simp [rank,ha]
    have sq := rank_bound A G sub cap (rank a) rk
    rw [index ha] at sq
    exact (Nat.pow_le_pow_left (Nat.mul_div_le (u a) H) 2).trans sq
  let pack (p : ℕ × ℕ) := ((u p.1/H,u p.2/H),(u p.1%H,u p.2%H))
  let K := (A ×ˢ A).filter (fun p => p.1+p.2 ≤ 90112*t^2)
  let high := K.filter (fun p => B ≤ rank p.1 ∧ B ≤ rank p.2)
  let low := A.filter (fun a => rank a < B)
  have low_count : low.card ≤ B := by
    rw [← card_range B]
    apply card_le_card_of_injOn rank
    · intro a ha; exact mem_range.mpr (mem_filter.mp ha).2
    · intro a ha b hb eq
      exact (index (mem_filter.mp ha).1).symm.trans
        ((congrArg (atIndex A) eq).trans (index (mem_filter.mp hb).1))
  have count : high.card ≤ (cells ×ˢ ((range H) ×ˢ (range H))).card := by
    apply card_le_card_of_injOn pack
    · intro p hp
      have hpK : p∈K := (mem_filter.mp (show p∈high from hp)).1
      have detail : p∈A ×ˢ A ∧ p.1+p.2 ≤ 90112*t^2 := mem_filter.mp hpK
      obtain ⟨members,sum⟩ := detail
      obtain ⟨h1,h2⟩ := mem_product.mp members
      have a := proj h1
      have b := proj h2
      rw [mul_pow] at a b
      have both : H^2*((u p.1/H)^2+(u p.2/H)^2) ≤ H^2*64^2 := by
        dsimp [H] at a b ⊢
        nlinarith only [a,b,Nat.mul_le_mul_left 22 sum]
      have disk := Nat.le_of_mul_le_mul_left both (show 0<H^2 by positivity)
      have lt {u v : ℕ} (h : u^2+v^2 ≤ 64^2) : u < 65 := by
        exact Nat.lt_succ_of_le (le_of_pow_le_pow_left₀ two_ne_zero (by decide) ((Nat.le_add_right _ _).trans h))
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (lt disk),
        mem_range.mpr (lt (by rwa [Nat.add_comm]))⟩,disk⟩,mem_product.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ hH),mem_range.mpr (Nat.mod_lt _ hH)⟩⟩
    · intro p hp q hq eq
      change p∈high at hp
      change q∈high at hq
      have hpK : p∈K := (mem_filter.mp hp).1
      have hqK : q∈K := (mem_filter.mp hq).1
      have ip : p∈A ×ˢ A := (mem_filter.mp hpK).1
      have iq : q∈A ×ˢ A := (mem_filter.mp hqK).1
      have hp' := mem_product.mp ip
      have hq' := mem_product.mp iq
      have div1 := congrArg (fun u : (ℕ × ℕ) × (ℕ × ℕ) => u.1.1) eq
      have div2 := congrArg (fun u : (ℕ × ℕ) × (ℕ × ℕ) => u.1.2) eq
      have mod1 := congrArg (fun u : (ℕ × ℕ) × (ℕ × ℕ) => u.2.1) eq
      have mod2 := congrArg (fun u : (ℕ × ℕ) × (ℕ × ℕ) => u.2.2) eq
      dsimp [pack] at div1 div2 mod1 mod2
      have rec {a b : ℕ} (ha : a∈A) (hb : b∈A) (ar : B ≤ rank a) (br : B ≤ rank b)
          (div : u a/H=u b/H) (mod : u a%H=u b%H) : a=b := by
        have h := Nat.mod_add_div (u a) H
        rw [div,mod,Nat.mod_add_div] at h
        dsimp only [u] at h
        have eq : rank a=rank b := by omega
        exact (index ha).symm.trans ((congrArg (atIndex A) eq).trans (index hb))
      obtain ⟨ap,bp⟩ := (mem_filter.mp hp).2
      obtain ⟨aq,bq⟩ := (mem_filter.mp hq).2
      exact Prod.ext (rec hp'.1 hq'.1 ap aq div1 mod1) (rec hp'.2 hq'.2 bp bq div2 mod2)
  have cover : K ⊆ high ∪ (low ×ˢ A) ∪ (A ×ˢ low) := by
    intro p hp
    have ip : p∈A ×ˢ A := (mem_filter.mp (show p∈K from hp)).1
    have mem := mem_product.mp ip
    by_cases fst : B ≤ rank p.1
    · by_cases snd : B ≤ rank p.2
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,fst,snd⟩))
      · exact mem_union_right _ (mem_product.mpr ⟨mem.1,mem_filter.mpr ⟨mem.2,by omega⟩⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr
        ⟨mem.1,by omega⟩,mem.2⟩))
  have ub := (card_le_card cover).trans (card_union_le _ _)
  have ub' := card_union_le high (low ×ˢ A)
  simp only [card_product,card_range,cell_count] at count ub ub'
  change K.card ≤ 3278*(22*t)^2+2*B*A.card
  dsimp only [H] at count
  nlinarith only [ub,ub',count,Nat.mul_le_mul_right A.card low_count]

/-- Whenever a quadratic carry budget holds, discarding all but eleven copies
of each adjacent gap discards a positive fraction of the gaps. -/
private theorem many_discards (A G : Finset ℕ) (P N : ℕ)
    (long : 90112*(1000*(P+200))^2 ≤ N)
    (inside : ∀ x∈A, x ≤ N)
    (budget : 18*(N-4) ≤ ((A ×ˢ A).filter (fun p => p.1+p.2 ≤ N)).card+
      (P+199)*A.card+P+1)
    (sub : G ⊆ range (A.card-1))
    (cap : ∀ d, (G.filter (fun j => gap A j=d)).card ≤ 11) :
    A.card ≤ 128*(A.card-1-G.card) := by
  let t := Nat.sqrt (N/90112)
  let B := A.card-1-G.card
  have big : 1000*(P+200) ≤ t := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (by decide)).mpr
    (by simpa [Nat.mul_comm] using long))
  have lower : 90112*t^2 ≤ N := by
    have h := (Nat.le_div_iff_mul_le (by decide : 0<90112)).mp (Nat.sqrt_le' (N/90112))
    simpa [t,Nat.mul_comm] using h
  have upper : N ≤ 90112*(t+1)^2 := by
    have h := Nat.lt_succ_sqrt' (N/90112)
    change N/90112 < (t+1)^2 at h
    have := (Nat.div_lt_iff_lt_mul (by decide : 0<90112)).mp h
    omega
  have k : A.card ≤ 1408*(t+1)+B+1 := by
    by_cases ne : 0 < A.card
    · let j := A.card-1
      have hj : j < A.card := by dsimp [j]; omega
      have rank := rank_bound A G sub cap j hj
      have mem : atIndex A j ∈ A := by simp [atIndex,hj,orderEmbOfFin_mem]
      have pow : (j-B)^2 ≤ (1408*(t+1))^2 := by
        change (j-B)^2 ≤ 22*atIndex A j at rank
        nlinarith only [rank,Nat.mul_le_mul_left 22 ((inside _ mem).trans upper)]
      have rank' := le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) pow
      dsimp [j] at rank'
      omega
    · omega
  change A.card ≤ 128*B
  by_contra! fail
  have geo := triangle_upper A G (t+1) (Nat.succ_pos _) sub cap
  have grow : ((A ×ˢ A).filter (fun p => p.1+p.2 ≤ N)).card ≤
      ((A ×ˢ A).filter (fun p => p.1+p.2 ≤ 90112*(t+1)^2)).card := by
    apply card_le_card
    intro p hp
    obtain ⟨mem,le⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem,le.trans upper⟩
  change _ ≤ 3278*(22*(t+1))^2+2*B*A.card at geo
  have ksmall : A.card ≤ 1421*t := by omega
  have perr := Nat.mul_le_mul (show 1000*(P+199) ≤ t by omega) ksmall
  have loss := Nat.mul_le_mul (show 128*B ≤ 1421*t by omega) ksmall
  have finite : 18*N ≤ 3278*(22*(t+1))^2+2*B*A.card+(P+199)*A.card+P+73 := by omega
  have tpos : 200000≤t := by omega
  nlinarith only [finite,perr,loss,lower,big,Nat.mul_le_mul_right t tpos]

/-- Real digits of √2, for any specified starting point of a {0,2} tail.
Indices in G are retained adjacent gaps in the sorted positions of the twos.
At least one gap out of every 128 must be discarded asymptotically
if each gap value can be retained at most eleven times. -/
theorem sqrt_two_gap_excess (L : ℕ)
    (digits : ∀ n ≥ L, decimalDigit (Real.sqrt 2) n=0 ∨ decimalDigit (Real.sqrt 2) n=2) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, let A := prefixSet (twosAfter (Real.sqrt 2) L) N
      ∀ G ⊆ range (A.card-1), (∀ d, (G.filter (fun i => gap A i=d)).card ≤ 11) →
        A.card ≤ 128*(A.card-1-G.card) := by
  let P := decimalPrefix (Real.sqrt 2) L
  let e := twosAfter (Real.sqrt 2) L
  have hp : 0<P := Nat.floor_pos.mpr (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num : (1:ℝ)≤10)) (Real.one_le_sqrt.mpr (by norm_num)))
  have inf := arbitrarily_late_twos _ (Real.sqrt_nonneg _) irrational_sqrt_two L digits
  refine ⟨90112*(1000*(P+200))^2,fun N long G sub cap => ?_⟩
  apply many_discards _ G P N long _ _ sub cap
  · intro x hx
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)
  · have h4 : 4 ≤ N := by nlinarith only [long,Nat.zero_le P,sq_nonneg (P:ℤ)]
    have h := sparse_root_triangle_budget e P L (N-4) hp
      (bitValue_twosAfter _ (Real.sqrt_nonneg _) L digits) inf
    rw [Nat.sub_add_cancel h4] at h
    exact (Nat.le_add_right _ _).trans h

/-- A single gap size occurs at least twelve times between consecutive twos
in every sufficiently long prefix of the specified tail. -/
theorem sqrt_two_twelve (L : ℕ)
    (digits : ∀ n ≥ L, decimalDigit (Real.sqrt 2) n=0 ∨ decimalDigit (Real.sqrt 2) n=2) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, let A := prefixSet (twosAfter (Real.sqrt 2) L) N
      ∃ d>0, 12 ≤ ((range (A.card-1)).filter (fun i => gap A i=d)).card := by
  obtain ⟨N₀,excess⟩ := sqrt_two_gap_excess L digits
  obtain ⟨j,_,hit⟩ := arbitrarily_late_twos _ (Real.sqrt_nonneg _) irrational_sqrt_two L digits 0
  refine ⟨max N₀ j,fun N hN => ?_⟩
  let A := prefixSet (twosAfter (Real.sqrt 2) L) N
  have mem : j∈A := mem_filter.mpr ⟨mem_range.mpr (by omega),hit⟩
  have pos := card_pos.mpr ⟨j,mem⟩
  change ∃ d>0, 12 ≤ ((range (A.card-1)).filter (fun i => gap A i=d)).card
  by_contra! few
  have cap (d : ℕ) : ((range (A.card-1)).filter (fun i => gap A i=d)).card ≤ 11 := by
    by_cases hd : 0<d
    · exact Nat.le_of_lt_succ (few d hd)
    · have none : ((range (A.card-1)).filter (fun i => gap A i=d))=∅ := by
        apply Finset.eq_empty_of_forall_not_mem
        intro i hi
        obtain ⟨idx,eq⟩ := mem_filter.mp hi
        have bound := mem_range.mp idx
        have positive : 0<gap A i := Nat.sub_pos_of_lt (step A (by omega))
        omega
      simp [none]
  have bad := excess N (by omega) (range (A.card-1)) (Subset.refl _) cap
  change A.card ≤ 128*(A.card-1-(range (A.card-1)).card) at bad
  rw [card_range,Nat.sub_self,mul_zero] at bad
  omega

end
end DecimalBlocks.GapMultiplicity
