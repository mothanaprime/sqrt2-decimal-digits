import DecimalBlocks.ThirtyFourCarry

namespace DecimalBlocks.RepeatedDistances

open Finset
noncomputable section

/-- Pairs listed in increasing order, at a positive distance strictly below H. -/
def nearPairs (A : Finset ℕ) (H : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p => p.1 < p.2 ∧ p.2 < p.1+H

private theorem near_mono {A B : Finset ℕ} (sub : A ⊆ B) (H : ℕ) :
    nearPairs A H ⊆ nearPairs B H :=
  filter_subset_filter _ (product_subset_product sub sub)

private theorem inside_cell (A : Finset ℕ) (q H : ℕ) (hH : 0<H)
    (one : ∀ a ∈ A, a/H=q) :
    A.card^2 = A.card + 2*(nearPairs A H).card := by
  classical
  let P := nearPairs A H
  have cover : A ×ˢ A = A.diag ∪ (P ∪ P.image Prod.swap) := by
    ext ⟨a,b⟩
    have close (u v : ℕ) (hu : u ∈ A) (hv : v ∈ A) : v < u+H := by
      have up := (Nat.div_lt_iff_lt_mul hH).mp (show v/H < q+1 by rw [one v hv]; omega)
      have lo := (Nat.le_div_iff_mul_le hH).mp (show q ≤ u/H by rw [one u hu])
      rw [Nat.add_mul] at up
      omega
    have rev : (a,b) ∈ P.image Prod.swap ↔ (b,a) ∈ P := by
      constructor
      · rintro h
        obtain ⟨p,hp,eq⟩ := mem_image.mp h
        have e : p=(b,a) := by simpa using congrArg Prod.swap eq
        exact e ▸ hp
      · intro h
        exact mem_image.mpr ⟨(b,a),h,rfl⟩
    rw [mem_product,mem_union,mem_union,rev,mem_diag]
    constructor
    · rintro ⟨ha,hb⟩
      rcases lt_trichotomy a b with lt|eq|gt
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,lt,close a b ha hb⟩))
      · exact Or.inl ⟨ha,eq⟩
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,gt,close b a hb ha⟩))
    · rintro (⟨ha,eq⟩|h|h)
      · change a=b at eq
        exact ⟨ha,eq ▸ ha⟩
      · exact mem_product.mp (mem_filter.mp h).1
      · exact (mem_product.mp (mem_filter.mp h).1).symm
  have dj : Disjoint P (P.image Prod.swap) := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ h h'
    obtain ⟨⟨u,v⟩,hv,he⟩ := mem_image.mp h'
    simp at he
    have ab := (mem_filter.mp h).2.1
    have uv := (mem_filter.mp hv).2.1
    dsimp at ab uv
    omega
  have dd : Disjoint A.diag (P ∪ P.image Prod.swap) := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ h h'
    have eq : a=b := (mem_diag.mp h).2
    subst b
    rcases mem_union.mp h' with h|h
    · exact (lt_irrefl a) (mem_filter.mp h).2.1
    · obtain ⟨⟨u,v⟩,hu,he⟩ := mem_image.mp h
      simp at he
      have uv := (mem_filter.mp hu).2.1
      dsimp at uv
      omega
  have count := congrArg card cover
  simp only [card_product,card_union_of_disjoint dd,card_union_of_disjoint dj,
    diag_card,card_image_of_injective _ Prod.swap_injective] at count
  simpa [pow_two,two_mul,Nat.add_assoc] using count

/-- Count close pairs of a prescribed batch of marks by putting it into cells
of length H and applying the finite Cauchy–Schwarz inequality. -/
private theorem batch_pairs (A : Finset ℕ) (H B : ℕ) (hH : 0<H)
    (short : ∀ a ∈ A, a < B*H) :
    A.card^2 ≤ B * (A.card + 2*(nearPairs A H).card) := by
  classical
  let cell := fun b : ℕ => A.filter (fun a => a/H=b)
  have mass : ∑ b ∈ range B, (cell b).card = A.card :=
    (card_eq_sum_card_fiberwise (f:=fun a : ℕ => a/H) (t:=range B)
      (fun a ha => mem_range.mpr ((Nat.div_lt_iff_lt_mul hH).mpr (short a ha)))).symm
  have pairs : ∑ b ∈ range B, (nearPairs (cell b) H).card ≤ (nearPairs A H).card := by
    have fiber (b : ℕ) :
        nearPairs (cell b) H ⊆ (nearPairs A H).filter (fun p => p.1/H=b) := by
      intro p hp
      exact mem_filter.mpr ⟨near_mono (filter_subset _ _) _ hp,
        (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).1).2⟩
    refine (sum_le_sum (fun b _ => card_le_card (fiber b))).trans ?_
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have cs := sum_mul_sq_le_sq_mul_sq (R:=ℕ) (range B) (fun _ => 1) (fun b => (cell b).card)
  simp only [one_mul, one_pow, sum_const,card_range,smul_eq_mul,mul_one,mass] at cs
  apply cs.trans
  apply Nat.mul_le_mul_left
  calc ∑ b ∈ range B, (cell b).card^2 =
      ∑ b ∈ range B, ((cell b).card + 2*(nearPairs (cell b) H).card) :=
        sum_congr rfl (fun b _ => inside_cell _ b H hH (fun a ha => (mem_filter.mp ha).2))
    _ ≤ _ := by rw [sum_add_distrib,←mul_sum,mass]; omega

private theorem near_union (U V : Finset ℕ) (dj : Disjoint U V) (H : ℕ) :
    (nearPairs U H).card + (nearPairs V H).card ≤ (nearPairs (U∪V) H).card := by
  have sep : Disjoint (nearPairs U H) (nearPairs V H) := by
    apply disjoint_left.mpr
    intro p hu hv
    exact disjoint_left.mp dj (mem_product.mp (mem_filter.mp hu).1).1
      (mem_product.mp (mem_filter.mp hv).1).1
  rw [←card_union_of_disjoint sep]
  exact card_le_card (union_subset (near_mono subset_union_left _) (near_mono subset_union_right _))

/-- If a set has enough marks in each of s+1 prefixes, the small differences
have at least (s+1)4^s representations altogether. -/
theorem multiscale (A : Finset ℕ) (s : ℕ)
    (dense : ∀ j ≤ s, 4*2^(s+j) ≤ (A.filter (fun a => a < 4^j*4^s)).card) :
    (s+1)*4^s ≤ (nearPairs A (4^s)).card := by
  let H := 4^s
  let M := fun j : ℕ => 2*2^(s+j)
  have levels (k : ℕ) (hk : k≤s+1) : ∃ U ⊆ A, U.card ≤ M k ∧
      k*H ≤ (nearPairs U H).card := by
    induction k with
    | zero => exact ⟨∅,empty_subset _,Nat.zero_le _,by simp⟩
    | succ k ih =>
      obtain ⟨U,hU,hu,old⟩ := ih (by omega)
      let F := A.filter (fun a => a < 4^k*H)
      have den : 2*M k ≤ F.card := by
        simpa [F,M,H,←Nat.mul_assoc] using dense k (by omega)
      have avail := le_card_sdiff U F
      obtain ⟨V,sub,cardV⟩ := exists_subset_card_eq (show M k ≤ (F \ U).card by omega)
      have hV : V ⊆ A := fun a ha => (mem_filter.mp (mem_sdiff.mp (sub ha)).1).1
      have dis : Disjoint U V := disjoint_left.mpr (fun _ ha hv => (mem_sdiff.mp (sub hv)).2 ha)
      have bound := batch_pairs V H (4^k) (by dsimp [H]; positivity) (fun a ha =>
        (mem_filter.mp (mem_sdiff.mp (sub ha)).1).2)
      rw [cardV] at bound
      have fact : (M k)^2=4^k*(4*H) := by
        dsimp [M,H]
        rw [mul_pow,pow_add,mul_pow,←pow_mul',←pow_mul',pow_mul,pow_mul]
        norm_num
        ring
      have pos : 0<4^k := by positivity
      rw [fact] at bound
      have small : M k ≤ 2*H := by
        dsimp [M,H]
        rw [pow_add,show (4:ℕ)=2*2 by decide,mul_pow]
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (show k≤s by omega)))
      have newcount := Nat.le_of_mul_le_mul_left bound pos
      have both := near_union U V dis H
      refine ⟨U∪V,union_subset hU hV,?_,?_⟩
      · rw [card_union_of_disjoint dis,cardV]
        have next : M (k+1) = 2*M k := by dsimp [M]; rw [←Nat.add_assoc,pow_succ]; ring
        omega
      · rw [Nat.succ_mul]
        omega
  obtain ⟨U,sub,_,mass⟩ := levels (s+1) le_rfl
  exact mass.trans (card_le_card (near_mono sub H))

/-- A positive distance has many distinct starting positions in A. -/
theorem frequent_distance (A : Finset ℕ) (s : ℕ)
    (dense : ∀ j ≤ s, 4*2^(s+j) ≤ (A.filter (fun a => a < 4^j*4^s)).card) :
    ∃ d, 0<d ∧ d<4^s ∧ s+1 ≤ (A.filter (fun a => a+d ∈ A)).card := by
  classical
  by_contra! fail
  let P := nearPairs A (4^s)
  let diff := fun p : ℕ × ℕ => p.2-p.1
  have cardP := card_eq_sum_card_fiberwise (s:=P) (t:=range (4^s)) (f:=diff) (by
    intro p hp
    have ord := (mem_filter.mp hp).2
    apply mem_range.mpr
    dsimp [diff]
    omega)
  have fiber (d : ℕ) (hd : d∈range (4^s)) : (P.filter (fun p => diff p=d)).card ≤ s := by
    by_cases hz : d=0
    · have empty : P.filter (fun p => diff p=d)=∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro p hp
        obtain ⟨hP,eq⟩ := mem_filter.mp hp
        have := (mem_filter.mp hP).2.1
        dsimp [diff] at eq
        omega
      simp [empty]
    · apply (Nat.le_of_lt_succ (fail d (by omega) (mem_range.mp hd))).trans'
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨a,b⟩ hp
        obtain ⟨hP,eq⟩ := mem_filter.mp hp
        obtain ⟨both,lt,_⟩ := mem_filter.mp hP
        obtain ⟨ha,hb⟩ := mem_product.mp both
        dsimp [diff] at eq lt ⊢
        exact mem_filter.mpr ⟨ha,by rwa [show a+d=b by omega]⟩
      · rintro ⟨a,b⟩ h ⟨c,e⟩ h' eq
        have one := (mem_filter.mp h).2
        have two := (mem_filter.mp h').2
        have lt := (mem_filter.mp (mem_filter.mp h).1).2.1
        have lt' := (mem_filter.mp (mem_filter.mp h').1).2.1
        dsimp [diff] at one two eq lt lt'
        congr 1; omega
  have cap := sum_le_sum (s:=range (4^s)) (fun d hd => fiber d hd)
  rw [←cardP] at cap
  simp at cap
  have large := multiscale A s dense
  change (nearPairs A (4^s)).card ≤ _ at cap
  rw [Nat.mul_comm (4^s) s] at cap
  rw [Nat.succ_mul] at large
  have pos : 0<4^s := by positivity
  omega

/-- A finite initial segment costs at most its length in the prefix count. -/
private theorem trim_prefix (x : ℝ) (L T n : ℕ) :
    ((range (n+4)).filter (fun j => decimalDigit x (L+j)=2)).card ≤
    ((range n).filter (fun j => T≤j ∧ decimalDigit x (L+j)=2)).card + T+4 := by
  let A := (range n).filter (fun j => T≤j ∧ decimalDigit x (L+j)=2)
  have incl : ((range (n+4)).filter (fun j => decimalDigit x (L+j)=2)) ⊆
      (A ∪ range T) ∪ Ico n (n+4) := by
    intro j hj
    obtain ⟨inr,two⟩ := mem_filter.mp hj
    have bound := mem_range.mp inr
    by_cases late : n≤j
    · exact mem_union_right _ (mem_Ico.mpr ⟨late,bound⟩)
    by_cases early : j<T
    · exact mem_union_left _ (mem_union_right _ (mem_range.mpr early))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_range.mpr (by omega),by omega,two⟩))
  have upper := (card_le_card incl).trans (card_union_le _ _)
  have first := card_union_le A (range T)
  simp only [card_range,Nat.card_Ico] at upper first
  change _ ≤ A.card+T+4
  omega

/-- On every sufficiently large dyadic scale, many distinct pairs of actual
twos share a short distance. The cutoff T may discard any finite prefix. -/
theorem sqrt_two_repeated_distance (L : ℕ)
    (digits : ∀ n ≥ L, decimalDigit (Real.sqrt 2) n=0 ∨ decimalDigit (Real.sqrt 2) n=2) :
    ∀ T : ℕ, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      let H : ℕ := 4 ^ s;
      let A := (range (H*H)).filter (fun i => T ≤ i ∧ decimalDigit (Real.sqrt 2) (L+i)=2);
      ∃ d, 0<d ∧ d<H ∧ s+1 ≤ (A.filter (fun i => i+d ∈ A)).card := by
  intro T
  let C := T+4+decimalPrefix (Real.sqrt 2) L+199
  obtain ⟨s₀,start⟩ := pow_unbounded_of_one_lt (10*C) (by decide : 1<(2:ℕ))
  refine ⟨s₀,fun s hs => ?_⟩
  dsimp only
  apply frequent_distance
  intro j hj
  let n := 4^j*4^s
  let w := 2^(s+j)
  have scale : w^2=n := by
    dsimp [w,n]
    rw [pow_add,mul_pow,←pow_mul',←pow_mul',pow_mul,pow_mul]
    norm_num
    ring
  have large : 10*C ≤ w := start.le.trans
    (Nat.pow_le_pow_right (by decide) (show s₀≤s+j by omega))
  let B := (range n).filter (fun i => T ≤ i ∧ decimalDigit (Real.sqrt 2) (L+i)=2)
  have trim := trim_prefix (Real.sqrt 2) L T n
  have bound := ThirtyFour.sqrt_two_twos_count_at L digits n
  have sq := (Real.sqrt_le_iff.mp bound).2
  have sqN : 18*n ≤
      (((range (n+4)).filter (fun i => decimalDigit (Real.sqrt 2) (L+i)=2)).card
       + decimalPrefix (Real.sqrt 2) L +199)^2 := by exact_mod_cast sq
  have total : 18*n ≤ (B.card+C)^2 := by
    apply sqN.trans
    apply Nat.pow_le_pow_left
    dsimp only [B,C]
    omega
  have enough : 4*w ≤ B.card := by
    by_contra! small
    have weak : 10*(B.card+C) < 41*w := by omega
    have ss := Nat.pow_lt_pow_left weak (by decide : 2≠0)
    rw [mul_pow,mul_pow] at ss
    rw [←scale] at total
    nlinarith only [ss,total]
  have outer : n ≤ 4^s*4^s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
  exact enough.trans (card_le_card (fun i hi =>
    let z := mem_filter.mp hi
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp z.1).trans_le outer),z.2⟩,
      mem_range.mp z.1⟩))


end
end DecimalBlocks.RepeatedDistances
