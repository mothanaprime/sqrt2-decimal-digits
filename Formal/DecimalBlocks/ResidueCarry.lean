import DecimalBlocks.ThirtyFourCarry

namespace DecimalBlocks.SparseCarry
open Finset
noncomputable section

private theorem group_sums (f : ℕ → ℕ) (q K : ℕ) :
    (∑ j ∈ range K, ∑ i ∈ range q, f (j*q+i)) = ∑ i ∈ range (K*q), f i := by
  induction K with
  | zero => simp
  | succ K hk => rw [sum_range_succ,hk,Nat.succ_mul,sum_range_add]

private theorem fiber_budget (U : Finset (ℕ × ℕ)) (s L : ℕ) :
    (∑ n ∈ range L, (U.filter (fun p => p.1+p.2=s+n+1)).card) ≤ U.card := by
  let I := (range L).image (fun n => s+n+1)
  have inj : Function.Injective (fun n : ℕ => s+n+1) := by intro x y h; dsimp at h; omega
  have shift := Finset.sum_image (s:=range L) (g:=fun n : ℕ => s+n+1)
    (f:=fun z : ℕ => (U.filter (fun p => p.1+p.2=z)).card) (fun _ _ _ _ h => inj h)
  have count := sum_card_fiberwise_eq_card_filter U I (fun p => p.1+p.2)
  rw [←shift]
  exact count.trans_le (card_filter_le _ _)

private theorem marker_sum (A : Finset ℕ) (f : ℕ → ℕ) (K : ℕ) (inj : Function.Injective f) :
    (∑ i ∈ range K, (if f i ∈ A then 1 else 0)) ≤ A.card := by
  rw [Finset.sum_boole]
  exact card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) inj.injOn

private theorem group_step (C c : ℕ → ℕ) (s q : ℕ)
    (rec : ∀ i<q, 10*C (s+i) = C (s+i+1)+c (s+i)) :
    10^q*C s = C (s+q) + ∑ i ∈ range q, 10^(q-1-i)*c (s+i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have prev := ih (fun i hi => rec i (by omega))
    have last := rec q (by omega)
    have shift : (∑ i ∈ range q, 10^(q+1-1-i)*c (s+i)) =
        10*(∑ i ∈ range q, 10^(q-1-i)*c (s+i)) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show q+1-1-i = q-1-i+1 by omega,pow_succ']
      ring
    rw [sum_range_succ,shift,pow_succ']
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul]
    rw [Nat.mul_assoc,prev,Nat.mul_add,last,show s+ (q+1)=s+q+1 by omega]
    omega

/-- Integer carries averaged on one residue class, with the exact block
weights. Varying s gives all rotations of the same weight vector. -/
theorem weighted_root_budget (e : ℕ → Bool) (P t q s K : ℕ) (hP : 0<P)
    (hq : 0<q) (s3 : 3≤s) (root : 2*bitValue e+P = 10^t*Real.sqrt 2)
    (inf : ∀ M : ℕ, ∃ j ≥ M, e j=true) :
    let A := prefixSet e (s+K*q)
    2*(10^q-1)*K ≤ (∑ j ∈ range K, ∑ i ∈ range q,
      10^(q-1-i)*coeff A P (s+(j*q+i)+1)) +
      (2*(10^q-1)+1)*A.card+P+1 := by
  classical
  let A := prefixSet e (s+K*q)
  let M := K*q
  let Q := 10^q
  let c := fun n : ℕ => coeff A P (s+n+1)
  have hQ : 0<Q := by dsimp [Q]; positivity
  obtain ⟨C,pos,step,realize⟩ := real_carries e P t hP root inf
  let D := fun n : ℕ => C (s+n-2)
  have rec (n : ℕ) (hn : n<M) : 10*D n = D (n+1)+c n := by
    have H := step (s+n-2)
    dsimp [D,c]
    rw [show s+n-2+3=s+n+1 by omega,show s+n-2+1=s+(n+1)-2 by omega] at H
    rwa [prefix_agree e P (s+n+1) (s+K*q) (by change n<K*q at hn; omega)]
  let mark : ℕ → ℕ := fun j : ℕ => if s+j*q ∈ exceptional A then 1 else 0
  have marks : (∑ j ∈ range K, mark j) ≤ 2*A.card :=
    (marker_sum (exceptional A) (fun j => s+j*q) K (by
      intro x y eq
      exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel eq))).trans (card_exceptional A)
  have bottom (j : ℕ) (hj : j<K) : 2 ≤ D (j*q)+mark j := by
    have cp := pos (s+j*q-2)
    change 2 ≤ C (s+j*q-2)+(if s+j*q ∈ exceptional A then 1 else 0)
    split
    · omega
    next hm =>
      have ev := even_coeff A P (s+j*q) hm
      have jq := Nat.mul_le_mul_right q hj.le
      rw [prefix_agree e P (s+j*q) (s+K*q) (by omega)] at ev
      have H := step (s+j*q-3)
      rw [show s+j*q-3+3=s+j*q by omega,show s+j*q-3+1=s+j*q-2 by omega] at H
      omega
  have grouped (j : ℕ) (hj : j<K) :
      Q*D (j*q) = D ((j+1)*q) + ∑ i ∈ range q, 10^(q-1-i)*c (j*q+i) := by
    rw [Nat.succ_mul]
    exact group_step D c (j*q) q (fun i hi => rec (j*q+i) (by
      have cap := Nat.mul_le_mul_right q (show j+1≤K by omega)
      dsimp [M]; rw [Nat.succ_mul] at cap; omega))
  have summed := sum_congr rfl (fun j hj => grouped j (mem_range.mp hj))
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at summed
  have tel := Finset.sum_range_succ' (fun j => D (j*q)) K
  rw [Finset.sum_range_succ] at tel
  have bot := sum_le_sum (s:=range K) (fun j hj => bottom j (mem_range.mp hj))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range] at bot
  simp only [nsmul_eq_mul] at bot
  have cap := carry_upper e P (s+M-2)
  rw [←realize (s+M-2),show s+M-2+2=s+M by omega] at cap
  have endcap : D M ≤ A.card+P+1 := by exact_mod_cast cap
  have lower := Nat.mul_le_mul_left (Q-1) (bot.trans (Nat.add_le_add_left marks _))
  have id : Q*(∑ j ∈ range K, D (j*q)) =
      (Q-1)*(∑ j ∈ range K, D (j*q)) + ∑ j ∈ range K, D (j*q) := by
    nth_rw 1 [show Q=Q-1+1 by omega]
    ring
  change D (K*q) ≤ _ at endcap
  change 2*(Q-1)*K ≤ (∑ j ∈ range K, ∑ i ∈ range q, 10^(q-1-i)*c (j*q+i))+
    (2*(Q-1)+1)*A.card+P+1
  nlinarith only [lower,summed,tel,id,endcap,Nat.zero_le (D (0*q))]

/-- Every interval of coefficient positions requires its own supply of
ordered position pairs. The error only depends on the prefix up to its end. -/
theorem local_pair_budget (e : ℕ → Bool) (P t s K : ℕ) (hP : 0<P) (s3 : 3≤s)
    (root : 2*bitValue e+P = 10^t*Real.sqrt 2)
    (inf : ∀ M : ℕ, ∃ j ≥ M, e j=true) :
    let A := prefixSet e (s+K)
    18*K ≤ (∑ j ∈ range K, (pairs A (s+j+1)).card) +
      (P+19)*A.card+P+1 := by
  classical
  let A := prefixSet e (s+K)
  have bound := weighted_root_budget e P t 1 s K hP (by decide) s3 root inf
  simp only [mul_one,Finset.sum_range_one,one_mul,Nat.add_zero,Nat.sub_self,
    Nat.zero_sub,pow_zero] at bound
  change 18*K ≤ (∑ j ∈ range K, coeff A P (s+j+1))+19*A.card+P+1 at bound
  have cap := marker_sum A (fun j => s+j+1) K (by intro x y eq; dsimp at eq; omega)
  have eq (j : ℕ) : coeff A P (s+j+1) =
      (pairs A (s+j+1)).card + P*(if s+j+1∈A then 1 else 0) := by
    dsimp [coeff]; split <;> simp
  simp_rw [eq] at bound
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at bound
  have marks := Nat.mul_le_mul_left P cap
  change 18*K ≤ (∑ j ∈ range K, (pairs A (s+j+1)).card) + (P+19)*A.card+P+1
  nlinarith only [bound,marks]

/-- The scalar end of the first Fourier derivative estimate. D is the
limiting scaled count, and its squared excess over 18 is the extra mass. -/
theorem mass_of_fourier_estimate (D δ : ℝ) (hD : 0≤D) (hd : 0≤δ)
    (mass : D^2=18+δ) (test : 18 ≤ 2*Real.pi*(D*Real.sqrt δ+δ)) :
    Real.sqrt (18+18/(4*Real.pi*(Real.pi+1))) ≤ D := by
  let l : ℝ := 9/Real.pi
  have hp := Real.pi_pos
  have h : l ≤ D*Real.sqrt δ+δ := by
    dsimp [l]
    apply (div_le_iff₀ hp).mpr
    linarith only [test]
  have hinv : 0 ≤ l := by dsimp [l]; positivity
  have hlsq : l^2 ≤ (18+2*l)*δ := by
    by_cases small : δ ≤ l
    · have b : l-δ ≤ D*Real.sqrt δ := by linarith only [h]
      have sq := pow_le_pow_left₀ (sub_nonneg.mpr small) b 2
      rw [mul_pow,Real.sq_sqrt hd,mass] at sq
      nlinarith only [sq]
    · nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge small) hinv,hd,
        mul_nonneg hinv hd]
  have pos : 0 < 18+2*l := by positivity
  have clean := (div_le_iff₀ pos).mpr (by simpa [mul_comm] using hlsq)
  have eq : l^2/(18+2*l) = 18/(4*Real.pi*(Real.pi+1)) := by
    dsimp [l]
    field_simp
    ring
  rw [eq] at clean
  exact (Real.sqrt_le_iff).mpr ⟨hD,by linarith only [clean,mass]⟩

/-- A parity imbalance increases the number of required nonzero digits.
The mixed-parity pairs are counted without replacing their first factor by |A|. -/
theorem parity_root_budget (e : ℕ → Bool) (P t K : ℕ) (hP : 0<P)
    (root : 2*bitValue e+P=10^t*Real.sqrt 2)
    (inf : ∀ M : ℕ, ∃ j ≥ M, e j=true) :
    let A := prefixSet e (4+K*2)
    let E := (A.filter (fun x => x%2=0)).card
    let O := (A.filter (fun x => x%2=1)).card
    198*K ≤ A.card^2 + 18*E*O + (10*P+199)*A.card+P+1 := by
  classical
  let A := prefixSet e (4+K*2)
  let E := A.filter (fun x => x%2=0)
  let O := A.filter (fun x => x%2=1)
  let U := (E ×ˢ O) ∪ (O ×ˢ E)
  let p := fun n : ℕ => (pairs A (4+n+1)).card
  let u := fun n : ℕ => (U.filter (fun v => v.1+v.2=4+n+1)).card
  let d := fun n : ℕ => if 4+n+1∈A then 1 else 0
  let f := fun n : ℕ => p n + 9*u n + 10*P*d n
  have cap_p : (∑ n ∈ range (K*2), p n) ≤ A.card^2 := by
    simpa [p,pairs,pow_two] using fiber_budget (A ×ˢ A) 4 (K*2)
  have cap_u : (∑ n ∈ range (K*2), u n) ≤ 2*(E.card*O.card) := by
    have cap := (fiber_budget U 4 (K*2)).trans (card_union_le (E ×ˢ O) (O ×ˢ E))
    simpa [u,card_product,two_mul,Nat.mul_comm] using cap
  have cap_d : (∑ n ∈ range (K*2), d n) ≤ A.card :=
    marker_sum A (fun n => 4+n+1) _ (by intro x y eq; dsimp at eq; omega)
  have cap : (∑ n ∈ range (K*2), f n) ≤ A.card^2+18*(E.card*O.card)+10*P*A.card := by
    simp only [f,Finset.sum_add_distrib,←Finset.mul_sum]
    have := Nat.mul_le_mul_left (10*P) cap_d
    omega
  have price (j i : ℕ) (hi : i<2) :
      10^(2-1-i)*coeff A P (4+(j*2+i)+1) ≤ f (j*2+i) := by
    let n := j*2+i
    have form : coeff A P (4+n+1)=p n+P*d n := by
      dsimp [coeff,p,d]; split <;> simp
    change 10^(2-1-i)*coeff A P (4+n+1) ≤ f n
    rw [form]
    dsimp only [f]
    by_cases iz : i=0
    · have sub : p n ≤ u n := by
        apply card_le_card
        intro v hv
        obtain ⟨hm,eq⟩ := mem_filter.mp (show v ∈ pairs A (4+n+1) from hv)
        obtain ⟨l,r⟩ := mem_product.mp hm
        apply mem_filter.mpr
        refine ⟨?_,eq⟩
        have odd : (v.1+v.2)%2=1 := by rw [eq]; dsimp only [n]; rw [iz]; omega
        by_cases hz : v.1%2=0
        · exact mem_union_left _ (mem_product.mpr
            ⟨mem_filter.mpr ⟨l,hz⟩,mem_filter.mpr ⟨r,by omega⟩⟩)
        · exact mem_union_right _ (mem_product.mpr
            ⟨mem_filter.mpr ⟨l,by omega⟩,mem_filter.mpr ⟨r,by omega⟩⟩)
      rw [iz]; norm_num
      rw [Nat.mul_assoc]
      omega
    · have io : i=1 := by omega
      rw [io]; norm_num
      rw [Nat.mul_assoc]
      omega
  have lower := weighted_root_budget e P t 2 4 K hP (by decide) (by decide) root inf
  have prices := sum_le_sum (s:=range K) (fun j _ => sum_le_sum (s:=range 2)
    (fun i hi => price j i (mem_range.mp hi)))
  rw [group_sums] at prices
  change 198*K ≤ (∑ j ∈ range K, ∑ i ∈ range 2,
    10^(2-1-i)*coeff A P (4+(j*2+i)+1))+199*A.card+P+1 at lower
  change 198*K ≤ A.card^2+18*E.card*O.card+(10*P+199)*A.card+P+1
  nlinarith only [cap,prices,lower]

/-- Price of placing almost all digits 2 in one residue class. Positions are
numbered from 1 in the tail, and the bound accounts for every off-class digit. -/
theorem residue_root_budget (e : ℕ → Bool) (P t q h K : ℕ) (hP : 0<P) (hq : 0<q)
    (root : 2*bitValue e+P = 10^t*Real.sqrt 2)
    (inf : ∀ M : ℕ, ∃ j ≥ M, e j=true) :
    let s := 3*q+2*h
    let A := prefixSet e (s+K*q)
    let b := (A.filter (fun n => n%q≠h%q)).card
    2*(10^q-1)*K ≤ A.card^2+2*(10^(q-1)-1)*A.card*b+
      (10^(q-1)*P+2*(10^q-1)+1)*A.card+P+1 := by
  classical
  let s := 3*q+2*h
  let A := prefixSet e (s+K*q)
  let B := A.filter (fun n => n%q≠h%q)
  let U := (B ×ˢ A) ∪ (A ×ˢ B)
  let T := 10^(q-1)
  let Q := 10^q
  let M := K*q
  let p := fun n : ℕ => (pairs A (s+n+1)).card
  let u := fun n : ℕ => (U.filter (fun v => v.1+v.2=s+n+1)).card
  let d := fun n : ℕ => if s+n+1∈A then 1 else 0
  let f := fun n : ℕ => p n + (T-1)*u n + T*P*d n
  have ht : 0<T := by dsimp [T]; positivity
  have hQ : 0<Q := by dsimp [Q]; positivity
  have s3 : 3≤s := by dsimp [s]; omega
  have sum_p : (∑ n ∈ range M, p n) ≤ A.card^2 := by
    simpa [p,pairs,pow_two] using fiber_budget (A ×ˢ A) s M
  have sum_u : (∑ n ∈ range M, u n) ≤ 2*A.card*B.card := by
    have cap := (fiber_budget U s M).trans (card_union_le (B ×ˢ A) (A ×ˢ B))
    simpa [u,card_product,Nat.mul_comm,Nat.mul_left_comm,two_mul,Nat.add_mul] using cap
  have sum_d : (∑ n ∈ range M, d n) ≤ A.card :=
    marker_sum A (fun n => s+n+1) M (by intro x y eq; dsimp at eq; omega)
  have sum_f : (∑ n ∈ range M, f n) ≤
      A.card^2+(T-1)*(2*A.card*B.card)+T*P*A.card := by
    simp only [f,Finset.sum_add_distrib,←Finset.mul_sum]
    exact Nat.add_le_add (Nat.add_le_add sum_p (Nat.mul_le_mul_left _ sum_u))
      (Nat.mul_le_mul_left _ sum_d)
  let c := fun n : ℕ => coeff A P (s+n+1)
  have price (j i : ℕ) (hi : i<q) : 10^(q-1-i)*c (j*q+i) ≤ f (j*q+i) := by
    let n := j*q+i
    let w := 10^(q-1-i)
    have wT : w ≤ T := Nat.pow_le_pow_right (by decide) (by omega)
    have coeff_eq : c n = p n+P*d n := by
      dsimp [c,p,d,coeff]; split <;> simp
    change w*c n ≤ f n
    rw [coeff_eq,Nat.mul_add]
    dsimp only [f]
    apply Nat.add_le_add _ (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (P*d n) wT)
    by_cases last : i+1=q
    · have hw : w=1 := by dsimp [w]; rw [show q-1-i=0 by omega,pow_zero]
      simp [hw]
    · have off : (s+n+1)%q ≠ (h+h)%q := by
        change (3*q+2*h+(j*q+i)+1)%q ≠ _
        have rep : 3*q+2*h+(j*q+i)+1=(3+j)*q+(h+h+(i+1)) := by ring
        rw [rep,Nat.mul_comm (3+j) q,Nat.mul_add_mod]
        intro eq
        have cong : h+h+(i+1) ≡ h+h+0 [MOD q] := by simpa using eq
        have z := cong.add_left_cancel' (h+h)
        have z' : (i+1)%q = 0 := by simpa [Nat.ModEq] using z
        rw [Nat.mod_eq_of_lt (by omega)] at z'
        omega
      have pu : p n ≤ u n := by
        apply card_le_card
        intro v hv
        obtain ⟨hv,eq⟩ := mem_filter.mp (show v∈pairs A (s+n+1) from hv)
        obtain ⟨v1,v2⟩ := mem_product.mp hv
        apply mem_filter.mpr
        refine ⟨?_,eq⟩
        by_cases h1 : v.1%q=h%q
        · have h2 : v.2%q≠h%q := by
            intro both
            apply off
            rw [←eq,Nat.add_mod,h1,both,←Nat.add_mod]
          exact mem_union_right _ (mem_product.mpr ⟨v1,mem_filter.mpr ⟨v2,h2⟩⟩)
        · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨v1,h1⟩,v2⟩)
      have le := Nat.mul_le_mul_left (T-1) pu
      have id : T*p n=p n+(T-1)*p n := by
        nth_rw 1 [show T=T-1+1 by omega]
        ring
      exact (Nat.mul_le_mul_right _ wT).trans (id ▸ Nat.add_le_add_left le _)
  have lower := weighted_root_budget e P t q s K hP hq s3 root inf
  change 2*(Q-1)*K ≤ (∑ j ∈ range K, ∑ i ∈ range q, 10^(q-1-i)*c (j*q+i))+
    (2*(Q-1)+1)*A.card+P+1 at lower
  have cost := Finset.sum_le_sum (s:=range K) (fun j _ => Finset.sum_le_sum
    (s:=range q) (fun i hi => price j i (mem_range.mp hi)))
  rw [group_sums] at cost
  change 2*(Q-1)*K ≤ A.card^2+2*(T-1)*A.card*B.card+(T*P+2*(Q-1)+1)*A.card+P+1
  change (∑ n ∈ range (K*q), f n) ≤ _ at sum_f
  nlinarith only [lower,cost,sum_f]

private theorem sqrt_two_tail_data (L : ℕ)
    (digits : ∀ n ≥ L, decimalDigit (Real.sqrt 2) n=0 ∨ decimalDigit (Real.sqrt 2) n=2) :
    0 < decimalPrefix (Real.sqrt 2) L ∧
    (2*bitValue (ThirtyFour.twosAfter (Real.sqrt 2) L)+(decimalPrefix (Real.sqrt 2) L:ℝ) =
      10^L*Real.sqrt 2) ∧ (∀ K : ℕ, ∃ j≥K, ThirtyFour.twosAfter (Real.sqrt 2) L j=true) := by
  have hp : 0 < decimalPrefix (Real.sqrt 2) L := by
    apply Nat.floor_pos.mpr
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ)≤10))
      (Real.one_le_sqrt.mpr (by norm_num))
  refine ⟨hp,ThirtyFour.bitValue_twosAfter _ (Real.sqrt_nonneg _) L digits,?_⟩
  intro K
  by_contra! fail
  apply not_irrational_of_eventuallyConstant_decimalDigit (Real.sqrt_nonneg _) _ irrational_sqrt_two
  refine ⟨L+K,0,fun n hn => ?_⟩
  rcases digits n (by omega) with z|two
  · exact z
  · have h := fail (n-L+1) (by omega)
    simp [ThirtyFour.twosAfter,show L+(n-L)=n by omega,two] at h

/-- Direct specialization to the digit positions of √2; their one-based indices
begin just after the finite, unrestricted decimal prefix of length L. -/
theorem sqrt_two_residue_budget (L q h K : ℕ) (hq : 0<q)
    (digits : ∀ n ≥ L, decimalDigit (Real.sqrt 2) n=0 ∨ decimalDigit (Real.sqrt 2) n=2) :
    let s := 3*q+2*h
    let A := prefixSet (ThirtyFour.twosAfter (Real.sqrt 2) L) (s+K*q)
    let P := decimalPrefix (Real.sqrt 2) L
    let b := (A.filter (fun n => n%q≠h%q)).card
    2*(10^q-1)*K ≤ A.card^2+2*(10^(q-1)-1)*A.card*b+
      (10^(q-1)*P+2*(10^q-1)+1)*A.card+P+1 := by
  obtain ⟨hp,root,inf⟩ := sqrt_two_tail_data L digits
  exact residue_root_budget _ _ L q h K hp hq root inf

/-- A finite interval statement directly about the twos of the hypothesized
decimal tail of √2; the positions are indexed from one after L. -/
theorem sqrt_two_local_pairs (L s K : ℕ) (s3 : 3≤s)
    (digits : ∀ n ≥ L, decimalDigit (Real.sqrt 2) n=0 ∨ decimalDigit (Real.sqrt 2) n=2) :
    let A := prefixSet (ThirtyFour.twosAfter (Real.sqrt 2) L) (s+K)
    let P := decimalPrefix (Real.sqrt 2) L
    18*K ≤ (∑ j ∈ range K, (pairs A (s+j+1)).card) + (P+19)*A.card+P+1 := by
  obtain ⟨hp,root,inf⟩ := sqrt_two_tail_data L digits
  exact local_pair_budget _ _ L s K hp s3 root inf

end
end DecimalBlocks.SparseCarry
