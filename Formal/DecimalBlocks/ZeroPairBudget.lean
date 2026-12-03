import DecimalBlocks.ThirtyFourCarry
import Mathlib.Analysis.Normed.Group.AddCircle

namespace DecimalBlocks.ThirtyFour.ZeroPairs

open Finset SparseCarry
noncomputable section

def marked (e : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => !e n && !e (n+1)

private def val (b : Bool) : ℝ := if b then 1 else 0

private theorem separated (a b : Bool) (h : a=true → b=false) :
    val (!a && !b) = 1-val a-val b := by
  cases a <;> cases b <;> simp_all [val]

theorem bit_value_marked (e : ℕ → Bool) (h0 : e 0=false)
    (sep : ∀ i, e i=true → e (i+1)=false) :
    bitValue (marked e)=1/9-(11/10)*bitValue e := by
  let r : ℝ := 1/10
  let f (i : ℕ) : ℝ := val (e i)*r^i
  have geo : Summable (fun i : ℕ => r^i) :=
    summable_geometric_of_lt_one (by norm_num [r]) (by norm_num [r])
  have sf : Summable f := by
    apply Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) geo <;>
      dsimp [f,val] <;> split <;> simp [r]
  have vf : bitValue e=∑' i,f i := by
    unfold bitValue; apply tsum_congr; intro i
    change (if e i then _ else 0)=_
    cases h : e i <;> simp [f,val,h,r]
  have sg : Summable (fun i : ℕ => r^(i+1)) := (summable_nat_add_iff 1).mpr geo
  have ss : Summable (fun i : ℕ => f (i+1)) := (summable_nat_add_iff 1).mpr sf
  let g (i : ℕ) := r^(i+1)-r*f i-f (i+1)
  have sumg : Summable g := (sg.sub (sf.mul_left r)).sub ss
  have valEq : bitValue (marked e)=∑' i,g i := by
    rw [bitValue_eq_tsum]
    have H : Summable (fun i : ℕ => if marked e i then (1/10:ℝ)^i else 0) := by
      apply Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) geo <;>
        split <;> simp [r]
    rw [H.tsum_eq_zero_add]; simp only [marked, Bool.false_eq_true, ↓reduceIte, zero_add]
    apply tsum_congr; intro i
    have h := separated (e i) (e (i+1)) (sep i)
    change (if !e i && !e (i+1) then _ else 0)=_
    have v : (if !e i && !e (i+1) then (1/10:ℝ)^(i+1) else 0) =
        val (!e i && !e (i+1))*r^(i+1) := by
      cases h : (!e i && !e (i+1)) <;> simp [val,r,h]
    rw [v,h]
    dsimp [g,f]; rw [pow_succ]; ring
  have gsum : (∑' i : ℕ,r^(i+1))=1/9 := by
    rw [show (fun i : ℕ => r^(i+1))=(fun i : ℕ => r*r^i) by funext i; rw [pow_succ'],
      tsum_mul_left,tsum_geometric_of_lt_one (by norm_num [r]) (by norm_num [r])]
    norm_num [r]
  have tail := sf.tsum_eq_zero_add
  have first : f 0=0 := by simp [f,val,h0]
  rw [first,zero_add] at tail
  rw [valEq, vf]
  change (∑' i : ℕ, ((r^(i+1)-r*f i)-f (i+1))) = _
  rw [Summable.tsum_sub (sg.sub (sf.mul_left r)) ss,
      Summable.tsum_sub sg (sf.mul_left r), tsum_mul_left,gsum,←tail]
  dsimp [r]; ring

def Q (D : ℕ) (v : ℝ) : ℝ := 45*(100*v)^2 - 1000*(9*D+1)*v

theorem quadratic_identity (e : ℕ → Bool) (P t : ℕ) (h0 : e 0=false)
    (sep : ∀ i, e i=true → e (i+1)=false)
    (root : 2*bitValue e+P=10^t*Real.sqrt 2) :
    ∃ J : ℤ, Q (11+55*P) (bitValue (marked e)) = J-5/9 := by
  let D : ℕ := 11+55*P
  refine ⟨45*(2*55^2*((10:ℤ)^t)^2-(D:ℤ)^2)-10*D,?_⟩
  have hu : 100*bitValue (marked e)=(D:ℝ)+1/9-55*10^t*Real.sqrt 2 := by
    rw [bit_value_marked e h0 sep]
    dsimp [D]; push_cast; linarith only [root]
  change Q D _=_
  unfold Q
  have eq : 1000*(9*(D:ℝ)+1)*bitValue (marked e) =
      10*(9*(D:ℝ)+1)*(100*bitValue (marked e)) := by ring
  rw [eq,hu]; push_cast
  linear_combination (45*55^2*((10:ℝ)^t)^2) * Real.sq_sqrt (by norm_num : (0:ℝ)≤2)

def circ (x : ℝ) := ‖(x : UnitAddCircle)‖

private theorem circ_int (k : ℤ) : circ (k:ℝ)=0 := by
  change ‖((k:ℝ):UnitAddCircle)‖=0
  rw [norm_eq_zero]
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by simp⟩

private theorem circ_abs (x : ℝ) : circ x≤|x| := by
  simpa [circ,UnitAddCircle.norm_eq] using (round_le x 0)

private theorem circ_add (x y : ℝ) : circ (x+y)≤circ x+circ y := by
  simpa only [circ,AddCircle.coe_add] using norm_add_le (x:UnitAddCircle) (y:UnitAddCircle)

private theorem circ_shift (x : ℝ) (k : ℤ) : circ (x+k)=circ x := by
  have iz := norm_eq_zero.mp (circ_int k)
  simp only [circ,AddCircle.coe_add,iz,add_zero]

def energy (n : ℕ) (x : ℝ) :=
  ∑ j ∈ range n, circ (x*(1/10:ℝ)^(j+1))

theorem energy_add (n : ℕ) (x y : ℝ) :
    energy n (x+y) ≤ energy n x+energy n y := by
  unfold energy
  rw [←sum_add_distrib]; apply sum_le_sum
  intro i _; rw [add_mul]; exact circ_add _ _

theorem energy_mono (n : ℕ) (x : ℝ) : energy n x ≤ energy (n+1) x := by
  simp only [energy,sum_range_succ,le_add_iff_nonneg_right,circ,norm_nonneg]

theorem energy_succ (n : ℕ) (x : ℝ) :
    energy (n+1) x = circ (x/10)+energy n (x/10) := by
  rw [energy,sum_range_succ',energy]
  simp only [zero_add,pow_one,mul_one_div]
  rw [add_comm]; congr 1; apply sum_congr rfl; intro i _
  rw [pow_succ]; congr 1; ring

private theorem shift_le (n : ℕ) (x : ℤ) : energy n (10*x:ℤ) ≤ energy n x := by
  cases n with
  | zero => simp [energy]
  | succ n =>
    push_cast; rw [energy_succ,show (10*(x:ℝ))/10=x by ring,circ_int,zero_add]
    apply energy_mono

theorem shift_pow (n j : ℕ) (x : ℤ) :
    energy n ((x*10^j : ℤ):ℝ) ≤ energy n x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show x*10^(j+1)=10*(x*10^j) by ring]; exact (shift_le n _).trans ih

private theorem energy_abs (n : ℕ) (x : ℝ) :
    energy n x ≤ |x|/9*(1-(1/10:ℝ)^n) := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    rw [energy,sum_range_succ]
    change energy n x + _ ≤ _
    have h := circ_abs (x*(1/10:ℝ)^(n+1))
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(1/10:ℝ)^(n+1))] at h
    rw [pow_succ] at h ⊢
    linarith only [ih,h]

theorem energy_bound (n : ℕ) (x : ℝ) : energy n x ≤ |x|/9 := by
  have p : 0≤ |x| * (1/10:ℝ)^n := by positivity
  linarith only [energy_abs n x,p]

private theorem energy_nine (n : ℕ) : energy n 9 ≤ 1/5 := by
  cases n with
  | zero => norm_num [energy]
  | succ n =>
    rw [energy_succ]
    have e : circ ((9:ℝ)/10) ≤ 1/10 := by
      rw [show (9:ℝ)/10=(-1/10:ℝ)+(1:ℤ) by norm_num,circ_shift]
      exact (circ_abs _).trans (by rw [abs_of_nonpos (by norm_num : (-1/10:ℝ)≤0)]; norm_num)
    have h := energy_bound n ((9:ℝ)/10)
    rw [abs_of_nonneg (by norm_num : (0:ℝ)≤9/10)] at h; linarith

theorem energy_sum (n : ℕ) (A : Finset ℕ) (f : ℕ → ℝ) :
    energy n (∑ i ∈ A,f i) ≤ ∑ i ∈ A,energy n (f i) := by
  induction A using Finset.induction_on with
  | empty => simp [energy,circ]
  | @insert j S hj q =>
    rw [sum_insert hj,sum_insert hj]
    exact (energy_add n _ _).trans (add_le_add_left q _)

private theorem block_energy (n ℓ : ℕ) (A : Finset ℕ) (K : ℤ) :
    let T : ℤ := ∑ i ∈ A,10^i
    energy n ((450000*T^2+K*10^ℓ*T:ℤ):ℝ) ≤
      (A.card:ℝ)^2/10 + (1+450000/9+|((K:ℤ):ℝ)|/9)*A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [energy,circ]
  | @insert a A ha ih =>
    let T : ℤ := ∑ i ∈ A,10^i
    have cross : energy n ((900000*T*10^a:ℤ):ℝ) ≤ A.card*(1/5:ℝ) := by
      have rewriteCross : 900000*T*10^a = ∑ i∈A, (9:ℤ)*10^(5+i+a) := by
        dsimp only [T]; rw [Finset.mul_sum,Finset.sum_mul]
        apply sum_congr rfl; intro i _; rw [pow_add,pow_add]; ring
      rw [rewriteCross,Int.cast_sum]
      calc _ ≤ ∑ i ∈ A, energy n (((9:ℤ)*10^(5+i+a):ℤ):ℝ) := by
             exact energy_sum _ _ _
           _ ≤ ∑ _i ∈ A,(1/5:ℝ) := by
             apply sum_le_sum; intro i _; exact (shift_pow n _ 9).trans (energy_nine n)
           _ = _ := by simp
    have diag := (shift_pow n (a+a) 450000).trans (energy_bound n 450000)
    have lin := (shift_pow n (ℓ+a) K).trans (energy_bound n (K:ℝ))
    dsimp only
    rw [sum_insert ha,card_insert_of_not_mem ha]
    have eq : 450000*(10^a+T)^2+K*10^ℓ*(10^a+T) =
        (450000*T^2+K*10^ℓ*T)+(900000*T*10^a)+(450000*10^(a+a))+(K*10^(ℓ+a)) := by
      simp only [pow_add]; ring
    change energy n ((450000*(10^a+T)^2+K*10^ℓ*(10^a+T):ℤ):ℝ) ≤ _
    rw [eq,Int.cast_add,Int.cast_add,Int.cast_add]
    change energy n ((450000*T^2+K*10^ℓ*T:ℤ):ℝ) ≤ _ at ih
    apply (energy_add n _ _).trans
    apply (add_le_add_right (energy_add n _ _) _).trans
    apply (add_le_add_right (add_le_add_right (energy_add n _ _) _) _).trans
    rw [Nat.cast_add,Nat.cast_one]; rw [abs_of_nonneg (by norm_num : (0:ℝ)≤450000)] at diag
    linarith only [ih,cross,diag,lin]



private theorem residue (J : ℤ) (n : ℕ) : ∃ k : ℤ,
    ((J:ℝ)-5/9)*10^n=4/9+k := by
  induction n with
  | zero => exact ⟨J-1,by push_cast; ring⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨4+10*k,?_⟩
    push_cast; rw [pow_succ,←mul_assoc,h]; ring

set_option maxHeartbeats 750000 in
theorem lower_energy_of_cost (J : ℤ) (N : ℕ) (Z H : ℝ)
    (near : energy N (((J:ℝ)-5/9)*10^N-Z*(1/10:ℝ)^N)≤H) :
    4*(N:ℝ)/9 ≤ energy (N+N) Z + H := by
  have good : energy N (((J:ℝ)-5/9)*10^N)=4*(N:ℝ)/9 := by
    unfold energy
    have e (i : ℕ) (hi : i∈range N) :
        circ (((J:ℝ)-5/9)*10^N*(1/10:ℝ)^(i+1))=4/9 := by
      have h : N = (N-(i+1))+(i+1) := by have := mem_range.mp hi; omega
      rw [h,pow_add, mul_assoc _ _ ((1/10:ℝ)^(i+1))]
      have w : (10:ℝ)^(i+1)*(1/10)^(i+1)=1 := by rw [←mul_pow]; norm_num
      rw [mul_assoc _ _ ((1/10:ℝ)^(i+1)),w,mul_one]
      obtain ⟨k,hk⟩ := residue J (N-(i+1))
      rw [hk,circ_shift]
      unfold circ
      rw [(AddCircle.norm_coe_eq_abs_iff (1:ℝ) (x:=(4/9:ℝ)) one_ne_zero).mpr
        (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤4/9)])]
      exact abs_of_nonneg (by norm_num)
    rw [sum_congr rfl e]; simp; ring
  have shift : energy N (Z*(1/10:ℝ)^N)≤energy (N+N) Z := by
    unfold energy; rw [sum_range_add]
    have e (j : ℕ) : Z*(1/10:ℝ)^N*(1/10:ℝ)^(j+1)= Z*(1/10:ℝ)^(N+j+1) := by
      rw [mul_assoc,←pow_add]; congr 2
    simp_rw [e]; apply le_add_of_nonneg_left
    exact sum_nonneg (fun j _ => norm_nonneg _)
  have x := energy_add N (Z*(1/10:ℝ)^N) ((((J:ℝ)-5/9)*10^N)-Z*(1/10:ℝ)^N)
  rw [add_sub_cancel] at x
  linarith only [good,shift,x,near]

theorem lower_energy (J : ℤ) (N : ℕ) (Z H : ℝ)
    (near : |((J:ℝ)-5/9)*10^N-Z*(1/10:ℝ)^N|≤H) :
    4*(N:ℝ)/9 ≤ energy (N+N) Z + H/9 := by
  apply lower_energy_of_cost J N Z (H/9)
  exact (energy_bound _ _).trans (by linarith only [near])

private theorem truncation (b : ℕ → Bool) (N : ℕ) :
    ∃ A : Finset ℕ, A.card=(prefixSet b N).card ∧
      let T : ℝ := ∑ i ∈ A, (10:ℝ)^i
      let y := T*(1/10:ℝ)^N
      0≤y ∧ y≤bitValue b ∧ bitValue b≤2 ∧ bitValue b-y≤(1/10:ℝ)^N := by
  let r : ℝ := 1/10
  let f (i : ℕ) : ℝ := if b i then r^i else 0
  have nonneg (i : ℕ) : 0≤f i := by dsimp [f]; split <;> positivity
  have cap (i : ℕ) : f i≤r^i := by dsimp [f]; split <;> first | rfl | positivity
  have geo : Summable (fun i : ℕ => r^i) :=
    summable_geometric_of_lt_one (by norm_num [r]) (by norm_num [r])
  have sf : Summable f := Summable.of_nonneg_of_le nonneg cap geo
  let S := prefixSet b N
  let A := S.image (fun i => N-i)
  have small {i : ℕ} (hi : i∈S) : i≤N := by have := mem_range.mp (mem_filter.mp hi).1; omega
  have inj : Set.InjOn (fun i => N-i) S := by
    intro i hi j hj eq; have h₁ := small hi; have h₂ := small hj; change N-i=N-j at eq; omega
  refine ⟨A,card_image_of_injOn inj,?_⟩
  have eq : (∑ i ∈ A,(10:ℝ)^i)*r^N=∑ i ∈ range (N+1),f i := by
    rw [show (∑ i ∈ A,(10:ℝ)^i)=∑ i ∈ S,(10:ℝ)^(N-i) from sum_image inj,sum_mul]
    change _ = ∑ i ∈ range (N+1), (if b i then r^i else 0)
    rw [←sum_filter]; apply sum_congr rfl; intro i hi
    have h : (N-i)+i=N := by exact Nat.sub_add_cancel (small hi)
    calc (10:ℝ)^(N-i)*r^N = (10:ℝ)^(N-i)*r^((N-i)+i) := congrArg (fun j => (10:ℝ)^(N-i)*r^j) h.symm
         _ = r^i := by rw [pow_add,←mul_assoc,←mul_pow]; norm_num [r]
  have vb : bitValue b=∑' i,f i := rfl
  have sf2 : Summable (fun i => f (i+(N+1))) := (summable_nat_add_iff _).mpr sf
  have g2 : Summable (fun i : ℕ => r^(i+(N+1))) := (summable_nat_add_iff _).mpr geo
  have rem := sf2.tsum_le_tsum (fun i => cap (i+(N+1))) g2
  have total : (∑' i : ℕ,r^(i+(N+1)))=r^N/9 := by
    simp only [pow_add,tsum_mul_right,tsum_geometric_of_lt_one
      (by norm_num [r] : (0:ℝ)≤r) (by norm_num [r] : r<1),pow_succ]
    dsimp [r]; ring
  change 0≤(∑ i ∈ A,(10:ℝ)^i)*r^N ∧ _ ∧ _ ∧ _
  rw [eq,vb]
  have hg := sf.tsum_le_tsum cap geo
  rw [tsum_geometric_of_lt_one (by norm_num [r]) (by norm_num [r])] at hg
  have part := sf.sum_add_tsum_nat_add (N+1)
  have sign : 0≤∑' i, f (i+(N+1)) := tsum_nonneg (fun i => nonneg _)
  rw [total] at rem
  exact ⟨sum_nonneg (fun i _ => nonneg i),by linarith,
    hg.trans (by norm_num [r]),by linarith only [part,rem,show 0≤r^N by positivity]⟩


private theorem finite_budget (b : ℕ → Bool) (D : ℕ) (J : ℤ)
    (hq : Q D (bitValue b) = J-5/9) :
    ∃ C : ℝ, 0≤C ∧ ∀ N : ℕ,
      Real.sqrt (40*(N:ℝ)/9) ≤ ((prefixSet b N).card:ℝ)+C := by
  let K : ℤ := -1000*(9*(D:ℤ)+1)
  let H := (1800000:ℝ)+|(K:ℝ)|
  let B := (1+450000/9+|(K:ℝ)|/9:ℝ)
  refine ⟨10*B+H+1,by dsimp [H,B]; positivity,?_⟩
  intro N
  obtain ⟨A,hA,yt⟩ := truncation b N
  let T : ℤ := ∑ i ∈ A,(10:ℤ)^i
  let r : ℝ := 1/10
  let y := (T:ℝ)*r^N
  let v := bitValue b
  have castT : (T:ℝ)=∑ i ∈ A,(10:ℝ)^i := by dsimp [T]; push_cast; rfl
  rw [←castT] at yt
  obtain ⟨hy,hyv,hv,dy⟩ := yt
  change 0≤y at hy; change y≤v at hyv; change v≤2 at hv; change v-y≤r^N at dy
  have Hpos : 0≤H := by dsimp [H]; positivity
  have polynomial (x : ℝ) : Q D x=450000*x^2+(K:ℝ)*x := by dsimp [K,Q]; push_cast; ring
  have diff : |Q D v-Q D y| ≤ H*r^N := by
    rw [polynomial,polynomial,show 450000*v^2+K*v-(450000*y^2+K*y) =
      (v-y)*(450000*(v+y)+K) by ring, abs_mul,abs_of_nonneg (sub_nonneg.mpr hyv)]
    have cf : |450000*(v+y)+(K:ℝ)|≤H := by
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg (by linarith : (0:ℝ)≤450000*(v+y))]
      dsimp [H]; linarith
    exact (mul_le_mul dy cf (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  let Z : ℤ := 450000*T^2+K*10^N*T
  have inv : (10:ℝ)^N*r^N=1 := by rw [←mul_pow]; norm_num [r]
  have normZ : (Z:ℝ)*r^N=Q D y*10^N := by
    dsimp [Z,y]; push_cast; rw [polynomial]
    linear_combination (norm := ring_nf)
      (-(450000*(T:ℝ)^2*r^N)) * inv
  have near : |((J:ℝ)-5/9)*10^N-(Z:ℝ)*r^N|≤H := by
    rw [normZ,←hq,←sub_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(10:ℝ)^N)]
    calc _ ≤ H*r^N*10^N := mul_le_mul_of_nonneg_right diff (by positivity)
         _ = H := by rw [mul_assoc,mul_comm (r^N),inv,mul_one]
  have low := lower_energy J N Z H near
  have high := block_energy (N+N) N A K
  change energy (N+N) (Z:ℝ) ≤ (A.card:ℝ)^2/10+B*A.card at high
  rw [←hA]
  apply Real.sqrt_le_iff.mpr
  have aa : 0≤(A.card:ℝ) := by positivity
  have bb : 0≤B := by dsimp [B]; positivity
  refine ⟨by positivity,?_⟩
  calc 40*(N:ℝ)/9 ≤ (A.card:ℝ)^2+10*B*A.card+10*H/9 := by
         linarith only [low,high]
       _ ≤ _ := by
         apply sub_nonneg.mp
         have good : 0 ≤ 10*(A.card:ℝ)*B + 2*A.card*H + 2*A.card +
           100*B^2 + 20*B*H + 20*B + H^2 + 8*H/9 + 1 := by positivity
         convert good using 1; ring



private theorem tail_budget (miss : ¬HasBlockMultiplier 10 1 34 7 (Real.sqrt 2)) :
    ∃ L : ℕ, let e := twosAfter (Real.sqrt 2) L
      (∀ i, e i=true → e (i+1)=false) ∧
      ∃ C : ℝ, 0≤C ∧ ∀ N : ℕ,
        Real.sqrt (40*(N:ℝ)/9) ≤ ((prefixSet (marked e) N).card:ℝ)+C := by
  obtain ⟨L,hL⟩ := sqrt_two_no_multiplier_seven_iff.mp miss
  let e := twosAfter (Real.sqrt 2) L
  let P := decimalPrefix (Real.sqrt 2) L
  have h0 : e 0=false := rfl
  have sep (i : ℕ) : e i=true → e (i+1)=false := by
    cases i with
    | zero => simp [h0]
    | succ i =>
      simp only [e,twosAfter,decide_eq_true_eq,decide_eq_false_iff_not]
      intro h
      have z := (hL (L+i) (by omega)).2 h
      simp [show L+(i+1)=L+i+1 by omega,z]
  have root := bitValue_twosAfter (Real.sqrt 2) (Real.sqrt_nonneg _) L (fun n hn => (hL n hn).1)
  obtain ⟨J,eq⟩ := quadratic_identity e P L h0 sep root
  exact ⟨L,sep,finite_budget (marked e) (11+55*P) J eq⟩

/-- If the first 34 multiples of sqrt 2 fail, the number of adjacent zero pairs
in its resulting tail (with one initial zero supplied) exceeds sqrt(40 N)/3
up to a single additive constant. -/
theorem sqrt_two_zero_pairs (miss : ¬HasBlockMultiplier 10 1 34 7 (Real.sqrt 2)) :
    ∃ L : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ N : ℕ,
      Real.sqrt (40*(N:ℝ)/9) ≤
        ((prefixSet (marked (twosAfter (Real.sqrt 2) L)) N).card:ℝ)+C := by
  obtain ⟨L,_,h⟩ := tail_budget miss
  exact ⟨L,h⟩

private theorem prefix_succ (e : ℕ → Bool) (N : ℕ) :
    (prefixSet e (N+1)).card = (prefixSet e N).card+(if e (N+1) then 1 else 0) := by
  classical
  unfold prefixSet
  rw [range_succ (n:=N+1),filter_insert]
  cases h : e (N+1) <;> simp [h]

/-- Each one accounts for two nonzero pairs except for an endpoint
correction at the right-hand end. -/
theorem prefix_pair_count (e : ℕ → Bool) (h0 : e 0=false)
    (sep : ∀ i, e i=true → e (i+1)=false) (N : ℕ) :
    (prefixSet (marked e) N).card + 2*(prefixSet e N).card =
      N + (if e N then 1 else 0) := by
  induction N with
  | zero =>
    have eEmpty : prefixSet e 0=∅ := by ext i; simp [prefixSet]; rintro rfl; simp [h0]
    have mEmpty : prefixSet (marked e) 0=∅ := by ext i; simp [prefixSet]; rintro rfl; simp [marked]
    simp [eEmpty,mEmpty,h0]
  | succ n ih =>
    rw [prefix_succ,prefix_succ]
    cases ha : e n <;> cases hb : e (n+1) <;> simp_all [marked] <;> omega

/-- In the exceptional sqrt(2) tail the maximum possible count N/2 is
missed by at least sqrt(10N)/3 with a constant independent of N. -/
theorem sqrt_two_twos_upper (miss : ¬HasBlockMultiplier 10 1 34 7 (Real.sqrt 2)) :
    ∃ L : ℕ, ∃ C : ℝ, ∀ N : ℕ,
      2*(((range N).filter (fun j => decimalDigit (Real.sqrt 2) (L+j)=2)).card:ℝ)
        + Real.sqrt (40*(N:ℝ)/9) ≤ N+C := by
  obtain ⟨L,sep,C,_hc,h⟩ := tail_budget miss
  let e := twosAfter (Real.sqrt 2) L
  have h0 : e 0=false := rfl
  refine ⟨L,C+1,fun n => ?_⟩
  have pc := prefix_pair_count e h0 sep n
  have cap : (prefixSet (marked e) n).card+2*(prefixSet e n).card ≤ n+1 := by
    rw [pc]; split <;> omega
  rw [←card_twosAfter]
  have hh : ((prefixSet (marked e) n).card:ℝ)+2*(prefixSet e n).card ≤ (n:ℝ)+1 := by exact_mod_cast cap
  change 2*((prefixSet e n).card:ℝ)+_≤_
  linarith only [hh,h n]

end
end DecimalBlocks.ThirtyFour.ZeroPairs
