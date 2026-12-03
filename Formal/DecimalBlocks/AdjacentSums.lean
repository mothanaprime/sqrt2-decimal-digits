import DecimalBlocks.DigitProductCost
import DecimalBlocks.AdjacentSumTransfer

namespace DecimalBlocks.AdjacentSums

open Finset ThirtyFour.ZeroPairs
noncomputable section

private theorem small_energy (n : ℕ) (x : ℝ) (h : |x|≤2000) :
    energy n x ≤ 2 := by
  have more : energy n x ≤ energy (n+3) x :=
    ((energy_mono n x).trans (energy_mono (n+1) x)).trans (energy_mono (n+2) x)
  apply more.trans
  rw [energy_succ,energy_succ,energy_succ]
  have half (w : ℝ) : circ w ≤ 1/2 := by
    simpa only [circ,abs_one] using AddCircle.norm_le_half_period
      (p:=(1:ℝ)) (x:=(w:UnitAddCircle)) one_ne_zero
  have tail := energy_bound n (x/10/10/10)
  rw [show x/10/10/10=x/1000 by ring,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤1000)] at tail
  rw [show x/10/10/10=x/1000 by ring]
  linarith only [half (x/10),half (x/10/10),half (x/1000),h,tail]

private theorem signed_square_budget
    (n ℓ : ℕ) (A : Finset ℕ) (c : ℕ → ℤ) (p : ℕ → ℕ)
    (hc : ∀ i∈A,(c i).natAbs≤7) :
    let T : ℤ := ∑ i ∈ A, c i*10^(p i)
    energy n ((-9*T^2-274*10^ℓ*T:ℤ):ℝ) ≤ (A.card:ℝ)^2+2*A.card := by
  let T : ℤ := ∑ i ∈ A, c i*10^(p i)
  have cross (i j : ℕ) (hi : i∈A) (hj : j∈A) :
      energy n ((9*(-(c i*c j))*10^(p i + p j):ℤ):ℝ)≤1 := by
    apply (shift_pow n _ _).trans
    apply product_cost
    rw [Int.natAbs_neg,Int.natAbs_mul]
    exact (Nat.mul_le_mul (hc i hi) (hc j hj))
  have expand : -9*T^2 = ∑ i∈A,∑ j∈A, 9*(-(c i*c j))*10^(p i+p j) := by
    dsimp [T]; rw [pow_two,Finset.sum_mul,Finset.mul_sum]; apply sum_congr rfl; intro i hi
    rw [Finset.mul_sum,Finset.mul_sum]; apply sum_congr rfl; intro j hj; rw [pow_add]; ring
  have quad : energy n ((-9*T^2:ℤ):ℝ) ≤ (A.card:ℝ)^2 := by
    rw [expand,Int.cast_sum]; simp only [Int.cast_sum]
    apply (energy_sum _ _ _).trans
    calc _ ≤ ∑ _i∈A, (A.card:ℝ) := by
           apply sum_le_sum; intro i hi
           apply (energy_sum _ _ _).trans
           calc _ ≤ ∑ _j∈A, (1:ℝ) := sum_le_sum (fun j hj => cross i j hi hj)
                _ = _ := by simp
         _ = _ := by simp [pow_two]
  have lin : energy n ((-274*10^ℓ*T:ℤ):ℝ) ≤ 2*A.card := by
    have eq : -274*10^ℓ*T=∑ i∈A,(-274*c i)*10^(ℓ+p i) := by
      dsimp only [T]; rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; rw [pow_add]; ring
    rw [eq,Int.cast_sum]; apply (energy_sum _ _ _).trans
    calc _ ≤ ∑ _i∈A,(2:ℝ) := by
           apply sum_le_sum; intro i hi
           apply (shift_pow n _ _).trans
           apply small_energy
           have hci : (c i).natAbs ≤ 7 := hc i hi
           have habs : |((c i : ℤ):ℝ)| ≤ 7 := by exact_mod_cast (show |c i| ≤ 7 by rw [←Int.natCast_natAbs]; exact_mod_cast hci)
           rw [Int.cast_mul,abs_mul]; norm_num
           linarith only [habs]
         _ = _ := by simp [mul_comm]
  change energy n ((-9*T^2-274*10^ℓ*T:ℤ):ℝ) ≤ _
  rw [show -9*T^2-274*10^ℓ*T=(-9*T^2)+(-274*10^ℓ*T) by ring,Int.cast_add]
  exact (energy_add n _ _).trans (add_le_add quad lin)

private def digitError (x : ℝ) (i : ℕ) : ℤ := (decimalDigit x i:ℤ)-2

private def truncError (x : ℝ) (N : ℕ) : ℤ :=
  ∑ i ∈ range N, digitError x i*10^(N-1-i)

private theorem trunc_succ (x : ℝ) (N : ℕ) :
    truncError x (N+1)=10*truncError x N+digitError x N := by
  unfold truncError; rw [sum_range_succ,Finset.mul_sum]
  simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one,add_left_inj]
  apply sum_congr rfl; intro i hi
  have e : N-i = N-1-i+1 := by have := mem_range.mp hi; omega
  rw [e,pow_succ]; ring

private theorem trunc_identity (x : ℝ) (N : ℕ) :
    9*truncError x N=9*(decimalPrefix x N:ℤ)
      -9*(decimalPrefix x 0:ℤ)*(10:ℤ)^N-2*(10^N-1) := by
  induction N with
  | zero => simp [truncError]
  | succ n ih =>
    have step : decimalPrefix x (n+1) = 10*decimalPrefix x n + decimalDigit x n := by
      unfold decimalDigit; have := decimalPrefix_succ_div x n; omega
    rw [trunc_succ,step,pow_succ]
    dsimp [digitError]; push_cast
    linear_combination 10*ih

private theorem truncated_budget
    (x : ℝ) (N : ℕ) :
    let A := (range N).filter (fun i => decimalDigit x i≠2)
    let T := truncError x N
    energy (N+N) ((-9*T^2-274*10^N*T:ℤ):ℝ) ≤ (A.card:ℝ)^2+2*A.card := by
  let A := (range N).filter (fun i => decimalDigit x i≠2)
  have heq : truncError x N = ∑ i∈A,digitError x i*10^(N-1-i) := by
    unfold truncError; symm
    apply sum_subset (filter_subset _ _)
    intro i hi no
    have eq : decimalDigit x i=2 := by
      by_contra ne
      exact no (mem_filter.mpr ⟨hi,ne⟩)
    simp [digitError,eq]
  have hc (i : ℕ) (_ : i∈A) : (digitError x i).natAbs≤7 := by
    have hd : decimalDigit x i<10 := Nat.mod_lt _ (by decide)
    unfold digitError; omega
  dsimp only; rw [heq]
  exact signed_square_budget (N+N) N A (digitError x) (fun i => N-1-i) hc

/-- The square identity for 11 sqrt(2) bounds N by the squared count of
its digits differing from 2, uniformly over every prefix length. -/
theorem non_two_budget
    (N : ℕ) :
    let K := ((range N).filter (fun i => decimalDigit (11*Real.sqrt 2) i≠2)).card
    4*N ≤ 9*K^2+18*K+18 := by
  let x := 11*Real.sqrt 2
  let T := truncError x N
  let A := (range N).filter (fun i => decimalDigit x i≠2)
  let v := x-15-2/9
  let X : ℝ := 10^N
  let r : ℝ := (1/10:ℝ)^N
  let y := (T:ℝ)*r
  let Z : ℤ := -9*T^2-274*10^N*T
  have hxpos : 0≤x := by dsimp [x]; positivity
  have sx : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  have xl : 15≤x := by dsimp [x]; nlinarith only [sx,Real.sqrt_nonneg 2]
  have xu : x<16 := by dsimp [x]; nlinarith only [sx,Real.sqrt_nonneg 2]
  have px : decimalPrefix x 0=15 := by
    unfold decimalPrefix; rw [pow_zero,one_mul]; exact (Nat.floor_eq_iff hxpos).mpr ⟨by norm_num; exact xl,by norm_num; exact xu⟩
  have Qv : -9*v^2-274*v=(-92:ℤ)-5/9 := by
    dsimp [v,x]
    push_cast
    linear_combination (-9*11^2)*sx
  have xv : |v|≤1 := abs_le.mpr (by dsimp [v]; constructor <;> linarith)
  have inv : X*r=1 := by dsimp [X,r]; rw [←mul_pow]; norm_num
  have hr : 0≤r := by dsimp [r]; positivity
  have hr1 : r≤1 := by dsimp [r]; apply pow_le_one₀ <;> norm_num
  have H := trunc_identity x N
  rw [px] at H
  have H' : 9*(T:ℝ)=9*(decimalPrefix x N:ℝ)-9*15*X-2*(X-1) := by
    dsimp only [X,T]
    have h := congrArg (fun j : ℤ => (j:ℝ)) H
    push_cast at h
    norm_num; exact h
  have df : v*X-(T:ℝ)=X*x-(decimalPrefix x N:ℝ)-2/9 := by
    dsimp only [v]; linarith only [H']
  have low : (decimalPrefix x N:ℝ)≤X*x := Nat.floor_le (mul_nonneg (pow_nonneg (by norm_num) _) hxpos)
  have up : X*x < (decimalPrefix x N:ℝ)+1 := Nat.lt_floor_add_one _
  have err : |v*X-(T:ℝ)|≤1 := by rw [df,abs_le]; constructor <;> linarith only [low,up]
  have vy : |v-y|≤1 := by
    have eq : v-y=(v*X-(T:ℝ))*r := by dsimp only [y]; linear_combination -v*inv
    rw [eq,abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul err hr1 hr (by norm_num)).trans_eq (by ring)
  have yabs : |y|≤2 := by
    have h := abs_sub_le y v 0
    rw [sub_zero, sub_zero,abs_sub_comm y v] at h; linarith
  have quad : -9*X*v^2-274*X*v - (Z:ℝ)*r =
      (v*X-(T:ℝ))*(-9*(v+y)-274) := by
    dsimp only [y,Z]; push_cast
    change -9*X*v^2-274*X*v-(-9*(T:ℝ)^2-274*X*T)*r = _
    linear_combination (9*(T:ℝ)*v+274*(T:ℝ))*inv
  have near : |((-92:ℤ)-5/9:ℝ)*10^N-(Z:ℝ)*(1/10:ℝ)^N|≤301 := by
    rw [←Qv]
    change |(-9*v^2-274*v)*X-(Z:ℝ)*r|≤301
    rw [show (-9*v^2-274*v)*X = -9*X*v^2-274*X*v by ring,quad,abs_mul]
    have bnd : |-9*(v+y)-274|≤301 := by
      have h := abs_sub (-9*(v+y)) 274
      rw [abs_mul] at h
      have s := abs_add_le v y
      norm_num at h
      rw [neg_mul]
      linarith only [h,s,xv,yabs]
    exact (mul_le_mul err bnd (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have lo := lower_energy_of_cost (-92) N (Z:ℝ) 2 (small_energy N _ (near.trans (by norm_num)))
  have hi := truncated_budget x N
  change energy (N+N) (Z:ℝ) ≤ (A.card:ℝ)^2+2*A.card at hi
  change 4*N ≤ 9*A.card^2+18*A.card+18
  exact_mod_cast (show 4*(N:ℝ) ≤ 9*(A.card:ℝ)^2+18*A.card+18 by linarith only [hi,lo])

/-- An unconditional inequality involving only the decimal digits of sqrt(2).
E counts positions i < N for which the two adjacent digits do not sum to 2. -/
theorem sqrt_two_adjacent_budget (N : ℕ) :
    let E := exceptions (Real.sqrt 2) N
    N ≤ 9*E*(E+1)+5 := by
  cases N with
  | zero => simp
  | succ n =>
    let E := exceptions (Real.sqrt 2) (n+1)
    let K := ((range n).filter (fun i => decimalDigit (11*Real.sqrt 2) i≠2)).card
    have transfer : K ≤ 2*E := count_transfer _ (Real.sqrt_nonneg _) _
    have quad : 4*n ≤ 9*K^2+18*K+18 := non_two_budget n
    have sq := Nat.pow_le_pow_left transfer 2
    change n+1 ≤ 9*E*(E+1)+5
    by_contra! bad
    nlinarith only [quad,sq,transfer,bad]

/-- At least sqrt(N)/3 - 1 of the first N adjacent decimal pairs in sqrt(2)
lie outside 02, 11 and 20. -/
theorem sqrt_two_adjacent_sums (N : ℕ) :
    Real.sqrt N / 3 ≤ (exceptions (Real.sqrt 2) N:ℝ)+1 := by
  let E := exceptions (Real.sqrt 2) N
  have h : N ≤ 9*E*(E+1)+5 := sqrt_two_adjacent_budget N
  have square : N ≤ (3*(E+1))^2 := by nlinarith only [h,Nat.zero_le E]
  have t : Real.sqrt N ≤ (3*(E+1):ℕ) := Real.sqrt_le_iff.mpr
    ⟨by positivity,by exact_mod_cast square⟩
  push_cast at t
  change _≤(E:ℝ)+1
  linarith only [t]

end
end DecimalBlocks.AdjacentSums
