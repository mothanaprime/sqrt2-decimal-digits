import DecimalBlocks.SparseCarry
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Real.Sqrt

namespace DecimalBlocks.SparseCarry

noncomputable section
open Finset

def prefixSet (e : ℕ → Bool) (N : ℕ) := (range (N+1)).filter (fun i => e i)
def allCoeff (e : ℕ → Bool) (P n : ℕ) := coeff (prefixSet e n) P n

theorem prefix_agree (e : ℕ → Bool) (P n N : ℕ) (hn : n ≤ N) :
    coeff (prefixSet e N) P n = allCoeff e P n := by
  have eq : pairs (prefixSet e N) n = pairs (prefixSet e n) n := by
    ext ⟨i,j⟩
    simp only [pairs,prefixSet,mem_filter,mem_product,mem_range]
    constructor
    · rintro ⟨⟨⟨_,hi⟩,⟨_,hj⟩⟩,he⟩
      exact ⟨⟨⟨by omega,hi⟩,⟨by omega,hj⟩⟩,he⟩
    · rintro ⟨⟨⟨_,hi⟩,⟨_,hj⟩⟩,he⟩
      exact ⟨⟨⟨by omega,hi⟩,⟨by omega,hj⟩⟩,he⟩
  unfold allCoeff coeff
  rw [eq]
  simp [prefixSet,show n<N+1 by omega]

private def dterm (e : ℕ → Bool) (n : ℕ) : ℝ := if e n then (1/10:ℝ)^n else 0

def bitValue (e : ℕ → Bool) := ∑' n, dterm e n

theorem bitValue_eq_tsum (e : ℕ → Bool) :
    bitValue e = ∑' n : ℕ, (if e n then (1/10:ℝ)^n else 0) := rfl

private theorem bit_summable (e : ℕ → Bool) : Summable (fun n => ‖dterm e n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/10) (by norm_num))
  intro n
  simp only [dterm]
  split <;> simp [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (1/10:ℝ)^n by positivity)]

private theorem coefficient_identity (e : ℕ → Bool) (P n : ℕ) :
    (∑ p ∈ antidiagonal n, dterm e p.1 * dterm e p.2) + (P:ℝ)*dterm e n =
      (allCoeff e P n : ℝ)*(1/10:ℝ)^n := by
  have eq : (antidiagonal n).filter (fun p : ℕ × ℕ => e p.1 = true ∧ e p.2 = true) =
      pairs (prefixSet e n) n := by
    ext ⟨i,j⟩
    simp only [pairs,prefixSet,mem_filter,mem_product,mem_range,mem_antidiagonal]
    constructor
    · rintro ⟨he,hi,hj⟩
      exact ⟨⟨⟨by omega,hi⟩,⟨by omega,hj⟩⟩,he⟩
    · rintro ⟨⟨⟨_,hi⟩,⟨_,hj⟩⟩,he⟩
      exact ⟨he,hi,hj⟩
  have sum : (∑ p ∈ antidiagonal n, dterm e p.1 * dterm e p.2) =
      ((pairs (prefixSet e n) n).card:ℝ)*(1/10:ℝ)^n := by
    calc
      _ = ∑ p ∈ antidiagonal n, (if e p.1 = true ∧ e p.2 = true then (1/10:ℝ)^n else 0) := by
        apply sum_congr rfl; intro p hp
        have he := mem_antidiagonal.mp hp
        cases h1 : e p.1 <;> cases h2 : e p.2 <;> simp only [dterm,h1,h2,Bool.false_eq_true, not_false_eq_true, ↓reduceIte, false_and, and_false, true_and, and_true, zero_mul, mul_zero,←pow_add,he]
      _ = _ := by simp [sum_ite,eq]
  rw [sum]
  cases h : e n <;> simp [allCoeff,coeff,prefixSet,dterm,h,add_mul]

private theorem series_value (e : ℕ → Bool) (P : ℕ) :
    HasSum (fun n => (allCoeff e P n:ℝ)*(1/10:ℝ)^n)
      ((bitValue e)^2 + P*bitValue e) := by
  have hf := bit_summable e
  have hprod : HasSum (fun n => ∑ p ∈ antidiagonal n, dterm e p.1 * dterm e p.2)
      ((bitValue e)^2) := by
    rw [pow_two,bitValue,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hf]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hf).of_norm.hasSum
  simpa only [coefficient_identity] using hprod.add (hf.of_norm.hasSum.mul_left (P:ℝ))

/-- An actual scaled quadratic root and a 0/1 expansion produce positive integer
carries for the squared series. No recurrence is assumed in this theorem. -/
theorem real_carries (e : ℕ → Bool) (P t : ℕ) (hP : 0<P)
    (root : 2*bitValue e+P = 10^t*Real.sqrt 2)
    (inf : ∀ K : ℕ, ∃ j ≥ K, e j = true) :
    ∃ C : ℕ → ℕ, (∀ n, 0<C n) ∧
      (∀ n, 10*C n = C (n+1)+allCoeff e P (n+3)) ∧
      ∀ n, (C n : ℝ) = (10:ℝ)^(n+2) *
        ∑' j : ℕ, (allCoeff e P (j+(n+3)):ℝ)*(1/10:ℝ)^(j+(n+3)) := by
  let V := (bitValue e)^2 + (P:ℝ)*bitValue e
  let f (j : ℕ) := (allCoeff e P j:ℝ)*(1/10:ℝ)^j
  have has : HasSum f V := series_value e P
  have rem (n : ℕ) : Summable fun j => f (j+(n+3)) := (summable_nat_add_iff _).mpr has.summable
  let r (n : ℕ) := (10:ℝ)^(n+2)*∑' j : ℕ, f (j+(n+3))
  have pos (n : ℕ) : 0<r n := by
    obtain ⟨j,hj,hb⟩ := inf (n+3)
    have hc : 0<allCoeff e P j := by simp [allCoeff, coeff,prefixSet,hb]; omega
    apply mul_pos (by positivity) ((rem n).tsum_pos (fun i => by dsimp [f]; positivity) (j-(n+3)) ?_)
    rw [Nat.sub_add_cancel hj]; dsimp [f]; positivity
  have recurrence (n : ℕ) : 10*r n=r (n+1)+allCoeff e P (n+3) := by
    dsimp [r]
    rw [(rem n).tsum_eq_zero_add]
    simp only [Nat.zero_add]
    have E : (fun j : ℕ => f ((j+1)+(n+3))) = (fun j => f (j+(n+1+3))) := by
      funext j; congr 1; omega
    rw [E]
    have hpow : (1/10:ℝ)^(n+3) = (10^(n+3):ℝ)⁻¹ := by simp
    dsimp only [f]
    rw [hpow,show (10:ℝ)^(n+1+2)=10*10^(n+2) by rw [pow_succ']]
    field_simp; ring
  have v_int : ∃ z : ℤ, (z:ℝ)=100*V := by
    refine ⟨25*(2*(10:ℤ)^(2*t)-(P:ℤ)^2),?_⟩
    have sq := congrArg (fun u : ℝ => u^2) root
    have two := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    push_cast; dsimp [V]
    dsimp only at sq
    rw [mul_pow, two] at sq
    rw [mul_comm 2 t,pow_mul]
    nlinarith only [sq]
  have r0 : ∃ z : ℤ, (z:ℝ)=r 0 := by
    obtain ⟨z,hz⟩ := v_int
    refine ⟨z-(100*(allCoeff e P 0:ℤ)+10*(allCoeff e P 1:ℤ)+allCoeff e P 2),?_⟩
    have sum := has.summable.sum_add_tsum_nat_add 3
    rw [has.tsum_eq] at sum
    simp only [sum_range_succ,sum_range_zero,Nat.zero_add,zero_add] at sum
    dsimp [r]; push_cast; rw [hz]
    dsimp only [f] at sum ⊢
    norm_num at sum ⊢
    linarith only [sum]
  have intval (n : ℕ) : ∃ z : ℤ, (z:ℝ)=r n := by
    induction n with
    | zero => exact r0
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      exact ⟨10*z-allCoeff e P (n+3),by push_cast; rw [hz]; linarith only [recurrence n]⟩
  choose Z hZ using intval
  have posZ (n : ℕ) : 0<Z n := by exact_mod_cast ((hZ n).symm ▸ pos n)
  have cast (n : ℕ) : ((Z n).toNat : ℝ)=r n := by
    have hz := Int.toNat_of_nonneg (posZ n).le
    exact (by exact_mod_cast hz : ((Z n).toNat:ℝ)=(Z n:ℝ)) |>.trans (hZ n)
  refine ⟨fun n => (Z n).toNat,fun n => by change 0 < (Z n).toNat; have := posZ n; omega,?_,cast⟩
  intro n
  have hr := recurrence n
  rw [←cast,←cast] at hr
  exact_mod_cast hr

private theorem coefficient_bound (e : ℕ → Bool) (P n : ℕ) :
    allCoeff e P n ≤ (prefixSet e n).card+P := by
  let A := prefixSet e n
  have inj : Set.InjOn Prod.fst (pairs A n : Set (ℕ × ℕ)) := by
    intro x hx y hy eq
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    apply Prod.ext eq; omega
  have num : (pairs A n).card ≤ A.card := card_le_card_of_injOn Prod.fst
    (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1) inj
  change (pairs A n).card + (if n∈A then P else 0) ≤ A.card+P
  split <;> omega

private theorem prefix_growth (e : ℕ → Bool) (n j : ℕ) :
    (prefixSet e (n+j)).card ≤ (prefixSet e n).card+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have eq : prefixSet e (n+j+1) =
        (if e (n+j+1) then insert (n+j+1) (prefixSet e (n+j)) else prefixSet e (n+j)) := by
      unfold prefixSet
      rw [range_succ (n:=n+j+1),filter_insert]
    rw [show n+(j+1)=n+j+1 by omega,eq]
    split
    · have := card_insert_le (n+j+1) (prefixSet e (n+j)); omega
    · omega

theorem carry_upper (e : ℕ → Bool) (P n : ℕ) :
    (10:ℝ)^(n+2) * (∑' j : ℕ, (allCoeff e P (j+(n+3)):ℝ)*(1/10:ℝ)^(j+(n+3)))
      ≤ ((prefixSet e (n+2)).card+P+1:ℕ) := by
  let B := (prefixSet e (n+2)).card+P+1
  let g (j : ℕ) := (allCoeff e P (j+(n+3)):ℝ)*(1/10:ℝ)^(j+1)
  have eq (j : ℕ) : (10:ℝ)^(n+2)*((allCoeff e P (j+(n+3)):ℝ)*(1/10:ℝ)^(j+(n+3))) = g j := by
    dsimp [g]
    rw [show j+(n+3)=j+1+(n+2) by omega, pow_add (1/10:ℝ) (j+1) (n+2)]
    have cancel : (10:ℝ)^(n+2)*(1/10:ℝ)^(n+2)=1 := by rw [←mul_pow]; norm_num
    linear_combination ((allCoeff e P (j+1+(n+2)):ℝ)*(1/10:ℝ)^(j+1))*cancel
  have le (j : ℕ) : g j ≤ (B:ℝ)/10*(1/5:ℝ)^j := by
    have c := coefficient_bound e P (j+(n+3))
    have gr := prefix_growth e (n+2) (j+1)
    rw [show (n+2)+(j+1)=j+(n+3) by omega] at gr
    have a : 1 ≤ 2^j := Nat.one_le_two_pow
    have b : j+1 ≤ 2^j := j.lt_two_pow_self
    have factor : allCoeff e P (j+(n+3)) ≤ B*2^j := by
      dsimp [B]; nlinarith only [c,gr,b,Nat.mul_le_mul_left ((prefixSet e (n+2)).card+P) a]
    have cast : (allCoeff e P (j+(n+3)):ℝ) ≤ (B:ℝ)*2^j := by exact_mod_cast factor
    dsimp [g]
    calc _ ≤ ((B:ℝ)*2^j)*(1/10:ℝ)^(j+1) := mul_le_mul_of_nonneg_right cast (by positivity)
         _ = _ := by
           rw [pow_succ]
           have H : (2:ℝ)^j*(1/10:ℝ)^j=(1/5:ℝ)^j := by rw [←mul_pow]; norm_num
           linear_combination (B:ℝ)/10*H
  have su : Summable (fun j : ℕ => (B:ℝ)/10*(1/5:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/5) (by norm_num)).mul_left _
  have sg := Summable.of_nonneg_of_le (fun j => by dsimp [g]; positivity) le su
  rw [←tsum_mul_left,tsum_congr eq]
  calc _ ≤ ∑' j:ℕ, (B:ℝ)/10*(1/5:ℝ)^j := sg.tsum_le_tsum le su
       _ ≤ (B:ℝ) := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num; linarith only [show (0:ℝ)≤B by positivity]

/-- Finite support/holes inequality for the actual algebraic and digit-series
hypotheses. The number of inspected digit positions is N+4. -/
theorem sparse_root_triangle_budget (e : ℕ → Bool) (P t N : ℕ) (hP : 0<P)
    (root : 2*bitValue e+P = 10^t*Real.sqrt 2)
    (inf : ∀ K : ℕ, ∃ j ≥ K, e j = true) :
    let A := prefixSet e (N+4)
    18*N + 162*((range N).filter (fun j => coeff A P (j+4)=0)).card ≤
      ((A ×ˢ A).filter (fun p => p.1+p.2 ≤ N+4)).card + (P+199)*A.card+P+1 := by
  let A := prefixSet e (N+4)
  obtain ⟨C,hpos,rec,realize⟩ := real_carries e P t hP root inf
  have bound (i : ℕ) (hi : i ≤ N) : 10*C (i+1) = C (i+1+1)+coeff A P (i+4) := by
    rw [prefix_agree e P (i+4) (N+4) (by omega)]; exact rec (i+1)
  have init (hne : 3 ∉ exceptional A) : C 1 % 2=0 := by
    have even := even_coeff A P 3 hne
    rw [prefix_agree e P 3 (N+4) (by omega)] at even
    have H := rec 0
    change 10*C 0 = C 1+allCoeff e P 3 at H
    omega
  have res := budget_triangle A P N (fun j => C (j+1)) (fun j _ => hpos (j+1)) bound init
  have cap := carry_upper e P (N+2)
  rw [←realize (N+2)] at cap
  have cap' : C (N+2) ≤ A.card+P+1 := by exact_mod_cast cap
  change 18*N+162*((range N).filter (fun j => coeff A P (j+4)=0)).card ≤ ((A ×ˢ A).filter (fun p => p.1+p.2 ≤ N+4)).card + (P+199)*A.card+P+1
  change 18*N+162*((range N).filter (fun j => coeff A P (j+4)=0)).card ≤ ((A ×ˢ A).filter (fun p => p.1+p.2 ≤ N+4)).card + (P+198)*A.card+C (N+2) at res
  simp only [Nat.add_mul] at res ⊢
  omega

theorem sparse_root_budget (e : ℕ → Bool) (P t N : ℕ) (hP : 0<P)
    (root : 2*bitValue e+P = 10^t*Real.sqrt 2)
    (inf : ∀ K : ℕ, ∃ j ≥ K, e j = true) :
    let A := prefixSet e (N+4)
    18*N + 162*((range N).filter (fun j => coeff A P (j+4)=0)).card ≤
      A.card^2 + (P+199)*A.card+P+1 := by
  let A := prefixSet e (N+4)
  have h := sparse_root_triangle_budget e P t N hP root inf
  have cap := card_filter_le (A ×ˢ A) (fun p => p.1+p.2 ≤ N+4)
  rw [card_product,←pow_two] at cap
  apply h.trans
  change _ ≤ A.card^2 + (P+199)*A.card+P+1
  gcongr

/-- A finite square-root lower bound; dividing by sqrt N gives the
asymptotic lower coefficient sqrt(18) for the number of twos. -/
theorem sparse_root_count (e : ℕ → Bool) (P t N : ℕ) (hP : 0<P)
    (root : 2*bitValue e+P = 10^t*Real.sqrt 2)
    (inf : ∀ K : ℕ, ∃ j ≥ K, e j = true) :
    Real.sqrt (18*N) ≤ ((prefixSet e (N+4)).card+P+199 : ℕ) := by
  let A := prefixSet e (N+4)
  have h := sparse_root_budget e P t N hP root inf
  change 18*N + 162*_ ≤ A.card^2+(P+199)*A.card+P+1 at h
  have bound : 18*N ≤ (A.card+P+199)^2 := by nlinarith only [h,Nat.zero_le P,Nat.zero_le A.card]
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity,by exact_mod_cast bound⟩

end
end DecimalBlocks.SparseCarry
