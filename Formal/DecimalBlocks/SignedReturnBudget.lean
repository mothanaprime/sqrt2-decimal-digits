import DecimalBlocks.ZeroPairBudget
import Mathlib.Tactic

namespace DecimalBlocks.SignedReturnBudget

open Finset ThirtyFour.ZeroPairs
noncomputable section

private theorem sum_cost (n : ℕ) (A : Finset ℕ) (a : ℕ → ℤ) (p : ℕ → ℕ)
    (B : ℝ) (cap : ∀ i∈A, |(a i:ℝ)| ≤ B) :
    energy n ((∑ i∈A, a i*10^(p i) : ℤ):ℝ) ≤ A.card*B/9 := by
  rw [Int.cast_sum]
  apply (energy_sum ..).trans
  calc _ ≤ ∑ _i∈A, B/9 := sum_le_sum (fun i hi => (shift_pow n _ _).trans
            ((energy_bound n _).trans (by linarith only [cap i hi])))
       _ = _ := by simp; ring

/-- Cost of a quadratic polynomial on a signed sparse decimal integer. -/
theorem quadratic_cost (n N : ℕ) (A : Finset ℕ) (a : ℕ → ℤ) (p : ℕ → ℕ)
    (q l : ℤ) (B : ℝ) (cap : ∀ i∈A, |(a i:ℝ)| ≤ B) :
    let T : ℤ := ∑ i∈A, a i*10^(p i)
    energy n ((q*T^2+l*10^N*T:ℤ):ℝ) ≤
      ((A.card:ℝ)^2* |(q:ℝ)| *B^2 + A.card* |(l:ℝ)| *B)/9 := by
  let T : ℤ := ∑ i∈A, a i*10^(p i)
  have lin : l*10^N*T = ∑ i∈A,(l*a i)*10^(N+p i) := by
    dsimp [T]; rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; rw [pow_add]; ring
  have hl := sum_cost n A (fun i => l*a i) (fun i => N+p i) (|(l:ℝ)| *B)
    (fun i hi => by push_cast; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cap i hi) (abs_nonneg _))
  have sq : q*T^2 = ∑ i∈A,∑ j∈A,(q*a i*a j)*10^(p i+p j) := by
    dsimp [T]; rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl; intro i hi; rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl; intro j hj; rw [pow_add]; ring
  have hc (i : ℕ) (hi : i∈A) (j : ℕ) (hj : j∈A) :
      |((q*a i*a j:ℤ):ℝ)| ≤ |(q:ℝ)| *B^2 := by
    push_cast; rw [abs_mul,abs_mul,pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (cap i hi) (cap j hj) (abs_nonneg _)
      ((abs_nonneg _).trans (cap i hi))) (abs_nonneg _)
  have hsq : energy n ((q*T^2:ℤ):ℝ) ≤ A.card*(A.card*(|(q:ℝ)| *B^2)/9) := by
    rw [sq,Int.cast_sum]; apply (energy_sum ..).trans
    calc _ ≤ ∑ _i∈A, ((A.card:ℝ)*(|(q:ℝ)| *B^2)/9) :=
               sum_le_sum fun i hi => sum_cost n A _ _ _ (hc i hi)
         _ = _ := by simp
  change energy n (((q*T^2)+(l*10^N*T):ℤ):ℝ) ≤ _
  rw [Int.cast_add]
  apply (energy_add ..).trans
  rw [lin]
  linarith only [hl,hsq]

/-- A nonterminating constant term in a quadratic equation forces many signed
places in any decimal approximation accurate to one unit of its last place. -/
theorem residue_budget (y : ℝ) (q l J : ℤ) (poly : (q:ℝ)*y^2+l*y=J-5/9)
    (N : ℕ) (A : Finset ℕ) (a : ℕ → ℤ) (p : ℕ → ℕ) (B : ℝ)
    (cap : ∀ i∈A, |(a i:ℝ)| ≤ B)
    (near : |10^N*y-((∑ i∈A, a i*10^(p i):ℤ):ℝ)| ≤ 1) :
    4*(N:ℝ) ≤ (A.card:ℝ)^2* |(q:ℝ)| *B^2+A.card* |(l:ℝ)| *B+ |(q:ℝ)| *(2* |y|+1)+ |(l:ℝ)| := by
  let T : ℤ := ∑ i∈A, a i*10^(p i)
  let Z : ℤ := q*T^2+l*10^N*T
  let X := (10:ℝ)^N
  have x1 : 1≤X := one_le_pow₀ (by norm_num)
  have xp : 0<X := by linarith
  have ne : |X*y-(T:ℝ)|≤1 := near
  have ty : |(T:ℝ)/X-y| ≤ 1 := by
    have eq : (T:ℝ)/X-y = -((X*y-T)/X) := by field_simp
    rw [eq,abs_neg,abs_div,abs_of_pos xp,div_le_one xp]
    exact ne.trans x1
  have tb : |(T:ℝ)/X| ≤ |y|+1 := by
    have u := abs_add_le ((T:ℝ)/X-y) y
    rw [sub_add_cancel] at u; linarith
  have est : |(q:ℝ)*(y+(T:ℝ)/X)+l| ≤ |(q:ℝ)| *(2* |y|+1)+ |(l:ℝ)| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have h := abs_add_le y ((T:ℝ)/X)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [h,tb]) (abs_nonneg _)) _
  have inv : (1/10:ℝ)^N=1/X := by dsimp [X]; rw [div_pow,one_pow]
  have id : ((J:ℝ)-5/9)*10^N-(Z:ℝ)*(1/10:ℝ)^N =
      (X*y-T)*((q:ℝ)*(y+(T:ℝ)/X)+l) := by
    rw [←poly,inv]; change _*X-(Z:ℝ)*(1/X)=_
    dsimp only [Z]; push_cast; change _*X-(_+_*X*_)*(1/X)=_
    field_simp; ring
  have e : |((J:ℝ)-5/9)*10^N-(Z:ℝ)*(1/10:ℝ)^N| ≤ |(q:ℝ)| *(2* |y|+1)+ |(l:ℝ)| := by
    rw [id,abs_mul]
    simpa using mul_le_mul ne est (abs_nonneg _) zero_le_one
  have low := lower_energy J N (Z:ℝ) _ e
  have high := quadratic_cost (N+N) N A a p q l B cap
  change energy (N+N) (Z:ℝ) ≤ _ at high
  linarith only [low,high]

end
end DecimalBlocks.SignedReturnBudget
