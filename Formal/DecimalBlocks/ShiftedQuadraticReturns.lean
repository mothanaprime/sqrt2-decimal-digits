import DecimalBlocks.SignedReturnBudget

namespace DecimalBlocks.ShiftedQuadraticReturns

open Finset
noncomputable section

/-- Rational translate targeting the repeating decimal .777… in the original orbit. -/
def beta : ℝ := Real.sqrt 2 - 7 / 9

private def y : ℝ := 11 * beta

/-- An open return of the decimal shift to the integers at radius 9/20. -/
def hit (n : ℕ) : Prop := ∃ k : ℤ, |(10:ℝ)^n * beta - k| < 9 / 20

/-- Number of returns in positions 0 through N-1. -/
def hitCount (N : ℕ) : ℕ := by
  classical
  exact ((range N).filter hit).card

private def u (n : ℕ) : ℤ := ⌊(10:ℝ)^n * y + 1 / 2⌋

private theorem rounding (n : ℕ) : |(10:ℝ)^n * y - u n| ≤ 1/2 := by
  have lo := Int.floor_le ((10:ℝ)^n * y + 1/2)
  have hi := Int.lt_floor_add_one ((10:ℝ)^n * y + 1/2)
  apply abs_le.mpr
  constructor <;> dsimp [u] <;> linarith

private theorem beta_irr : Irrational beta := by
  convert irrational_sqrt_two.sub_ratCast (7/9 : ℚ) using 1
  norm_num [beta]

private theorem close_round {x : ℝ} (k : ℤ) (h : |x-k| < 1/2) :
    ⌊x + 1/2⌋ = k := by
  rcases abs_lt.mp h with ⟨h1,h2⟩
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith

private theorem no_carry (n : ℕ) (h0 : ¬hit n) (h1 : ¬hit (n+1)) :
    u (n+1) = 10 * u n := by
  let x := (10:ℝ)^n * beta
  let p : ℤ := ⌊x⌋
  have irr : Irrational x := by
    have h := beta_irr.natCast_mul (m:=10^n) (by positivity)
    simpa [x] using h
  have safe (k : ℤ) : 9/20 ≤ |x-k| := le_of_not_gt fun h => h0 ⟨k,h⟩
  have mid : 9/20 ≤ |10*x-((10*p+5:ℤ):ℝ)| := by
    apply le_of_not_gt
    intro h
    apply h1
    refine ⟨10*p+5, ?_⟩
    simpa [x,pow_succ,mul_assoc,mul_comm,mul_left_comm] using h
  have l0 : (p:ℝ) ≤ x := Int.floor_le x
  have u0 : x < (p:ℝ)+1 := Int.lt_floor_add_one x
  have left : (p:ℝ)+9/20 < x := by
    have b := safe p
    rw [abs_of_nonneg (by linarith)] at b
    apply lt_of_le_of_ne (by linarith)
    intro h
    apply irr.ne_rat ((p:ℚ)+9/20)
    push_cast
    linarith
  have right : x < (p:ℝ)+11/20 := by
    have b := safe (p+1)
    push_cast at b
    rw [abs_of_nonpos (by linarith)] at b
    apply lt_of_le_of_ne (by linarith)
    intro h
    apply irr.ne_rat ((p:ℚ)+11/20)
    push_cast
    linarith
  push_cast at mid
  obtain ⟨k,hk⟩ : ∃ k : ℤ, |11*x-k| < 1/20 := by
    by_cases hl : 10*x ≤ 10*(p:ℝ)+5
    · rw [abs_of_nonpos (by linarith)] at mid
      refine ⟨11*p+5, ?_⟩
      push_cast
      apply abs_lt.mpr
      constructor <;> linarith
    · rw [abs_of_nonneg (by linarith)] at mid
      refine ⟨11*p+6, ?_⟩
      push_cast
      apply abs_lt.mpr
      constructor <;> linarith
  have e0 : (10:ℝ)^n*y = 11*x := by dsimp [x,y]; ring
  have e1 : (10:ℝ)^(n+1)*y = 10*(11*x) := by rw [pow_succ,←e0]; ring
  have a : u n = k := by
    dsimp [u]
    rw [e0]
    exact close_round k (by linarith)
  rw [a]
  dsimp [u]
  rw [e1]
  apply close_round
  push_cast
  rcases abs_lt.mp hk with ⟨_,_⟩
  apply abs_lt.mpr
  constructor <;> linarith

private def digit : ℕ → ℤ
  | 0 => u 0
  | n+1 => u (n+1) - 10*u n

private theorem y_range : 0 ≤ y ∧ y ≤ 15/2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn := Real.sqrt_nonneg (2:ℝ)
  dsimp [y,beta]
  constructor <;> nlinarith

private theorem digit_bound (n : ℕ) : |(digit n : ℝ)| ≤ 8 := by
  cases n with
  | zero =>
    have h := rounding 0
    simp only [pow_zero,one_mul] at h
    rcases abs_le.mp h with ⟨h1,h2⟩
    rcases y_range with ⟨_,_⟩
    apply abs_le.mpr
    constructor <;> change _ ≤ _ <;> dsimp only [digit] <;> linarith
  | succ n =>
    rcases abs_le.mp (rounding n) with ⟨h1,h2⟩
    rcases abs_le.mp (rounding (n+1)) with ⟨h3,h4⟩
    rw [pow_succ] at h3 h4
    dsimp only [digit]
    push_cast
    apply abs_le.mpr
    constructor <;> linarith

private theorem telescope (N : ℕ) :
    (∑ i∈range (N+1), digit i * 10^(N-i)) = u N := by
  induction N with
  | zero => simp [digit]
  | succ N ih =>
    rw [sum_range_succ]
    have h : (∑ i∈range (N+1),digit i * 10^(N+1-i)) =
        10*(∑ i∈range (N+1),digit i * 10^(N-i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [show N+1-i=(N-i)+1 by omega,pow_succ]
      ring
    rw [h,ih]
    simp [digit]

/-- An explicit square-root lower bound for returns at radius 9/20.
The two carry endpoints add at most two signed terms per hit. -/
theorem shifted_quadratic_hit_budget (N : ℕ) :
    4*(N:ℝ) ≤ 1152*(1+2*(hitCount (N+1):ℝ))^2 +
      2464*(1+2*(hitCount (N+1):ℝ)) + 596 := by
  classical
  let S := (range (N+1)).filter hit
  let A := (range (N+1)).filter (fun i => digit i ≠ 0)
  have sub : A ⊆ insert 0 (S ∪ S.image (fun i => i+1)) := by
    intro i hi
    obtain ⟨inR,nz⟩ := mem_filter.mp hi
    cases i with
    | zero => simp
    | succ n =>
      apply mem_insert_of_mem
      apply mem_union.mpr
      by_cases hn : hit n
      · right
        apply mem_image.mpr
        exact ⟨n,mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp inR; omega),hn⟩,rfl⟩
      · left
        apply mem_filter.mpr
        refine ⟨inR,?_⟩
        by_contra hn1
        exact nz (sub_eq_zero.mpr (no_carry n hn hn1))
  have card : A.card ≤ 1+2*hitCount (N+1) := by
    have h0 := card_le_card sub
    have h1 := card_insert_le 0 (S ∪ S.image (fun i => i+1))
    have h2 := card_union_le S (S.image (fun i => i+1))
    have h3 : (S.image (fun i => i+1)).card ≤ S.card := card_image_le
    change A.card ≤ 1+2*S.card
    omega
  have sumA : (∑ i∈A, digit i * 10^(N-i)) = u N := by
    rw [←telescope N]
    apply sum_subset (filter_subset ..)
    intro i hi ho
    have hz : digit i = 0 := by
      by_contra hn
      exact ho (mem_filter.mpr ⟨hi,hn⟩)
    simp [hz]
  have poly : (18:ℝ)*y^2+(308:ℤ)*y=(3039:ℤ)-5/9 := by
    dsimp [y,beta]
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    norm_num
    nlinarith
  have h := SignedReturnBudget.residue_budget y 18 308 3039 poly N A digit
    (fun i => N-i) 8 (fun i _ => digit_bound i) (by
      rw [sumA]
      exact (rounding N).trans (by norm_num))
  norm_num at h
  have cardr : (A.card : ℝ) ≤ 1+2*(hitCount (N+1):ℝ) := by exact_mod_cast card
  have cardsq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤A.card) cardr 2
  rcases y_range with ⟨ly,hy⟩
  rw [abs_of_nonneg ly] at h
  linarith only [h,hy,cardr,cardsq]

/-- An explicit lower bound on the number of actual integer returns of the fixed orbit. -/
theorem shifted_quadratic_hit_lower (N : ℕ) :
    (Real.sqrt N - 33)/66 ≤ (hitCount (N+1):ℝ) := by
  let U : ℝ := 1 + 2*(hitCount (N+1):ℝ)
  have h := shifted_quadratic_hit_budget N
  change 4*(N:ℝ) ≤ 1152*U^2+2464*U+596 at h
  have u1 : 1 ≤ U := le_add_of_nonneg_right (by positivity)
  have u0 : 0 ≤ U := by linarith
  have usq : U ≤ U^2 := by nlinarith only [mul_le_mul_of_nonneg_right u1 u0]
  have e : Real.sqrt N ≤ 33*U := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [h,u1,usq]
  dsimp [U] at e
  linarith only [e]

end
end DecimalBlocks.ShiftedQuadraticReturns
