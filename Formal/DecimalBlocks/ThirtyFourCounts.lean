import DecimalBlocks.ThirtyFourCarry
import DecimalBlocks.ThirtyFourMultiples
import DecimalBlocks.CarryAsymptotics

namespace DecimalBlocks.ThirtyFour

open Filter Finset
noncomputable section

/-- Number of decimal occurrences among the first n digits, indexed 0 through n-1. -/
def digitCount (x : ℝ) (d n : ℕ) : ℕ :=
  ((range n).filter (fun j => decimalDigit x j = d)).card

private theorem count_transfer (x y : ℝ) (L n cut : ℕ)
    (sync : ∀ j ≥ cut, decimalDigit x (j+1)=2 → decimalDigit y j=7) :
    ((range n).filter (fun j => decimalDigit x (L+j)=2)).card ≤
      digitCount y 7 (L+n) + (cut+1) := by
  classical
  let S := (range n).filter (fun j => decimalDigit x (L+j)=2)
  let late := S.filter (fun j => cut < L+j)
  have covers : S ⊆ range (cut+1) ∪ late := by
    intro j hj
    by_cases h : cut < L+j
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,h⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  have inj : late.card ≤ digitCount y 7 (L+n) := by
    apply card_le_card_of_injOn (fun j => L+j-1)
    · intro j hj
      obtain ⟨inS,after⟩ := mem_filter.mp (show j∈late from hj)
      obtain ⟨jbound,two⟩ := mem_filter.mp (show j∈S from inS)
      have := mem_range.mp jbound
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by omega),sync _ (by omega) ?_⟩
      rwa [show L+j-1+1=L+j by omega]
    · intro i hi j hj heq
      have h1 := (mem_filter.mp (show i∈late from hi)).2
      have h2 := (mem_filter.mp (show j∈late from hj)).2
      change L+i-1=L+j-1 at heq
      omega
  have h := (card_le_card covers).trans (card_union_le _ _)
  rw [card_range] at h
  change S.card ≤ _
  omega

/-- The five multiples have simultaneous digit-count lower bounds with the
same finite shift and additive loss for all prefix lengths. -/
theorem sqrt_two_sevens_finite (miss : ¬HasBlockMultiplier 10 1 34 7 (Real.sqrt 2)) :
    ∃ s K : ℕ, ∀ n m : ℕ, 35≤m → m≤39 →
      Real.sqrt (18*n) ≤ ((digitCount ((m:ℝ)*Real.sqrt 2) 7 (n+s)+K : ℕ) : ℝ) := by
  obtain ⟨L,count⟩ := sqrt_two_twos_count miss
  obtain ⟨cut,sync⟩ := synchronized_sevens _ (Real.sqrt_nonneg _) irrational_sqrt_two miss
  refine ⟨L+4,decimalPrefix (Real.sqrt 2) L+199+(cut+1),?_⟩
  intro n m lo hi
  apply (count n).trans
  apply Nat.cast_le.mpr
  have h := count_transfer (Real.sqrt 2) ((m:ℝ)*Real.sqrt 2) L (n+4) cut
    (fun j hj htwo => (sync j hj m (by omega) (by omega)).mpr ⟨lo,hi,htwo⟩)
  rw [show L+(n+4)=n+(L+4) by omega] at h
  omega

private theorem sqrt_add_bound {u v : ℝ} (hu : 0≤u) (hv : 0≤v) :
    Real.sqrt (u+v) ≤ Real.sqrt u + Real.sqrt v := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [Real.sq_sqrt hu,Real.sq_sqrt hv,
    mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]

/-- The look-ahead can be absorbed in one fixed additive loss for every
prefix length and all five multipliers. -/
theorem sqrt_two_sevens_additive (miss : ¬HasBlockMultiplier 10 1 34 7 (Real.sqrt 2)) :
    ∃ C : ℝ, ∀ n m : ℕ, 35≤m → m≤39 →
      Real.sqrt (18*(n:ℝ)) ≤ digitCount ((m:ℝ)*Real.sqrt 2) 7 n + C := by
  obtain ⟨s,K,h⟩ := sqrt_two_sevens_finite miss
  refine ⟨(K:ℝ) + Real.sqrt (18*(s:ℝ)),?_⟩
  intro n m lo hi
  by_cases hs : s≤n
  · let j := n-s
    have hj : j+s=n := Nat.sub_add_cancel hs
    have eq : (18:ℝ)*n=18*(j:ℝ)+18*(s:ℝ) := by exact_mod_cast
      (show 18*n=18*j+18*s by rw [←Nat.mul_add,hj])
    have hh := h j m lo hi
    rw [hj] at hh
    push_cast at hh
    rw [eq]
    have split := sqrt_add_bound (u:=18*(j:ℝ)) (v:=18*(s:ℝ)) (by positivity) (by positivity)
    linarith only [hh,split]
  · have before : (18:ℝ)*n≤18*(s:ℝ) := by exact_mod_cast (show 18*n≤18*s by omega)
    have hK := Nat.cast_nonneg (α:=ℝ) K
    have hC := Nat.cast_nonneg (α:=ℝ) (digitCount ((m:ℝ)*Real.sqrt 2) 7 n)
    linarith only [Real.sqrt_le_sqrt before,hK,hC]

/-- A shift and constant additive loss in a square-root budget do not
affect the asymptotic coefficient. -/
private theorem sqrt_asymptotic_of_shift_loss (a : ℕ → ℕ) (L s K : ℕ)
    (h : ∀ n : ℕ, Real.sqrt ((L*n : ℕ) : ℝ) ≤ ((a (n+s)+K : ℕ) : ℝ))
    (c : ℝ) (hc : c<Real.sqrt L) :
    ∀ᶠ n : ℕ in atTop, c*Real.sqrt n ≤ a n := by
  apply SparseCarry.eventually_sqrt_mul_le_of_shifted_budget a L (2*K) (K^2) s _ c hc
  intro n
  have hn := (Real.sqrt_le_iff.mp (h n)).2
  have NatB : L*n ≤ (a (n+s)+K)^2 := by exact_mod_cast hn
  nlinarith only [NatB]

/-- If the first 34 multiples fail, then for every c < sqrt 18 all five
multiples 35,...,39 contain at least c sqrt(N) sevens in every sufficiently
long prefix N. The same cutoff works for all five multiples. -/
theorem sqrt_two_sevens_eventually (miss : ¬HasBlockMultiplier 10 1 34 7 (Real.sqrt 2))
    (c : ℝ) (hc : c<Real.sqrt 18) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 35 ≤ m → m ≤ 39 →
      c*Real.sqrt n ≤ digitCount ((m:ℝ)*Real.sqrt 2) 7 n := by
  obtain ⟨s,K,h⟩ := sqrt_two_sevens_finite miss
  have each (m : ℕ) (lo : 35≤m) (hi : m≤39) :
      ∀ᶠ n : ℕ in atTop, c*Real.sqrt n ≤ digitCount ((m:ℝ)*Real.sqrt 2) 7 n := by
    apply sqrt_asymptotic_of_shift_loss _ 18 s K _ c (by simpa using hc)
    intro n
    simpa using h n m lo hi
  filter_upwards [each 35 (by decide) (by decide), each 36 (by decide) (by decide),
    each 37 (by decide) (by decide), each 38 (by decide) (by decide),
    each 39 (by decide) (by decide)] with n a b d e f
  intro m lo hi
  interval_cases m <;> assumption

end
end DecimalBlocks.ThirtyFour
