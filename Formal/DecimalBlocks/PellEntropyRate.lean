import DecimalBlocks.QuadraticEntropy
import DecimalBlocks.AffineEntropy

namespace DecimalBlocks.QuadraticEntropy

open Finset Filter AffineEntropy SingleOrbitLanguage
open scoped Topology

theorem observed_le_count {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) (N k : ℕ) :
    ((range N).image (fun i => radixBlock 10 i k x)).card ≤ count x 0 k := by
  classical
  let words := tailWords (realDigitStream x) 0 k
  let labels := words.image (fun w => (wordValue w : ℤ))
  have sub : (range N).image (fun i => radixBlock 10 i k x) ⊆ labels := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨wordAt (realDigitStream x) k i, ?_,wordValue_digits x h₀ i k⟩
    exact mem_filter.mpr ⟨mem_univ _,i,Nat.zero_le i,rfl⟩
  have noPrefix : Int.fract x = x := by
    rw [Int.fract,Int.floor_eq_zero_iff.mpr ⟨h₀,h₁⟩]; simp
  rw [count,noPrefix]
  exact (card_le_card sub).trans card_image_le

/-- A power saving in ordered modular near-collisions on any unbounded scale
sequence gives a numerical lower bound for the actual shifted root's entropy. -/
theorem entropy_of_pell_saving (k : ℕ → ℕ) (go : Tendsto k atTop atTop)
    (p q : ℕ → ℤ) (η K : ℝ) (hK : 0 < K)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (pell : ∀ i, p i ^ 2 + 1 = 2 * q i ^ 2)
    (scale : ∀ i, (10:ℝ)^(10^(k i)+k i) ≤ (q i:ℝ)^2)
    (saving : ∀ᶠ i in atTop,
      ((closePairs (p i) (q i) (10^k i) (k i)).card : ℝ) ≤
        K * ((10:ℝ)^k i)^(2-η)) :
    η * Real.log 10 ≤ entropy (Real.sqrt 2 - 7/9) := by
  let x := Real.sqrt 2 - 7/9
  have sqrtSquare := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have sqrtNonneg := Real.sqrt_nonneg (2:ℝ)
  have low : 0≤x := by dsimp [x]; nlinarith
  have high : x<1 := by dsimp [x]; nlinarith
  have lim := ((entropy_limit x).comp go).add
    ((tendsto_const_div_atTop_nhds_zero_nat (Real.log K)).comp go)
  rw [add_zero] at lim
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [saving, go.eventually (eventually_gt_atTop (0:ℕ))] with i bound hk
  let n := k i
  let W := count x 0 n
  let C := (closePairs (p i) (q i) (10^n) n).card
  have obs := pell_word_bound (p i) (q i) (hp i) (hq i) (pell i) (10^n) n (scale i)
  have natBound : (10^n : ℕ)^2 ≤ W*C :=
    obs.trans (Nat.mul_le_mul_right _ (observed_le_count low high _ _))
  have realBound : ((10:ℝ)^n)^2 ≤ (W:ℝ)*C := by exact_mod_cast natBound
  have all := realBound.trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg W))
  have pos : 0 < (W:ℝ) := by
    by_contra! nz
    have zero := le_antisymm nz (Nat.cast_nonneg W)
    rw [zero,zero_mul] at all
    exact (not_le_of_gt (by positivity)) all
  have logged := Real.log_le_log (by positivity) all
  rw [Real.log_pow,Real.log_pow,Real.log_mul pos.ne' (by positivity),
    Real.log_mul hK.ne' (by positivity),Real.log_rpow (by positivity),Real.log_pow] at logged
  have nr : (0:ℝ) < n := by exact_mod_cast hk
  change η * Real.log 10 ≤ Real.log (W:ℝ) / n + Real.log K / n
  rw [←add_div,le_div_iff₀ nr]
  push_cast at logged
  linarith only [logged]

end DecimalBlocks.QuadraticEntropy
