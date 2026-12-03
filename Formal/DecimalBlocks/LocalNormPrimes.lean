import DecimalBlocks.PrimeStrideNormOverlap
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol

namespace DecimalBlocks.LocalNormPrimes

/-- Two representations by the same signed square class give this relation
on signed cross-products, including the factor 2 at the ramified place. -/
theorem squareclass_difference {a b y a' b' y' s : ℤ}
    (h : a^2 - 2*b^2 = s*y^2) (h' : a'^2 - 2*b'^2 = s*y'^2) :
    (a*y'-a'*y)*(a*y'+a'*y) = 2*((b*y')^2-(b'*y)^2) := by
  linear_combination y'^2*h - y^2*h'

/-- On a fixed 2- and 5-adic orientation, the complete decimal modulus
survives cancellation in the difference of two squares. -/
theorem same_branch_divides (u v : ℤ) (n : ℕ)
    (square : 2*(10:ℤ)^n ∣ (u-v)*(u+v))
    (odd : ¬ (2:ℤ) ∣ u) (unit5 : ¬ (5:ℤ) ∣ u)
    (two : (4:ℤ) ∣ u-v) (five : (5:ℤ) ∣ u-v) :
    (10:ℤ)^n ∣ u-v := by
  let c := (u+v)/2
  have hc : u+v=2*c := by dsimp [c]; omega
  have hc2 : ¬ (2:ℤ) ∣ c := by omega
  have hc5 : ¬ (5:ℤ) ∣ c := by omega
  have hcUnit : IsCoprime (10:ℤ) c := by
    have cases : c%10=1 ∨ c%10=3 ∨ c%10=7 ∨ c%10=9 := by omega
    rcases cases with h|h|h|h
    · exact ⟨-(c/10), 1, by omega⟩
    · exact ⟨-2-7*(c/10), 7, by omega⟩
    · exact ⟨-2-3*(c/10), 3, by omega⟩
    · exact ⟨-8-9*(c/10), 9, by omega⟩
  have prod : (10:ℤ)^n ∣ c*(u-v) := by
    obtain ⟨z,hz⟩ := square
    refine ⟨z,?_⟩
    rw [hc] at hz
    nlinarith only [hz]
  exact (hcUnit.pow_left).dvd_of_dvd_mul_left prod

/-- Completely reduced rows of a signed square class in the same two local
branches have equal rational slopes whenever the cross-products are small.
The exponents 2*I arise from the exact square on the decimal denominator. -/
theorem squareclass_slope_equal {a b y a' b' y' s : ℤ} {I : ℕ}
    (h : a^2-2*b^2=s*y^2) (h' : a'^2-2*b'^2=s*y'^2)
    (hb : (10:ℤ)^I ∣ b) (hb' : (10:ℤ)^I ∣ b')
    (odd : ¬(2:ℤ) ∣ a*y') (unit5 : ¬(5:ℤ) ∣ a*y')
    (two : (4:ℤ) ∣ a*y'-a'*y) (five : (5:ℤ) ∣ a*y'-a'*y)
    (small : (a*y'-a'*y).natAbs < 10^(2*I)) : a*y'=a'*y := by
  have divis : 2*(10:ℤ)^(2*I) ∣ (a*y'-a'*y)*(a*y'+a'*y) := by
    obtain ⟨c,hc⟩ := hb
    obtain ⟨c',hc'⟩ := hb'
    refine ⟨(c*y')^2-(c'*y)^2,?_⟩
    rw [squareclass_difference h h', hc, hc', Nat.mul_comm 2 I, pow_mul]
    ring
  have d := same_branch_divides _ _ _ divis odd unit5 two five
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d
  rw [Int.natAbs_pow]
  exact small

/-- Among three rows of one square class, after the common orientation at
2 has been chosen, two have exactly the same rational slope. This is the
two-per-block conclusion in its arithmetic form. -/
theorem three_rows_repeat_slope {a b y : Fin 3 → ℤ} {s : ℤ} {I : ℕ} (hI : 0 < I)
    (hn : ∀ j, a j^2 - 2*b j^2 = s*y j^2)
    (hb : ∀ j, (10:ℤ)^I ∣ b j)
    (ha2 : ∀ j, ¬(2:ℤ) ∣ a j) (hy2 : ∀ j, ¬(2:ℤ) ∣ y j)
    (ha5 : ∀ j, ¬(5:ℤ) ∣ a j) (hy5 : ∀ j, ¬(5:ℤ) ∣ y j)
    (orient : ∀ j, (4:ℤ) ∣ a j - y j)
    (small : ∀ i j, (a i*y j-a j*y i).natAbs < 10^(2*I)) :
    ∃ i j, i < j ∧ a i*y j = a j*y i := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let root (i : Fin 3) : ZMod 5 := (a i : ZMod 5) / (y i : ZMod 5)
  have yunit (i : Fin 3) : (y i : ZMod 5) ≠ 0 :=
    fun hz => hy5 i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hz)
  have root_sq (i : Fin 3) : (root i)^2 = (s : ZMod 5) := by
    have bzero : (b i : ZMod 5) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr
      exact dvd_trans (show (5:ℤ) ∣ 10 by norm_num)
        (dvd_trans (dvd_pow_self _ (by omega : I ≠ 0)) (hb i))
    have heq := congrArg (fun z : ℤ => (z : ZMod 5)) (hn i)
    push_cast at heq
    simp only [bzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero] at heq
    dsimp [root]
    rw [div_pow, div_eq_iff (pow_ne_zero _ (yunit i))]
    exact heq
  have equal_roots : root 0 = root 1 ∨ root 0 = root 2 ∨ root 1 = root 2 := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((root_sq 0).trans (root_sq 1).symm) with e|e
    · exact Or.inl e
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((root_sq 0).trans (root_sq 2).symm) with f|f
    · exact Or.inr (Or.inl f)
    · exact Or.inr (Or.inr (neg_inj.mp (e.symm.trans f)))
  have matchSlope (i j : Fin 3) (e : root i = root j) : a i*y j = a j*y i := by
    have eq5 := (div_eq_div_iff (yunit i) (yunit j)).mp e
    have five : (5:ℤ) ∣ a i*y j-a j*y i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact sub_eq_zero.mpr eq5
    have two : (4:ℤ) ∣ a i*y j-a j*y i := by
      rw [show a i*y j-a j*y i = (a i-y i)*y j-(a j-y j)*y i by ring]
      exact dvd_sub (dvd_mul_of_dvd_left (orient i) _) (dvd_mul_of_dvd_left (orient j) _)
    apply squareclass_slope_equal (hn i) (hn j) (hb i) (hb j) _ _ two five (small i j)
    · exact fun h => ((show Prime (2:ℤ) by norm_num).dvd_mul.mp h).elim (ha2 i) (hy2 j)
    · exact fun h => ((show Prime (5:ℤ) by norm_num).dvd_mul.mp h).elim (ha5 i) (hy5 j)
  rcases equal_roots with e|e|e
  · exact ⟨0,1,by decide,matchSlope 0 1 e⟩
  · exact ⟨0,2,by decide,matchSlope 0 2 e⟩
  · exact ⟨1,2,by decide,matchSlope 1 2 e⟩

open scoped NumberTheorySymbols

/-- For a negative candidate odd kernel -n, choosing a stride with
n dividing 10*G+9 forces the reversed Jacobi symbol to be negative. -/
theorem forbidden_negative_jacobi {n G : ℕ} (n8 : n%8=7)
    (n5 : n%5=1 ∨ n%5=4) (unit3 : (3:ℤ).gcd n=1)
    (g4 : G%4=3) (stride : (n:ℤ) ∣ 10*(G:ℤ)+9) :
    J(-(n:ℤ) | G) = -1 := by
  have oddn : Odd n := Nat.odd_iff.mpr (by omega)
  have oddg : Odd G := Nat.odd_iff.mpr (by omega)
  have n4 : n%4=3 := by omega
  have ten : J(10 | n) = 1 := by
    rw [jacobiSym.mod_right 10 oddn]
    change J(10 | n % 40) = 1
    have cs : n%40=31 ∨ n%40=39 := by omega
    rcases cs with h|h <;> rw [h] <;> norm_num
  have minus : J(-9 | n) = -1 := by
    rw [show (-9:ℤ) = (-1)*3^2 by norm_num, jacobiSym.mul_left,
      jacobiSym.sq_one' unit3, mul_one, jacobiSym.at_neg_one oddn,
      ZMod.χ₄_nat_three_mod_four n4]
  have congruence : Int.ModEq (n:ℤ) (10*(G:ℤ)) (-9) := by
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨z,hz⟩ := stride
    exact ⟨-z, by linarith⟩
  have opposite := jacobiSym.mod_left' congruence
  rw [jacobiSym.mul_left, ten, one_mul, minus] at opposite
  rw [jacobiSym.neg _ oddg, ZMod.χ₄_nat_three_mod_four g4,
    jacobiSym.quadratic_reciprocity_three_mod_four n4 g4, opposite]
  norm_num

/-- The stride class 2 reduces the symbol for a prospective positive
kernel to that of 11. The condition on `G` means `G ≡ 99 (mod n)`. -/
theorem stride_two_positive_jacobi {n G : ℕ} (n4 : n % 4 = 1)
    (oddG : Odd G) (unit3 : (3:ℤ).gcd n = 1)
    (stride : Int.ModEq (n:ℤ) G 99) : J((n:ℤ) | G) = J(11 | n) := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four n4 oddG, jacobiSym.mod_left' stride,
    show (99:ℤ) = 3^2*11 by norm_num, jacobiSym.mul_left, jacobiSym.sq_one' unit3, one_mul]

/-- A negative Jacobi symbol excludes a fully reduced quadratic norm row
on every denominator divisible by the common repunit. -/
theorem no_row {p b y s : ℤ} {G : ℕ}
    (reduced : p.gcd G = 1) (den : (G:ℤ) ∣ b)
    (symbol : J(s | G) = -1) :
    p^2-2*b^2 ≠ s*y^2 := by
  intro hit
  have congruence : Int.ModEq (G:ℤ) (p^2) (s*y^2) := by
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨c,hc⟩ := den
    refine ⟨-2*c*b, ?_⟩
    linear_combination -hit - 2*b*hc
  have same := jacobiSym.mod_left' congruence
  rw [jacobiSym.sq_one' reduced, jacobiSym.mul_left, symbol,
    jacobiSym.pow_left] at same
  nlinarith only [same,sq_nonneg (J(y | G))]

/-- A concrete common stride simultaneously excludes the signed kernel -71
at all candidate lags. The denominator hypotheses follow from full reduction
and divisibility by the stride repunit. -/
theorem no_negative_seventy_one {q : ℕ} {p b y : ℤ} (hq : 2 ≤ q)
    (stride : 35 ∣ q+1) (reduced : p.gcd ((10^q-1 : ℕ) : ℤ) = 1)
    (den : ((10^q-1 : ℕ) : ℤ) ∣ b) : p^2-2*b^2 ≠ -71*y^2 := by
  apply no_row reduced den
  apply forbidden_negative_jacobi (n:=71) (by decide) (by decide) (by decide)
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hq
    rw [ht, pow_add]
    norm_num
    have size : 0 < (10:ℕ)^t := by positivity
    omega
  · have base : (71:ℤ) ∣ (10:ℤ)^35-1 := by decide
    obtain ⟨t, ht⟩ := stride
    have powDiv := sub_one_dvd_pow_sub_one ((10:ℤ)^35) t
    rw [← pow_mul, ← ht, pow_succ] at powDiv
    have hpos : 1 ≤ (10:ℕ)^q := Nat.succ_le_iff.mpr (by positivity)
    rw [Nat.cast_sub hpos]
    push_cast
    convert base.trans powDiv using 1
    ring

end DecimalBlocks.LocalNormPrimes
