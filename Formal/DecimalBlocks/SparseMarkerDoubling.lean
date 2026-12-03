import DecimalBlocks.WordValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

namespace DecimalBlocks.SparseMarkerDoubling

/-- No carries can occur when adding two marker words. -/
theorem wordValue_add_small (n : ℕ) (u v : Fin n → Fin 10)
    (h : ∀ j, (u j).val + (v j).val < 10) :
    wordValue u + wordValue v =
      wordValue (fun j => ⟨(u j).val + (v j).val, h j⟩) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wordValue]
    have hf := ih (fun j => u j.castSucc) (fun j => v j.castSucc) (fun j => h j.castSucc)
    omega

private theorem value_lt_pow (n : ℕ) (u : Fin n → Fin 10) : wordValue u < 10^n := by
  induction n with
  | zero => simp [wordValue]
  | succ n ih =>
    simp only [wordValue, pow_succ]
    have hf := ih (fun j => u j.castSucc)
    have hl := (u (Fin.last n)).isLt
    omega

def markerSupport {n : ℕ} (u : Fin n → Fin 10) : Finset (Fin n) :=
  Finset.univ.filter fun j => (u j).val ≠ 0

/-- The actual sum modulo 10^n determines the union of marker supports. -/
theorem union_of_modular_sum {n : ℕ} (u v w z : Fin n → Fin 10)
    (hu : ∀ j, (u j).val + (v j).val < 10)
    (hw : ∀ j, (w j).val + (z j).val < 10)
    (eq : (wordValue u + wordValue v) % 10^n = (wordValue w + wordValue z) % 10^n) :
    markerSupport u ∪ markerSupport v = markerSupport w ∪ markerSupport z := by
  rw [wordValue_add_small n u v hu, wordValue_add_small n w z hw,
      Nat.mod_eq_of_lt (value_lt_pow _ _), Nat.mod_eq_of_lt (value_lt_pow _ _)] at eq
  have digitEq := wordValue_injective n eq
  ext j
  have dj := congrArg Fin.val (congrFun digitEq j)
  simp only [markerSupport, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  change (u j).val + (v j).val = (w j).val + (z j).val at dj
  omega

/-- Uniform fibre bound when each word carries at most two markers and a pair
label determines the union of the two supports. -/
theorem card_pairs_le {ι W κ : Type*} [Fintype W] [DecidableEq κ] [DecidableEq ι]
    (supp : W → Finset ι) (inj : Function.Injective supp)
    (small : ∀ w, (supp w).card ≤ 2) (label : W × W → κ)
    (recover : ∀ x y, label x = label y →
      supp x.1 ∪ supp x.2 = supp y.1 ∪ supp y.2) :
    Fintype.card W ^ 2 ≤ 256 * (Finset.univ.image label).card := by
  classical
  have fibers : ∀ b ∈ Finset.univ.image label,
      (Finset.univ.filter (fun y => label y = b)).card ≤ 256 := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
    let U := supp x.1 ∪ supp x.2
    have hu : U.card ≤ 4 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (small _) (small _))
    let f := fun y : W × W => (supp y.1, supp y.2)
    calc
      _ ≤ (U.powerset ×ˢ U.powerset).card := by
        apply Finset.card_le_card_of_injOn f
        · intro y hy
          have eq := recover y x (Finset.mem_filter.mp hy).2
          change supp y.1 ∪ supp y.2 = U at eq
          rw [← eq]
          exact Finset.mem_product.mpr
            ⟨Finset.mem_powerset.mpr Finset.subset_union_left,
             Finset.mem_powerset.mpr Finset.subset_union_right⟩
        · intro a _ b _ h
          exact Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))
      _ = 2 ^ U.card * 2 ^ U.card := by simp
      _ ≤ 2 ^ 4 * 2 ^ 4 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hu)
                                (Nat.pow_le_pow_right (by decide) hu)
      _ = 256 := by decide
  simpa [pow_two] using Finset.card_le_mul_card_image Finset.univ 256 fibers

/-- Concrete form for decimal words. Pairs are labelled by addition of their
usual decimal values in the cyclic group of order 10^n. -/
theorem card_pairs_decimal {n : ℕ} {W : Type*} [Fintype W] (word : W → Fin n → Fin 10)
    (inj : Function.Injective (fun w => markerSupport (word w)))
    (small : ∀ w, (markerSupport (word w)).card ≤ 2)
    (digit : ∀ w j, ((word w) j).val ≤ 2) :
    Fintype.card W ^ 2 ≤ 256 *
      (Finset.univ.image (fun p : W × W =>
        (wordValue (word p.1) + wordValue (word p.2)) % 10^n)).card := by
  apply card_pairs_le (fun w => markerSupport (word w)) inj small
  intro x y heq
  apply union_of_modular_sum _ _ _ _ _ _ heq
  · intro j
    have a := digit x.1 j
    have b := digit x.2 j
    omega
  · intro j
    have a := digit y.1 j
    have b := digit y.2 j
    omega

/-- Distinct reduced fractions with the indicated numerator and denominator
divisibility have determinants divisible by the product of those divisors. -/
theorem scaled_determinant {s t u v u' v' : ℤ} :
    (t*u)*(s*v') - (t*u')*(s*v) = (s*t)*(u*v' - u'*v) := by ring

end DecimalBlocks.SparseMarkerDoubling
