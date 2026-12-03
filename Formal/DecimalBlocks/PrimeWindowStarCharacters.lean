import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowStarCharacters

theorem parent_difference {R : Type*} [CommRing R] (p Q μ A B : R) :
    (p+μ*A)^2-2*(Q+μ*B)^2-(p^2-2*Q^2) =
    μ*(2*(A*p-2*B*Q)+μ*(A^2-2*B^2)) := by ring

/-- The residual mixed coefficient is a unit at every odd split chord prime
which is distinct from the true parent prime. -/
theorem mixed_coefficient_ne_zero {K : Type*} [Field K] {A B p Q : K}
    (h₂ : (2:K) ≠ 0) (hB : B ≠ 0) (hR : A^2=2*B^2)
    (hp : p^2-2*Q^2 ≠ 0) : A*p-2*B*Q ≠ 0 := by
  intro h
  have hsq := congrArg (fun x : K => x^2) (sub_eq_zero.mp h)
  have hzero : 2*B^2*(p^2-2*Q^2)=0 := by linear_combination hsq - p^2*hR
  exact (mul_ne_zero (mul_ne_zero h₂ (pow_ne_zero _ hB)) hp) hzero

theorem valuation_of_parent_difference {h : ℕ} [Fact h.Prime] {F G μ C : ℤ}
    (hx : F-G=μ*C) (hμ : μ ≠ 0) (hC : ¬(h:ℤ) ∣ C) :
    padicValInt h (F-G) = padicValInt h μ := by
  have hn : C ≠ 0 := fun he => hC (he ▸ dvd_zero _)
  rw [hx, padicValInt.mul hμ hn, padicValInt.eq_zero_of_not_dvd hC, add_zero]

/-- A common orientation survives removal of the shared conductor even when
the testing prime itself divides that conductor. -/
theorem common_root_dvd_normalized_minor {h f k₁ k₂ P₁ P₂ A₁ A₂ B₁ B₂ : ℤ}
    (hb : IsCoprime h (B₁*B₂)) (hp₁ : B₁*P₁=A₁*f*k₁) (hp₂ : B₂*P₂=A₂*f*k₂)
    (hr : h ∣ A₁*B₂-A₂*B₁) : h ∣ P₁*k₂-P₂*k₁ := by
  apply hb.dvd_of_dvd_mul_left
  obtain ⟨w,hw⟩ := hr
  refine ⟨f*k₁*k₂*w,?_⟩
  linear_combination (B₂*k₂)*hp₁ - (B₁*k₁)*hp₂ + (f*k₁*k₂)*hw

/-- The two split orientations force agreement pairs in every prime-power layer. -/
theorem two_branch_pairs (a b : ℤ) :
    (a+b)*(a+b-2) ≤ 2*(a*(a-1)+b*(b-1)) := by
  nlinarith [sq_nonneg (a-b)]

theorem excess_over_two (a b : ℤ) :
    2*(a+b-2) ≤ a*(a-1)+b*(b-1) := by
  have step (z : ℤ) : 0 ≤ (z-1)*(z-2) := by
    by_cases h : z ≤ 1
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith [step a,step b]

/-- Bookkeeping for the unpaired valuations of the full product of primitive chords. -/
theorem unpaired_lcm_bound (p n M overlap : ℤ) (hp : p ≤ M+overlap)
    (hn : n ≤ M+overlap) : p+n+|p-n| ≤ 2*(M+overlap) := by
  by_cases h : 0 ≤ p-n
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_neg (by omega : p-n<0)]; omega

/-- At any fixed oriented prime, two chords cannot both retain exclusive
prime-power layers after subtraction of the maximum of all other chords. -/
theorem exclusive_layers_disjoint {a b restA restB : ℕ}
    (hA : b ≤ restA) (hB : a ≤ restB) :
    min (a-restA) (b-restB)=0 := by omega

/-- Opposite assignments of all shared rational primes: one assignment
retains at least half the logarithmic weight for at least half the chords. -/
theorem complementary_half_assignment {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a b w : ι → ℝ) (h : ∀ i ∈ S, w i ≤ a i + b i) :
    S.card ≤ 2*(S.filter (fun i => w i ≤ 2*a i)).card ∨
    S.card ≤ 2*(S.filter (fun i => w i ≤ 2*b i)).card := by
  classical
  let P := S.filter (fun i => w i ≤ 2*a i)
  let Q := S.filter (fun i => w i ≤ 2*b i)
  have hu : S ⊆ P ∪ Q := by
    intro i hi
    apply Finset.mem_union.mpr
    by_cases ha : w i ≤ 2*a i
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi,ha⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hi,by linarith [h i hi]⟩)
  have hc := (Finset.card_le_card hu).trans (Finset.card_union_le P Q)
  change S.card ≤ 2*P.card ∨ S.card ≤ 2*Q.card
  omega

/-- At any auxiliary modulus where the true generators are units, a shared
unbalanced generator gives the exact change of balanced exponent. -/
theorem balanced_transfer {G : Type*} [CommGroup G] (x y u : G) (m n : ℤ)
    (h : x*u^m=y*u^n) : y=x*u^(m-n) := by
  rw [zpow_sub]
  calc
    y = (y*u^n)*(u^n)⁻¹ := by simp [mul_assoc]
    _ = (x*u^m)*(u^n)⁻¹ := by rw [h]
    _ = _ := mul_assoc _ _ _

end DecimalBlocks.PrimeWindowStarCharacters
