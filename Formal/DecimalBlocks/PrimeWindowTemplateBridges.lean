import DecimalBlocks.PrimeWindowPeriodPacking
import DecimalBlocks.PrimeWindowPeeledInterpolation

namespace DecimalBlocks.PrimeWindowTemplateBridges

open Finset

/-- The integer comparing two global rational phases inherits the stride modulus,
including when the comparison is transported to a later decimal time. -/
theorem transported_difference_dvd {g b m a v : ℤ} (later : ℕ)
    (hm : g ∣ m) (hv : g ∣ v) :
    g ∣ (10 : ℤ)^later * (b*m-v*a) := by
  apply dvd_mul_of_dvd_right
  exact dvd_sub (dvd_mul_of_dvd_right hm _) (dvd_mul_of_dvd_left hv _)

/-- Distinct stride factors all charge their full size to one nonzero chord. -/
theorem stride_count_charge {ι : Type*} (s : Finset ι) (f : ι → ℕ) (z D : ℕ)
    (positive : 0 < z) (coprime : (s : Set ι).Pairwise (Function.onFun IsCoprime f))
    (each : ∀ i ∈ s, f i ∣ z) (cost : ∀ i ∈ s, D ≤ f i) :
    D^s.card ≤ z := by
  calc
    D^s.card = ∏ _i ∈ s, D := by simp
    _ ≤ ∏ i ∈ s, f i := prod_le_prod' cost
    _ ≤ z := Nat.le_of_dvd positive (prod_dvd_of_coprime coprime each)

/-- If the two phases coincide and the actual witness has the full common
factor, the reduced phase denominator divides the geometric cofactor. -/
theorem same_template_denominator {g b a w z : ℤ} (hg : g ≠ 0)
    (reduced : IsCoprime b a) (same : b * (g*z) = (g*w)*a) : b ∣ w := by
  have cancel : g*(b*z) = g*(w*a) := by linear_combination same
  have heq := mul_left_cancel₀ hg cancel
  apply reduced.dvd_of_dvd_mul_left
  exact ⟨z, by simpa [mul_comm] using heq.symm⟩

/-- When x has period dividing h, a coprime stride permutes the entire
geometric sum even if the coefficient ring has zero divisors. -/
theorem permuted_geometric_sum {R : Type*} [Semiring R] (x : R) (q h : ℕ)
    (hh : 0 < h) (cop : h.Coprime q) (period : x^h = 1) :
    ∑ i ∈ range h, (x^q)^i = ∑ i ∈ range h, x^i := by
  let f : Fin h → Fin h := fun i => ⟨q*i.val % h, Nat.mod_lt _ hh⟩
  have inj : Function.Injective f := by
    intro i j eq
    have hmod : q*i.val ≡ q*j.val [MOD h] := congrArg Fin.val eq
    have cancel := Nat.ModEq.cancel_left_of_coprime cop hmod
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using cancel
  let perm := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv perm
  intro i
  change (x^q)^i.val = x^(q*i.val % h)
  rw [← pow_mul]
  calc
    x^(q*i.val) = x^((q*i.val)%h + h*((q*i.val)/h)) := by rw [Nat.mod_add_div]
    _ = _ := by simp [pow_add, pow_mul, period]

/-- The unscaled decimal repunit condition on the exact denominator. -/
theorem native_repunit_dvd {b h q : ℕ} (hh : 0 < h) (cop : h.Coprime q)
    (period : (10 : ZMod b)^h = 1)
    (geom : b ∣ ∑ i ∈ range h, ((10:ℕ)^q)^i) :
    b ∣ ∑ i ∈ range h, (10:ℕ)^i := by
  apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
  have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd _ b).mpr geom
  push_cast at hz ⊢
  rwa [← permuted_geometric_sum (10 : ZMod b) q h hh cop period]

/-- Clearing the factor nine converts a geometric-sum divisor to the
ordinary decimal period modulo the enlarged denominator. -/
theorem times_nine_period {b h : ℕ} (native : b ∣ ∑ i ∈ range h, (10:ℕ)^i) :
    orderOf (10 : ZMod (9*b)) ∣ h := by
  obtain ⟨m, hm⟩ := native
  have hs : ∑ i ∈ range h, (10:ℤ)^i = (b:ℤ)*m := by exact_mod_cast hm
  have eq := geom_sum_mul (10:ℤ) h
  rw [hs] at eq
  have dvd : ((9*b : ℕ) : ℤ) ∣ (10:ℤ)^h - 1 := by
    refine ⟨m, ?_⟩
    push_cast
    linear_combination -eq
  apply orderOf_dvd_of_pow_eq_one
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (9*b)).mpr dvd
  push_cast at hz
  exact sub_eq_zero.mp hz

end DecimalBlocks.PrimeWindowTemplateBridges
