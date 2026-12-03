import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import DecimalBlocks.PellResonanceDigits

namespace DecimalBlocks.TypicalPellFrequencies

/-- Square roots of the same residue lie in two classes at half precision. -/
theorem square_classes_ceiling {p k : ℕ} [Fact (Nat.Prime p)] {x y : ℤ}
    (h : (p : ℤ)^k ∣ x^2-y^2) :
    (p : ℤ)^((k+1)/2) ∣ x-y ∨ (p : ℤ)^((k+1)/2) ∣ x+y := by
  have hprod : (p : ℤ)^k ∣ (x-y)*(x+y) := by
    rwa [show (x-y)*(x+y) = x^2-y^2 by ring]
  by_cases ha : x-y=0
  · exact Or.inl (ha ▸ dvd_zero _)
  by_cases hb : x+y=0
  · exact Or.inr (hb ▸ dvd_zero _)
  have hv := (padicValInt_dvd_iff (p := p) k _).mp hprod
  rcases hv with hz | hv
  · exact (mul_ne_zero ha hb hz).elim
  · rw [padicValInt.mul ha hb] at hv
    rw [padicValInt_dvd_iff, padicValInt_dvd_iff]
    omega

/-- Counting two residue classes among representatives below P squared. -/
theorem two_class_card (s : Finset ℕ) {P a b : ℕ} (hP : 0 < P)
    (hs : ∀ x ∈ s, x < P^2)
    (hc : ∀ x ∈ s, x%P = a ∨ x%P = b) : s.card ≤ 2*P := by
  let f : ℕ → ℕ × ℕ := fun x => (x/P, x%P)
  have hf : Function.Injective f := by
    intro x y h
    have hdiv : x/P = y/P := congrArg Prod.fst h
    have hmod : x%P = y%P := congrArg Prod.snd h
    calc x = x%P + P*(x/P) := (Nat.mod_add_div _ _).symm
         _ = y%P + P*(y/P) := by rw [hdiv, hmod]
         _ = y := Nat.mod_add_div _ _
  have hsub : s.image f ⊆ (Finset.range P) ×ˢ ({a,b} : Finset ℕ) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hP).mpr ?_), ?_⟩
    · simpa [pow_two] using hs x hx
    · simpa [f] using hc x hx
  have hpair : ({a,b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  calc s.card = (s.image f).card := (Finset.card_image_of_injective s hf).symm
       _ ≤ _ := Finset.card_le_card hsub
       _ = P * ({a,b} : Finset ℕ).card := by simp
       _ ≤ 2*P := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left P hpair

theorem five_inert (a b : ZMod 5) : a*a=2*b*b → a=0 ∧ b=0 := by
  revert a b
  decide

/-- Doubling a Pell exponent turns divisibility of its irrational coordinate into
twice as many zero low places next to the final digit 1 of the real coordinate. -/
theorem doubled_unit_quiet {a b : ℤ} (m : ℕ)
    (hn : a^2-2*b^2=1) (hb : (10:ℤ)^m ∣ b) :
    (100:ℤ)^m ∣ a^2+2*b^2-1 := by
  obtain ⟨k,hk⟩ := hb
  refine ⟨4*k^2, ?_⟩
  rw [show (100:ℤ)^m = ((10:ℤ)^m)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
  nlinarith [show b^2=((10:ℤ)^m)^2*k^2 by rw [hk, mul_pow]]

/-- Numerical tilting bound for at most m/64 nonzero signed base-100 digits. -/
theorem sparse_tilt : ((1 + 101 / 4096 : ℚ)^64) * 4096 < 25^4 := by norm_num

end DecimalBlocks.TypicalPellFrequencies
