import DecimalBlocks.PeriodicTargets
import Mathlib.Combinatorics.Pigeonhole

namespace DecimalBlocks.JointWordSeparation

/-- If each equal-label pair has ratio in a fixed finite list, the list
size bounds every fiber of the word map. -/
theorem ratio_fibers {β : Type*} [DecidableEq β] (U R : Finset ℚ) (f : ℚ → β)
    (positive : ∀ u ∈ U, 0 < u)
    (ratios : ∀ u ∈ U, ∀ v ∈ U, f u = f v → u / v ∈ R) :
    U.card ≤ (U.image f).card * R.card := by
  classical
  by_contra! h
  obtain ⟨b,hb,larger⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (fun u hu => Finset.mem_image_of_mem f hu) h
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
  have small : (U.filter (fun u => f u = f v)).card ≤ R.card := by
    apply Finset.card_le_card_of_injOn (fun u => u/v)
    · intro u hu
      exact ratios u (Finset.mem_filter.mp hu).1 v hv (Finset.mem_filter.mp hu).2
    · intro u hu w hw eq
      exact (div_left_inj' (positive v hv).ne').mp eq
  omega

/-- A weighted nearest-integer witness anywhere in the joint orbit
produces the digit 7 in the unmultiplied number at the stated position. -/
theorem seven_of_joint_return (x : ℝ) (n j : ℕ) (a : ℤ)
    (hit : (5:ℝ)^j * |2^j * 10^n * (x-7/9) - a| < 1/45) :
    radixBlock 10 (n+j) 1 x = 7 := by
  apply PeriodicTargets.seven_near_translate x (n+j) ((5:ℤ)^j * a)
  have hp : (5:ℝ)^j * 2^j = 10^j := by rw [←mul_pow]; norm_num
  have eq : (10:ℝ)^(n+j)*(x-7/9) - (((5:ℤ)^j*a : ℤ):ℝ) =
      5^j * (2^j * 10^n * (x-7/9) - a) := by
    push_cast; rw [pow_add,←hp]; ring
  rwa [eq,abs_mul,abs_of_pos (by positivity : 0<(5:ℝ)^j)]

end DecimalBlocks.JointWordSeparation
