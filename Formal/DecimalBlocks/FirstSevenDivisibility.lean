import DecimalBlocks.PeriodicTargetFirstHit

namespace DecimalBlocks.FirstSevenDivisibility

/-- In coordinates (P,K) the corresponding field element is P + 9K√2. -/
def step (z : ℤ × ℤ) : ℤ × ℤ :=
  (768398401*z.1 + 9780114960*z.2, 60371080*z.1 + 768398401*z.2)

theorem step_coordinates (z : ℤ × ℤ) :
    PeriodicTargetFirstHit.shift (z.1, 9*z.2) 24 = ((step z).1, 9*(step z).2) := by
  have hu : PeriodicTargetFirstHit.unitPow 24 = (768398401, 543339720) := by decide
  simp only [PeriodicTargetFirstHit.shift, hu, step]
  exact Prod.ext (by ring) (by ring)

/-- The nineteen distinct initial states in the forty-one real intervals. -/
def seeds : List (ℤ × ℤ) :=
  [(7,0), (16,1), (25,2), (52,4), (115,9), (331,26), (1591,125),
   (8935,702), (26665,2095), (39202,3080), (1493278,117323),
   (7485991,588155), (56881771,4469054), (141205642,11094163),
   (344781475,27088591), (836257012,65702556), (1327732549,104316521),
   (2514259456,197538879), (5378788807,422597560)]

def safe (z : ℤ × ℤ) : Prop :=
  z.2 % 8 ≠ 0 ∨ (z.1 % 2 = 0 ∧ z.2 % 16 = 8) ∨ (7 ∣ z.1 ∧ 7 ∣ z.2)

instance (z : ℤ × ℤ) : Decidable (safe z) := by unfold safe; infer_instance

theorem seeds_safe : ∀ z ∈ seeds, safe z := by decide

theorem safe_step (z : ℤ × ℤ) (hz : safe z) : safe (step z) := by
  rcases z with ⟨p,k⟩
  rcases hz with h | ⟨hp,hk⟩ | ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  · left
    change (60371080*p + 768398401*k)%8 ≠ 0
    simpa [Int.add_emod, Int.mul_emod] using h
  · right; left
    change (768398401*p + 9780114960*k)%2 = 0 ∧ (60371080*p + 768398401*k)%16 = 8
    obtain ⟨c, hc⟩ : 2 ∣ p := Int.dvd_of_emod_eq_zero hp
    subst p
    constructor
    · simp [Int.add_emod, Int.mul_emod]
    · rw [show 60371080*(2*c) = 16*(7546385*c) by ring]
      simp [Int.add_emod, Int.mul_emod] at hk ⊢
      exact hk
  · right; right
    dsimp [step] at *
    subst p; subst k
    exact ⟨⟨768398401*a+9780114960*b, by ring⟩,
      ⟨60371080*a+768398401*b, by ring⟩⟩

theorem sixteen_forces_seven {z : ℤ × ℤ} (hz : z ∈ seeds) (n : ℕ)
    (h : 16 ∣ ((step^[n]) z).2) : 7 ∣ ((step^[n]) z).2 := by
  have invariant (j : ℕ) : safe ((step^[j]) z) := by
    induction j with
    | zero => simpa using seeds_safe z hz
    | succ j hj => simpa [Function.iterate_succ_apply'] using safe_step _ hj
  rcases invariant n with ha | ⟨_,ha⟩ | ⟨_,hk⟩
  · omega
  · omega
  · exact hk

end DecimalBlocks.FirstSevenDivisibility
