import DecimalBlocks.PrimeWindowSourceOrder

namespace DecimalBlocks.PrimeWindowFragmentedShadow

open Finset

/-- Overlaps with different multipliers that identify one global rational
phase transfer the last error exactly back to the first window. -/
theorem mixed_phase_transfer {x a c m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (i g : ℕ) (same : n*10^g*a=m*c) :
    n*10^g*|m*10^i*x-a|=m*|n*10^(i+g)*x-c| := by
  have pos : 0 ≤ n*10^g := by positivity
  rw [←abs_of_nonneg pos, ←abs_mul, ←abs_of_nonneg hm, ←abs_mul]
  congr 1
  rw [pow_add, abs_of_nonneg hm]
  linear_combination -same

/-- At fixed denominator b, the number of integer numerators within one
unit of M times a fractional part is at most 4 M b. -/
theorem numerator_capacity (A : Finset ℤ) {b M : ℕ} (hb : 0 < b) (hm : 0 < M)
    (cover : ∀ a ∈ A, ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ |M*x-(a:ℝ)/b| ≤ 1) :
    A.card ≤ 4*M*b := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have mp : 0 ≤ (M:ℝ) := by positivity
  have h := PrimeWindowSourceOrder.integer_interval_capacity A id (-(b:ℝ))
    ((M+1:ℕ)*b) (fun _ _ _ _ eq => eq) (by
      intro a ha
      obtain ⟨x,lo,hi,close⟩ := cover a ha
      obtain ⟨c,d⟩ := abs_le.mp close
      have low := (le_div_iff₀ bp).mp (show -(1:ℝ) ≤ (a:ℝ)/b by
        nlinarith [mul_nonneg mp lo])
      have high := (div_le_iff₀ bp).mp (show (a:ℝ)/b ≤ M+1 by
        nlinarith [mul_le_mul_of_nonneg_left hi mp])
      simpa using And.intro low high)
  have len : ((M+1:ℕ):ℝ)*b-(-(b:ℝ))=(((M+2)*b:ℕ):ℝ) := by push_cast; ring
  rw [len, Nat.floor_natCast] at h
  have bM : b ≤ M*b := by simpa using Nat.mul_le_mul_right b hm
  calc
    A.card ≤ (M+2)*b+1 := h
    _ ≤ 4*M*b := by nlinarith only [bM,hb]

/-- If the resolution is at most ten times the natural inverse window
width, an arbitrary real target meets at most twenty-two mesh cells. -/
theorem fraction_cells (S : Finset ℤ) {M G ε v : ℝ} (hm : 0 < M)
    (hg : 0 ≤ G) (mesh : G*ε ≤ 10*M)
    (cover : ∀ j ∈ S, ∃ x : ℝ, |M*x-v| ≤ ε ∧ (j:ℝ) ≤ G*x ∧ G*x < j+1) :
    S.card ≤ 22 := by
  let z := (G/M)*v
  have card := PrimeWindowSourceOrder.integer_interval_capacity S id (z-11) (z+10)
    (fun _ _ _ _ eq => eq) (by
      intro j hj
      obtain ⟨x,hit,lo,hi⟩ := cover j hj
      have bound : |G*x-z| ≤ 10 := calc
        |G*x-z| = (G/M)*|M*x-v| := by
          rw [←abs_of_nonneg (div_nonneg hg hm.le), ←abs_mul]
          congr 1
          dsimp [z]
          field_simp
          ring
        _ ≤ (G/M)*ε := mul_le_mul_of_nonneg_left hit (div_nonneg hg hm.le)
        _ ≤ 10 := by rwa [div_mul_eq_mul_div, div_le_iff₀ hm]
      obtain ⟨a,b⟩ := abs_le.mp bound
      change z-11 ≤ (j:ℝ) ∧ (j:ℝ) ≤ z+10
      constructor <;> linarith)
  norm_num [show z+10-(z-11)=21 by ring] at card
  exact card

/-- Summing the geometrically bounded prefix cells over all lifted
numerators and all denominators up to B keeps the cost quadratic in B. -/
theorem all_fraction_cells (B M : ℕ) (nums : ℕ → Finset ℤ)
    (cells : ℕ → ℤ → Finset ℤ) (count : ∀ b, (nums b).card ≤ 4*M*b)
    (width : ∀ b a, (cells b a).card ≤ 22) :
    ((range B).biUnion (fun j => (nums (j+1)).biUnion (cells (j+1)))).card ≤
      88*M*B^2 := by
  have h := card_biUnion_le_card_mul (range B)
    (fun j => (nums (j+1)).biUnion (cells (j+1))) (4*M*B*22) (by
      intro j hj
      have bound := card_biUnion_le_card_mul (nums (j+1)) (cells (j+1)) 22
        (fun a _ => width _ a)
      exact bound.trans (Nat.mul_le_mul_right 22 ((count _).trans
        (Nat.mul_le_mul_left _ (mem_range.mp hj)))))
  simpa [card_range, show B*(4*M*B*22)=88*M*B^2 by ring] using h

end DecimalBlocks.PrimeWindowFragmentedShadow
