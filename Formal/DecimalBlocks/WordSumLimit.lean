import DecimalBlocks.WordSumCore

namespace DecimalBlocks.WordSumLimit

open Filter WordSumCore WordLibrarySparseTransfer
open scoped Pointwise

noncomputable def doubling (x : ℝ) (n : ℕ) : ℝ :=
  ((fullLibrary x n + fullLibrary x n).card : ℝ) / (fullLibrary x n).card

/-- The filter can select any subsequence. The only arithmetic input is the
eventual eight-term separation for each fixed linear prefix length. -/
theorem superlinear_doubling {x : ℝ} {f : Filter ℕ} (C : ℕ)
    (pos : ∀ᶠ n in f, 0 < n)
    (size : ∀ᶠ n in f, (fullLibrary x n).card ≤ C*n^2)
    (sep : ∀ M : ℕ, ∀ᶠ n in f, Separated x n (M*n) 8) :
    Tendsto (fun n : ℕ => doubling x n / n) f atTop := by
  rw [tendsto_atTop]
  intro R
  obtain ⟨k,hk⟩ := exists_nat_ge R
  let b := 2*C+1
  filter_upwards [pos,size,sep (2*k+b)] with n hn hP hsep
  let A := fullLibrary x n
  have hA : 0 < A.card := by
    apply Finset.card_pos.mpr
    classical
    exact ⟨(WordLibrarySums.cell x n 0 : ZMod (10^n)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,0,rfl⟩⟩
  have hnL : n ≤ b*n := by
    dsimp [b]
    simpa only [Nat.add_mul, Nat.one_mul] using
      (Nat.le_add_left n (2*C*n))
  have hb : 0 < b*n := by omega
  have large : 2*A.card < (b*n)*(b*n+1) := calc
    2*A.card ≤ 2*(C*n^2) := Nat.mul_le_mul_left _ hP
    _ ≤ (b*n)*n := by dsimp [b]; rw [Nat.add_mul,Nat.add_mul]; nlinarith
    _ ≤ (b*n)*(b*n) := Nat.mul_le_mul_left _ hnL
    _ < _ := by rw [Nat.mul_add]; omega
  have h := sparse_full_bound hsep (b*n) large
  change (2*k+b)*n*A.card ≤ 2*(A+A).card + b*n*A.card at h
  simp only [Nat.add_mul, Nat.mul_assoc] at h
  have bound : k*(n*A.card) ≤ (A+A).card := by omega
  have boundR : (k:ℝ)*(n*A.card) ≤ ((A+A).card:ℝ) := by exact_mod_cast bound
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have apos : (0:ℝ) < A.card := by exact_mod_cast hA
  apply hk.trans
  change (k:ℝ) ≤ (((A+A).card:ℝ)/A.card)/n
  rw [le_div_iff₀ npos,le_div_iff₀ apos,mul_assoc]
  exact boundR

/-- The exponent in the question, represented exactly as 101/100. -/
theorem sqrt_two_doubling_101 {f : Filter ℕ} (C : ℕ)
    (pos : ∀ᶠ n in f, 0 < n)
    (size : ∀ᶠ n in f, ((fullLibrary (Real.sqrt 2) n).card : ℝ)
      ≤ C*(n:ℝ)^(101/100 : ℝ))
    (sep : ∀ M : ℕ, ∀ᶠ n in f, Separated (Real.sqrt 2) n (M*n) 8) :
    Tendsto (fun n : ℕ => doubling (Real.sqrt 2) n / n) f atTop := by
  apply superlinear_doubling C pos _ sep
  filter_upwards [pos,size] with n hn hp
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ := Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (101/100 : ℝ) ≤ 2)
  rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast] at h₂
  exact_mod_cast hp.trans (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (C:ℝ)))

end DecimalBlocks.WordSumLimit
