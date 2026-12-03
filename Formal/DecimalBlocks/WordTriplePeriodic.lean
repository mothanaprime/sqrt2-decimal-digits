import DecimalBlocks.WordSumTriples

namespace DecimalBlocks.WordTriplePeriodic

open Finset WordLibrarySums

/-- Decimal cells with the same rational-grid target at translated times.
The true sum is represented by z/D plus a tail in [0,2/D). -/
theorem grid_of_translate (y z D X u v : ℝ) (hX : 2 ≤ X)
    (first : 0 ≤ D*(y-u)-z ∧ D*(y-u)-z < 2)
    (later : 0 ≤ D*(X*y-v)-z ∧ D*(X*y-v)-z < 2) :
    |(X-1)*z-D*(v-X*u)| ≤ 3*(X-1) + 1 := by
  let a := D*(y-u)-z
  let b := D*(X*y-v)-z
  have hab : (X-1)*z-D*(v-X*u) = b-X*a := by dsimp [a,b]; ring
  rw [hab, abs_le]
  have ha : 0 ≤ a ∧ a < 2 := first
  have hb : 0 ≤ b ∧ b < 2 := later
  constructor <;> nlinarith [mul_nonneg (show 0 ≤ X by linarith) ha.1,
    mul_nonneg (show 0 ≤ X by linarith) (sub_nonneg.mpr ha.2.le)]

/-- The same left word contributes a single unknown y to the three
approximations. The integer coefficients remove that coordinate exactly. -/
theorem eliminate_three (x y : ℝ) (q w c u : Fin 3 → ℤ) (E C : ℝ)
    (herr : ∀ j, |(q j:ℝ)*y+(w j:ℝ)*x-(u j:ℝ)| ≤ E)
    (hc : ∀ j, |(c j:ℝ)| ≤ C) (hC : 0 ≤ C)
    (cancel : ∑ j, c j*q j = 0) :
    |((∑ j, c j*w j : ℤ):ℝ)*x-((∑ j, c j*u j : ℤ):ℝ)| ≤ 3*C*E := by
  have he : 0 ≤ E := (abs_nonneg _).trans (herr 0)
  have cancel' : ∑ j, (c j:ℝ)*(q j:ℝ) = 0 := by exact_mod_cast cancel
  have eq : ((∑ j, c j*w j : ℤ):ℝ)*x-((∑ j, c j*u j : ℤ):ℝ) =
      ∑ j, (c j:ℝ)*((q j:ℝ)*y+(w j:ℝ)*x-(u j:ℝ)) := by
    push_cast
    simp only [mul_sub,mul_add,← mul_assoc, sum_sub_distrib,sum_add_distrib,← sum_mul]
    rw [cancel']
    ring
  rw [eq]
  calc |∑ j, (c j:ℝ)*((q j:ℝ)*y+(w j:ℝ)*x-(u j:ℝ))| ≤
      ∑ j, |(c j:ℝ)*((q j:ℝ)*y+(w j:ℝ)*x-(u j:ℝ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, C*E := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hc j) (herr j) (abs_nonneg _) hC
    _ = _ := by simp; ring

/-- Normalized determinantal coefficients do not include the common
factor 10^g of the three periods. -/
theorem cancel_periods (B U V : ℤ) :
    (U-V)*(B-1)+(V-1)*(B*U-1)+(1-U)*(B*V-1)=0 := by ring

/-- The separated form is evaluated at the integer obtained after cancellation,
whose expansion here has at most twelve signed decimal powers. -/
theorem zero_determinant (x y : ℝ) (q w c u : Fin 3 → ℤ) (E C : ℝ)
    (herr : ∀ j, |(q j:ℝ)*y+(w j:ℝ)*x-(u j:ℝ)| ≤ E)
    (hc : ∀ j, |(c j:ℝ)| ≤ C) (hC : 0 ≤ C)
    (cancel : ∑ j, c j*q j = 0)
    (sep : (∑ j, c j*w j) ≠ 0 → ∀ k : ℤ,
       3*C*E < |((∑ j, c j*w j : ℤ):ℝ)*x-k|) : ∑ j, c j*w j = 0 := by
  by_contra h
  exact (not_lt_of_ge (eliminate_three x y q w c u E C herr hc hC cancel))
    (sep h _)

/-- Fixed i+g contributes at most two possible X=10^g on any line.
The positive constant term prevents the polynomial from vanishing identically. -/
theorem quadratic_at_most_two (s t k a b c : ℝ) (hk : k ≠ 0)
    (pa : s*a^2+t*a+k=0) (pb : s*b^2+t*b+k=0) (pc : s*c^2+t*c+k=0) :
    a=b ∨ b=c ∨ a=c := by
  by_contra! hn
  have rootDiff (u v : ℝ) (ne : u ≠ v)
      (pu : s*u^2+t*u+k=0) (pv : s*v^2+t*v+k=0) : s*(u+v)+t=0 := by
    have h : (u-v)*(s*(u+v)+t)=0 := by linear_combination pu-pv
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)
  have h₁ := rootDiff a b hn.1 pa pb
  have h₂ := rootDiff b c hn.2.1 pb pc
  have h : s*(a-c)=0 := by linear_combination h₁-h₂
  have hs := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn.2.2)
  simp [hs] at h₁
  simp [hs,h₁,hk] at pa

/-- A finite subsample certifies this bound even if further input words
have not appeared yet in the observed prefix. -/
theorem full_lower_of_observed (mw rich observed classes : ℕ)
    (rich_le : observed ≤ rich) (low_le : mw-rich ≤ 2*classes)
    (tot : rich ≤ mw) :
    observed*mw ≤ rich*(observed+2*classes) := by
  have h := Nat.mul_le_mul_left observed low_le
  have g := Nat.mul_le_mul_right (2*classes) rich_le
  have dec : mw = rich+(mw-rich) := by omega
  calc observed*mw = observed*rich+observed*(mw-rich) := by
         conv_lhs => rw [dec]
         ring
       _ ≤ rich*observed + rich*(2*classes) := by rw [mul_comm rich observed]; omega
       _ = _ := by ring

/-- Compute the bound solely from a histogram on an observed sublibrary;
every unobserved extension is allowed to add inputs to arbitrary sum classes. -/
theorem full_lower_from_histogram {G : Type*} (Y : Finset G) (a b : G → ℕ)
    (mono : ∀ z ∈ Y, b z ≤ a z) :
    (∑ z ∈ Y, if 3 ≤ b z then b z else 0) * (∑ z ∈ Y, a z) ≤
      (∑ z ∈ Y, if 3 ≤ a z then a z else 0) *
      ((∑ z ∈ Y, if 3 ≤ b z then b z else 0) +
        2*(Y.filter (fun z => b z ≤ 2)).card) := by
  classical
  let rich (z : G) := if 3 ≤ a z then a z else 0
  let low (z : G) := if 3 ≤ a z then 0 else a z
  have le : (∑ z ∈ Y, if 3 ≤ b z then b z else 0) ≤ ∑ z ∈ Y, rich z := by
    apply sum_le_sum
    intro z hz
    have h := mono z hz
    dsimp [rich]
    split_ifs <;> omega
  have total : (∑ z ∈ Y, a z) = (∑ z ∈ Y, rich z)+(∑ z ∈ Y, low z) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro z _
    dsimp [rich,low]
    split_ifs <;> simp
  have bd : (∑ z ∈ Y, low z) ≤ 2*(Y.filter (fun z => b z ≤ 2)).card := by
    calc _ ≤ ∑ z ∈ Y, if b z ≤ 2 then 2 else 0 := by
           apply sum_le_sum
           intro z hz
           have h := mono z hz
           dsimp [low]
           split_ifs <;> omega
         _ = _ := by rw [←Finset.sum_filter]; simp [mul_comm]
  apply full_lower_of_observed _ _ _ _ le <;> omega

end DecimalBlocks.WordTriplePeriodic
