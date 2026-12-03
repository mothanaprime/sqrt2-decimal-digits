import DecimalBlocks.PrivatePrimeGraphs
import Mathlib.Algebra.GCDMonoid.Finset

namespace DecimalBlocks.UnitWindowJointSieve

open scoped BigOperators

/-- The same two integral parameters serve every row's norm, both before
and after the perturbation. -/
theorem block_norm (p b c a : ℤ) :
    (c*p+a)^2 - 2*(c*b)^2 = c^2*(p^2-2*b^2)+2*c*a*p+a^2 := by ring

theorem block_error (p p' b b' c a s : ℝ) :
    ((c*p'+a)-s*(c*b')) - ((c*p+a)-s*(c*b)) =
      c*((p'-s*b')-(p-s*b)) := by ring

/-- Two forms in the single ring variable have fixed cross-difference;
a nonzero determinant gives a private first-embedding root. -/
theorem cross_difference {R : Type*} [CommRing R] (c d a b z : R) :
    d*(c*z+a)-c*(d*z+b)=d*a-c*b := by ring

theorem private_root {F : Type*} [Field F] (c d a b : F) (hc : c ≠ 0)
    (det : d*a-c*b ≠ 0) : c*(-a/c)+a=0 ∧ d*(-a/c)+b≠0 := by
  constructor
  · field_simp
    ring
  · intro h
    have bad := cross_difference c d a b (-a/c)
    have root : c*(-a/c)+a=0 := by field_simp; ring
    rw [root,h] at bad
    apply det
    simpa using bad.symm

/-- Common congruence of the seed coordinates preserves in each row
its entire integer multiplier times the chosen modulus. -/
theorem block_modulus (p p' b b' c a M : ℤ) (hp : M ∣ p'-p) (hb : M ∣ b'-b) :
    c*M ∣ (c*p'+a)-(c*p+a) ∧ c*M ∣ c*b'-c*b := by
  obtain ⟨v,hv⟩ := hp
  obtain ⟨w,hw⟩ := hb
  exact ⟨⟨v,by linear_combination c*hv⟩,⟨w,by linear_combination c*hw⟩⟩

/-- The product of the two embeddings controls the norm of a displacement
from the window width in the denominator and in the conjugate coordinate. -/
theorem displacement_norm {u v E W : ℝ}
    (small : |u-Real.sqrt 2*v| ≤ E) (width : |v| ≤ W) :
    |u^2-2*v^2| ≤ E*(E+2*Real.sqrt 2*W) := by
  have sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have decomp : u^2-2*v^2 =
      (u-Real.sqrt 2*v)*((u-Real.sqrt 2*v)+2*Real.sqrt 2*v) := by
    linear_combination v^2*sq
  have hv : |2*Real.sqrt 2*v| ≤ 2*Real.sqrt 2*W := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*Real.sqrt 2 by positivity)]
    exact mul_le_mul_of_nonneg_left width (by positivity)
  rw [decomp,abs_mul]
  exact mul_le_mul small ((abs_add_le _ _).trans (add_le_add small hv))
    (abs_nonneg _) ((abs_nonneg _).trans small)

/-- The two-sided threshold forces equality of the integer seeds as soon
as the absolute norm of their difference is below the modulus squared. -/
theorem rigid_seed {u v M : ℤ} (hu : M ∣ u) (hv : M ∣ v)
    (small : |u^2-2*v^2| < M^2) : u=0 ∧ v=0 := by
  classical
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  have div : M^2 ∣ u^2-2*v^2 := by
    refine ⟨a^2-2*b^2, ?_⟩
    rw [ha,hb]
    ring
  have habs := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) small ((dvd_abs _ _).mpr div)
  have norm := abs_eq_zero.mp habs
  have zero : (u:ℝ)^2-2*(v:ℝ)^2=0 := by exact_mod_cast norm
  have sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have prod : ((u:ℝ)-(v:ℝ)*Real.sqrt 2)*((u:ℝ)+(v:ℝ)*Real.sqrt 2)=0 := by
    linear_combination zero - (v:ℝ)^2*sq
  have vz : v=0 := by
    by_cases nz : v=0
    · exact nz
    exfalso
    rcases mul_eq_zero.mp prod with h | h
    · exact (irrational_sqrt_two.intCast_mul nz).ne_int u (by linarith)
    · apply (irrational_sqrt_two.intCast_mul nz).ne_int (-u)
      push_cast
      linarith
  constructor
  · simpa [vz] using norm
  · exact vz

/-- A balanced candidate at the critical resolution is enumerated by
an integer pair with both coordinates in a fixed box. -/
theorem critical_seed_box {a b C : ℝ}
    (hp : |a+Real.sqrt 2*b| ≤ C) (hm : |a-Real.sqrt 2*b| ≤ C) :
    |a| ≤ C ∧ |Real.sqrt 2*b| ≤ C := by
  rw [abs_le] at hp hm ⊢
  exact ⟨⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- Each CRT class in a product of two integer intervals has an error
controlled from the two one-dimensional counts (each has error at most one). -/
theorem box_cell_error {x y X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : |x-X| ≤ 1) (hy : |y-Y| ≤ 1) : |x*y-X*Y| ≤ X+Y+1 := by
  have a : x*y-X*Y = (x-X)*(y-Y) + (x-X)*Y + X*(y-Y) := by ring
  rw [a]
  have t₁ : |(x-X)*(y-Y)| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul hx hy (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have t₂ : |(x-X)*Y| ≤ Y := by
    rw [abs_mul,abs_of_nonneg hY]
    simpa using mul_le_mul_of_nonneg_right hx hY
  have t₃ : |X*(y-Y)| ≤ X := by
    rw [abs_mul,abs_of_nonneg hX]
    simpa using mul_le_mul_of_nonneg_left hy hX
  have u := abs_add_le ((x-X)*(y-Y)) ((x-X)*Y)
  have v := abs_add_le ((x-X)*(y-Y)+(x-X)*Y) (X*(y-Y))
  linarith

/-- Summation over any union of residue classes; the permitted set can
depend on all rows at once. -/
theorem union_error {ι : Type*} (s : Finset ι) (measured model : ι → ℝ)
    {E : ℝ} (he : ∀ j ∈ s, |measured j-model j| ≤ E) :
    |(∑ j ∈ s, measured j) - ∑ j ∈ s, model j| ≤ s.card*E := by
  rw [←Finset.sum_sub_distrib]
  calc _ ≤ ∑ j ∈ s, |measured j-model j| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _j ∈ s, E := Finset.sum_le_sum he
       _ = _ := by simp

/-- All repunits from any finite list of possibly repeated candidate
lags fit into one modulus, bounded by the sum of their exponents. -/
theorem common_repunits_bound {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (positive : ∀ j ∈ s, 0 < d j) :
    s.lcm (fun j => (10:ℕ)^(d j)-1) ≤ 10^(∑ j ∈ s, d j) := by
  let f := fun j => (10:ℕ)^(d j)-1
  have hd : s.lcm f ∣ ∏ j ∈ s, f j := Finset.lcm_dvd fun j hj =>
    Finset.dvd_prod_of_mem f hj
  have pos : 0 < ∏ j ∈ s, f j := Finset.prod_pos fun j hj => by
    dsimp [f]
    have := Nat.one_lt_pow (positive j hj).ne' (by decide : 1<10)
    omega
  calc s.lcm f ≤ ∏ j ∈ s, f j := Nat.le_of_dvd pos hd
       _ ≤ ∏ j ∈ s, 10^(d j) := Finset.prod_le_prod' fun j _ => Nat.sub_le _ _
       _ = _ := Finset.prod_pow_eq_pow_sum s d 10

/-- For an odd first coordinate, the signed norm is one modulo eight
exactly when the second coordinate is even. -/
theorem signed_norm_mod_eight {a b : ℤ} (ha : Odd a) :
    (a^2 - 2*b^2) % 8 = 1 ↔ Even b := by
  have table : ∀ x y : ZMod 8, x.val % 2 = 1 →
      (x^2 - 2*y^2 = 1 ↔ y.val % 2 = 0) := by decide
  obtain ⟨j,hj⟩ := ha
  have va := ZMod.val_intCast (n := 8) a
  have vb := ZMod.val_intCast (n := 8) b
  have tab := table (a : ZMod 8) (b : ZMod 8) (by omega)
  have reduce := ZMod.intCast_eq_intCast_iff' (a^2-2*b^2) 1 8
  push_cast at reduce
  rw [← reduce, tab]
  rw [even_iff_two_dvd]
  omega

/-- Combining the residue one modulo eight with a nonzero square modulo
five leaves precisely the signed classes one and nine modulo forty. -/
theorem signed_norm_mod_forty : ∀ F : ZMod 40,
    (F.val % 8 = 1 ∧ ∃ u : ZMod 5, u ≠ 0 ∧ u^2 = (F.val : ZMod 5)) ↔
      F = 1 ∨ F = 9 := by decide

/-- Suppose a character takes a value of order `s*p` on the Pell unit,
and reduction to a smaller modulus kills its `s`-th power. The `h`-th
harmonic cannot factor through this reduction when `p` does not divide `h`. -/
theorem harmonic_no_descent {G Q A : Type*} [Monoid G] [Monoid Q] [Monoid A]
    (χ : G →* A) (red : G →* Q) (u : G) {s p h : ℕ} (hs : 0 < s)
    (order : orderOf (χ u) = s*p) (kill : red (u^s) = 1) (hp : ¬ p ∣ h) :
    ¬ ∃ ν : Q →* A, ∀ g, (χ g)^h = ν (red g) := by
  rintro ⟨ν, factors⟩
  have ev := factors (u^s)
  rw [map_pow, kill, map_one, ← pow_mul] at ev
  have dv := orderOf_dvd_of_pow_eq_one ev
  rw [order] at dv
  exact hp (Nat.dvd_of_mul_dvd_mul_left hs dv)

end DecimalBlocks.UnitWindowJointSieve
