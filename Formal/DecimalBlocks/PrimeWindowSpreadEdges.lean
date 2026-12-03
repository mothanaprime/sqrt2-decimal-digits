import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowSpreadEdges

open Finset Matrix
open scoped BigOperators Matrix

/-- Every unbalanced anti-diagonal contributes to the quadratic moment once the
two vertex marginals have been eliminated. -/
theorem diagonal_moment {ι : Type*} (s : Finset ι) (c x y : ι → ℤ)
    (hx : ∑ i ∈ s, c i * (x i)^2 = 0)
    (hy : ∑ i ∈ s, c i * (y i)^2 = 0) :
    ∑ i ∈ s, c i * (y i - x i)^2 = -2 * ∑ i ∈ s, c i * (x i*y i) := by
  calc
    _ = ∑ i ∈ s, (c i * (y i)^2 + c i * (x i)^2 - 2*(c i*(x i*y i))) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hx, hy]; ring

/-- A signed positional expansion is unique at zero for digits of strict
absolute value below the base. -/
def positional (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | d :: tail => d + B * positional B tail

theorem positional_zero {B : ℤ} (hB : 0 < B) (l : List ℤ)
    (small : ∀ d ∈ l, |d| < B) (vanish : positional B l = 0) :
    ∀ d ∈ l, d = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change a + B * positional B l = 0 at vanish
    have near := small a (by simp)
    have az : a = 0 := by
      by_contra nz
      have ha : 0 < a.natAbs := Int.natAbs_pos.mpr nz
      have dv : B ∣ a := ⟨-positional B l, by linear_combination vanish⟩
      have le := Nat.le_of_dvd ha (Int.natAbs_dvd_natAbs.mpr dv)
      have hr : (B.natAbs : ℤ) ≤ (a.natAbs : ℤ) := by exact_mod_cast le
      simp only [Int.natCast_natAbs] at hr
      rw [abs_of_pos hB] at hr
      omega
    have zl : positional B l = 0 := by
      rw [az, zero_add] at vanish
      exact (mul_eq_zero.mp vanish).resolve_left hB.ne'
    intro d hd
    rcases List.mem_cons.mp hd with rfl | ht
    · exact az
    · exact ih (fun d hd => small d (by simp [hd])) zl d ht

/-- The tensor evaluation at three nodes has no left null vector. Each node
can be isolated with (X−x_b)(Y−y_c). -/
theorem three_weight_zero {K : Type*} [Field K] (x y c : Fin 3 → K)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (h0 : ∑ i, c i = 0) (h1 : ∑ i, c i * x i = 0)
    (h2 : ∑ i, c i * y i = 0) (h3 : ∑ i, c i * (x i*y i) = 0) :
    ∀ i, c i = 0 := by
  have pick (j k : Fin 3) : ∑ i, c i * (x i-x j) * (y i-y k) = 0 := by
    calc
      _ = (∑ i, c i * (x i*y i)) - y k * (∑ i, c i*x i)
          - x j * (∑ i, c i*y i) + x j*y k*(∑ i, c i) := by
        simp only [Fin.sum_univ_three]; ring
      _ = _ := by simp [h0, h1, h2, h3]
  have single (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k)
      (cover : ∀ l : Fin 3, l ≠ i → l = j ∨ l = k) : c i = 0 := by
    have z := pick j k
    rw [Finset.sum_eq_single i] at z
    · exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right
        (sub_ne_zero.mpr (fun e => ik (hy e))))).resolve_right
          (sub_ne_zero.mpr (fun e => ij (hx e)))
    · intro l _ ne
      rcases cover l ne with rfl | rfl <;> simp
    · simp
  intro i
  fin_cases i
  · exact single 0 1 2 (by decide) (by decide) (by decide)
  · exact single 1 0 2 (by decide) (by decide) (by decide)
  · exact single 2 0 1 (by decide) (by decide) (by decide)

/-- A separable prediction cannot fit the nine pairwise split norm distances
when both split coordinates are separately injective on each shore. -/
theorem no_separable_three {K : Type*} [Field K] (x y z t a b : Fin 3 → K)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hz : Function.Injective z) (ht : Function.Injective t) :
    ¬ ∀ i j, (z j-x i)*(t j-y i) = a i*b j := by
  intro fit
  let U : Matrix (Fin 3) (Fin 5) K := fun i => ![1,x i,y i,x i*y i,a i]
  let V : Matrix (Fin 3) (Fin 5) K := fun j => ![z j*t j,-t j,-z j,1,-b j]
  have ru : LinearIndependent K U.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    have eq (j : Fin 5) := congrFun h j
    apply three_weight_zero x y c hx hy _ _ _ _ i
    · simpa [U, Matrix.row, Fin.sum_univ_three] using eq 0
    · simpa [U, Matrix.row, Fin.sum_univ_three] using eq 1
    · simpa [U, Matrix.row, Fin.sum_univ_three] using eq 2
    · simpa [U, Matrix.row, Fin.sum_univ_three] using eq 3
  have rv : LinearIndependent K V.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    have eq (j : Fin 5) := congrFun h j
    apply three_weight_zero z t c hz ht _ _ _ _ i
    · simpa [V, Matrix.row, Fin.sum_univ_three] using eq 3
    · have h' := eq 2
      simp [V, Matrix.row, Fin.sum_univ_three] at h'
      simp only [Fin.sum_univ_three]
      linear_combination -h'
    · have h' := eq 1
      simp [V, Matrix.row, Fin.sum_univ_three] at h'
      simp only [Fin.sum_univ_three]
      linear_combination -h'
    · simpa [V, Matrix.row, Fin.sum_univ_three] using eq 0
  have zero : U * Vᵀ = 0 := by
    ext i j
    simp [U,V,Matrix.mul_apply,Fin.sum_univ_succ]
    linear_combination fit i j
  have count := Matrix.rank_add_rank_le_card_of_mul_eq_zero zero
  rw [Matrix.rank_transpose, ru.rank_matrix, rv.rank_matrix] at count
  norm_num at count


/-- The norm expansion for a whole balanced edge chain with signed weights. -/
theorem chain_norm {ι : Type*} (s : Finset ι) (c h p : ι → ℝ)
    (α B : ℝ) (root : α^2 = 2) :
    ∑ i ∈ s, c i * ((p i)^2-2*(B*h i)^2) =
      2*α*B*((∑ i ∈ s, c i*(h i*p i))-α*B*(∑ i ∈ s, c i*(h i)^2))
        + ∑ i ∈ s, c i*(p i-α*B*h i)^2 := by
  calc
    _ = ∑ i ∈ s, (2*α*B*(c i*(h i*p i)-α*B*(c i*(h i)^2)) +
        c i*(p i-α*B*h i)^2) := by
      apply sum_congr rfl
      intro i _
      linear_combination c i * B^2 * (h i)^2 * root
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum]

/-- The two child graphs and a crossing matching fit the binary-cut budget. -/
theorem binary_cut_budget (a b : ℕ) :
    a*Nat.log 2 a+b*Nat.log 2 b+min a b ≤ (a+b)*Nat.log 2 (a+b) := by
  have ordered (x y : ℕ) (le : x ≤ y) :
      x*Nat.log 2 x + y*Nat.log 2 y + x ≤ (x+y)*Nat.log 2 (x+y) := by
    by_cases z : x=0
    · simp [z]
    have hx : Nat.log 2 x+1 ≤ Nat.log 2 (x+y) := by
      rw [← Nat.log_mul_base (by decide : 1<2) z]
      exact Nat.log_mono_right (by omega)
    have hy := Nat.log_mono_right (b := 2) (show y ≤ x+y by omega)
    calc
      _ = x*(Nat.log 2 x+1)+y*Nat.log 2 y := by ring
      _ ≤ x*Nat.log 2 (x+y)+y*Nat.log 2 (x+y) :=
        Nat.add_le_add (Nat.mul_le_mul_left x hx) (Nat.mul_le_mul_left y hy)
      _ = _ := by ring
  rcases le_total a b with ab|ba
  · simpa [min_eq_left ab] using ordered a b ab
  · simpa [min_eq_right ba, Nat.add_comm] using ordered b a ba

/-- Three is inert for the quadratic form, including primitive pairs with
one zero coordinate. -/
theorem inert_three (a b : ℤ) :
    3 ∣ a^2-2*b^2 ↔ 3 ∣ a ∧ 3 ∣ b := by
  constructor
  · intro d
    have hz : ((a : ZMod 3)^2-2*(b : ZMod 3)^2) = 0 := by
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2-2*b^2) 3).mpr d
    have all : ∀ x y : ZMod 3, x^2-2*y^2=0 → x=0 ∧ y=0 := by decide
    obtain ⟨ha,hb⟩ := all _ _ hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha,
      (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    exact ⟨3*(u^2-2*v^2),by ring⟩


/-- Three different parameters determine a quadratic over any field. -/
theorem quadratic_three {K : Type*} [Field K] {A B C u v w : K}
    (uv : u≠v) (uw : u≠w) (vw : v≠w)
    (hu : A*u^2+B*u+C=0) (hv : A*v^2+B*v+C=0) (hw : A*w^2+B*w+C=0) :
    A=0 ∧ B=0 ∧ C=0 := by
  have first : (u-v)*(A*(u+v)+B)=0 := by linear_combination hu-hv
  have second : (u-w)*(A*(u+w)+B)=0 := by linear_combination hu-hw
  have one := (mul_eq_zero.mp first).resolve_left (sub_ne_zero.mpr uv)
  have two := (mul_eq_zero.mp second).resolve_left (sub_ne_zero.mpr uw)
  have top : A*(v-w)=0 := by linear_combination one-two
  have az := (mul_eq_zero.mp top).resolve_right (sub_ne_zero.mpr vw)
  subst A
  simp at one
  subst B
  simpa using hu

/-- On an affine target line, three common ratios force equality of the
two signed norms and orthogonality of the direction and the source chord. -/
theorem line_ratio_orthogonal {K : Type*} [Field K] [DecidableEq K] (two : (2:K)≠0)
    (x y s t d e x₀ y₀ c : K) (u v w : K)
    (uv : u≠v) (uw : u≠w) (vw : v≠w) (regular : d^2-2*e^2 ≠ 0)
    (fit : ∀ z ∈ ({u,v,w}:Finset K),
      (x₀+d*z-x)^2-2*(y₀+e*z-y)^2 = c*((x₀+d*z-s)^2-2*(y₀+e*z-t)^2)) :
    c=1 ∧ (s-x)*d-2*(t-y)*e=0 := by
  classical
  let A := (1-c)*(d^2-2*e^2)
  let B := 2*((x₀-x)*d-2*(y₀-y)*e-c*((x₀-s)*d-2*(y₀-t)*e))
  let C := (x₀-x)^2-2*(y₀-y)^2-c*((x₀-s)^2-2*(y₀-t)^2)
  have zero (z : K) (hz : z∈({u,v,w}:Finset K)) : A*z^2+B*z+C=0 := by
    dsimp [A,B,C]
    linear_combination fit z hz
  obtain ⟨az,bz,_⟩ := quadratic_three uv uw vw (zero u (by simp)) (zero v (by simp))
    (zero w (by simp))
  have one : c=1 := by
    have := (mul_eq_zero.mp az).resolve_right regular
    linear_combination -this
  refine ⟨one,?_⟩
  subst c
  dsimp [B] at bz
  apply (mul_eq_zero.mp (show 2*((s-x)*d-2*(t-y)*e)=0 by linear_combination bz)).resolve_left two


/-- The mixed moment of a four-cycle has two nonzero chord factors. -/
theorem rectangle_moment (x x' y y' : ℤ) :
    (y-x)^2+(y'-x')^2-(y'-x)^2-(y-x')^2 =
      -2*(x'-x)*(y'-y) := by ring

/-- Coefficient matrix of squared norm distances restricted to two physical
lines. Its determinant detects both isotropic directions and orthogonality. -/
theorem two_lines_det {K : Type*} [CommRing K]
    (c a b nv nw inner : K) :
    Matrix.det (!![c, a, nw; b, -2*inner, 0; nv, 0, 0] : Matrix (Fin 3) (Fin 3) K)
      = 2*nv*nw*inner := by
  simp [Matrix.det_fin_three]; ring

/-- A right inverse identifies the complementary projection in the distance
matrix obstruction, with the order of the rectangular products explicit. -/
theorem complementary_identity {K : Type*} [CommRing K]
    (U : Matrix (Fin 3) (Fin 4) K) (V : Matrix (Fin 4) (Fin 3) K)
    (S : Matrix (Fin 4) (Fin 3) K) (T : Matrix (Fin 3) (Fin 4) K)
    (A L : Matrix (Fin 3) (Fin 3) K) (c : K) (TV : T*V=1)
    (model : U*V=A+c • L) :
    1 = T*S*A + T*(1-S*U)*V + c • (T*S*L) := by
  calc
    1 = T*V := TV.symm
    _ = (T*S)*(U*V) + T*(1-S*U)*V := by
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    _ = _ := by rw [model, Matrix.mul_add, Matrix.mul_smul]; abel


/-- Centering the norm distances leaves the two-dimensional bilinear form. -/
theorem center_form {K : Type*} [CommRing K] (a x b y c u d v : K) :
    ((d-b)^2-2*(v-y)^2) - ((d-a)^2-2*(v-x)^2) -
      ((c-b)^2-2*(u-y)^2) + ((c-a)^2-2*(u-x)^2) =
      -2*((b-a)*(d-c)-2*(y-x)*(v-u)) := by ring

/-- The first nontrivial determinant of the centered matrix is a product of
the two oriented areas, with the actual coefficient −8. -/
theorem centered_det {K : Type*} [CommRing K] (a x b y c u d v : K) :
    (-2*(a*c-2*x*u))*(-2*(b*d-2*y*v)) -
    (-2*(a*d-2*x*v))*(-2*(b*c-2*y*u)) =
      -8*(a*y-b*x)*(c*v-d*u) := by ring

/-- The first lift from a repunit records the time label itself. -/
theorem binomial_first_lift (G : ℤ) (j : ℕ) :
    ∃ h : ℤ, (1+G)^j=1+(j:ℤ)*G+G^2*h := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨h,hh⟩ := ih
    refine ⟨j+h*(1+G),?_⟩
    rw [pow_succ,hh]
    push_cast
    ring

end DecimalBlocks.PrimeWindowSpreadEdges
