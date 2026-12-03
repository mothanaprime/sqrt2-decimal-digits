import Mathlib.Tactic

namespace DecimalBlocks.FiniteCouplingReverseHolder

open Finset
open scoped BigOperators

private theorem weighted_cs {ι : Type*} [Fintype ι] (w r a b : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, (r i)^2 = a i*b i) :
    (∑ i, w i*r i)^2 ≤ (∑ i, w i*a i)*(∑ i, w i*b i) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
  · exact fun i _ => mul_nonneg (hw i) (ha i)
  · exact fun i _ => mul_nonneg (hw i) (hb i)
  · intro i _
    rw [mul_pow, hab]; ring

private theorem left_marginal {A B : Type*} [Fintype A] [Fintype B]
    (w : A × B → ℝ) (p f : A → ℝ) (row : ∀ i, ∑ j, w (i,j) = p i) :
    (∑ z, w z*f z.1) = ∑ i, p i*f i := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul, row]

private theorem right_marginal {A B : Type*} [Fintype A] [Fintype B]
    (w : A × B → ℝ) (q g : B → ℝ) (col : ∀ j, ∑ i, w (i,j) = q j) :
    (∑ z, w z*g z.2) = ∑ j, q j*g j := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, col]

/-- A finite coupling which dominates one half times the product law satisfies
the reverse Hölder inequality with exponents (1/2,1/2). -/
theorem reverse_holder_half {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (π : A × B → ℝ) (f : A → ℝ) (g : B → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (psum : ∑ i, p i = 1) (qsum : ∑ j, q j = 1)
    (row : ∀ i, ∑ j, π (i,j) = p i) (col : ∀ j, ∑ i, π (i,j) = q j)
    (dom : ∀ i j, p i*q j/2 ≤ π (i,j))
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) :
    (∑ i, p i*Real.sqrt (f i))^2 * (∑ j, q j*Real.sqrt (g j))^2 ≤
      ∑ z, π z*(f z.1*g z.2) := by
  classical
  let G := ∑ j, q j*g j
  let σ (z : A × B) := 2*π z-p z.1*q z.2
  let t (j : B) := (G+g j)/2
  have hG : 0 ≤ G := sum_nonneg fun j _ => mul_nonneg (hq j) (hg j)
  have mass : 0 ≤ ∑ z, π z*(f z.1*g z.2) := sum_nonneg fun z _ =>
    mul_nonneg ((div_nonneg (mul_nonneg (hp z.1) (hq z.2)) (by norm_num)).trans (dom z.1 z.2))
      (mul_nonneg (hf z.1) (hg z.2))
  rcases hG.eq_or_lt with hzero | hpos
  · have cs := weighted_cs q (fun j => Real.sqrt (g j)) g (fun _ => 1)
      hq hg (fun _ => by norm_num) (fun j => by simp [Real.sq_sqrt (hg j)])
    simp only [mul_one, qsum] at cs
    change (∑ j, q j*Real.sqrt (g j))^2 ≤ G at cs
    rw [←hzero] at cs
    rw [le_antisymm cs (sq_nonneg _),mul_zero]
    exact mass
  have ht (j) : 0 < t j := by dsimp [t]; linarith [hg j]
  have hσ (z : A × B) : 0 ≤ σ z := by dsimp [σ]; linarith [dom z.1 z.2]
  have sr (i) : ∑ j, σ (i,j) = p i := by
    simp [σ, sum_sub_distrib, ←mul_sum, row, qsum]
    ring
  have sc (j) : ∑ i, σ (i,j) = q j := by
    simp [σ, sum_sub_distrib, ←mul_sum, ←sum_mul, col, psum]
    ring
  let u := ∑ j, q j*(1/t j)
  have hu : 0 ≤ u := sum_nonneg fun j _ => mul_nonneg (hq j) (div_nonneg zero_le_one (ht j).le)
  have sep : (∑ z : A×B, p z.1*q z.2*(f z.1*g z.2)) = (∑ i, p i*f i)*G := by
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ (i:A) (j:B), p i*q j*(f i*g j) = p i*f i*(q j*g j) by intros; ring]
    simp only [←mul_sum, ←sum_mul, G]
  have mixed : (∑ z, σ z*(f z.1*t z.2)) = ∑ z, π z*(f z.1*g z.2) := by
    calc
      _ = ∑ z, (π z*(f z.1*g z.2) + G/2*(σ z*f z.1) -
            (1/2:ℝ)*(p z.1*q z.2*(f z.1*g z.2))) := by
          apply sum_congr rfl; intro z _; dsimp [σ,t]; ring
      _ = _ := by
        rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,left_marginal σ p f sr,sep]
        ring
  have first := weighted_cs σ (fun z => Real.sqrt (f z.1)) (fun z => f z.1*t z.2)
    (fun z => 1/t z.2) hσ (fun z => mul_nonneg (hf _) (ht _).le)
    (fun z => div_nonneg zero_le_one (ht z.2).le) (fun z => by rw [Real.sq_sqrt (hf _)]; field_simp [(ht _).ne'])
  rw [left_marginal σ p (fun i => Real.sqrt (f i)) sr, mixed, right_marginal σ q (fun j => 1/t j) sc] at first
  change _ ≤ _ * u at first
  have et : (∑ j, q j*t j) = G := by
    calc
      _ = ∑ j, (G/2*q j + (1/2:ℝ)*(q j*g j)) := by
        apply sum_congr rfl; intro j _; dsimp [t]; ring
      _ = _ := by rw [sum_add_distrib,←mul_sum,←mul_sum,qsum]; dsimp [G]; ring
  have egt : (∑ j, q j*(g j/t j)) = 2-G*u := by
    calc
      _ = ∑ j, (2*q j - G*(q j*(1/t j))) := by
        apply sum_congr rfl; intro j _
        field_simp [(ht j).ne']
        dsimp [t]; ring
      _ = _ := by rw [sum_sub_distrib,←mul_sum,←mul_sum,qsum]; simp [u]
  have second := weighted_cs q (fun j => Real.sqrt (g j)) (fun j => g j/t j) t
    hq (fun j => div_nonneg (hg _) (ht _).le) (fun j => (ht j).le)
    (fun j => by rw [Real.sq_sqrt (hg _)]; field_simp [(ht _).ne'])
  rw [egt,et] at second
  have cap : (∑ j, q j*Real.sqrt (g j))^2*u ≤ 1 :=
    (mul_le_mul_of_nonneg_right second hu).trans (by nlinarith [sq_nonneg (G*u-1)])
  calc
    _ ≤ ((∑ z, π z*(f z.1*g z.2))*u)*(∑ j, q j*Real.sqrt (g j))^2 :=
      mul_le_mul_of_nonneg_right first (sq_nonneg _)
    _ = (∑ z, π z*(f z.1*g z.2))*((∑ j, q j*Real.sqrt (g j))^2*u) := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left cap mass

end DecimalBlocks.FiniteCouplingReverseHolder
