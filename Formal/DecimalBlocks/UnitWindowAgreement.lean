import DecimalBlocks.UnitWindowSieve
import Mathlib.Algebra.Order.Chebyshev

namespace DecimalBlocks.UnitWindowAgreement

open Finset

/-- Finite list recovery. Common fits on a tuple with nonzero determinant
are rare; tuples with zero determinant have bounded interpolation fibers.
The resulting estimate uses the *same* rows across all prime-power layers. -/
theorem agreement_bound {ι : Type*} [DecidableEq ι]
    (tuples : Finset ι) (zeroDet : ι → Prop) [DecidablePred zeroDet]
    (mass : ι → ℝ) {M K eps c : ℝ} (n : ℕ)
    (hM : 0<M) (hε : 0≤eps) (hc : eps<c)
    (total : c*M^(n+1) ≤ ∑ t ∈ tuples, mass t)
    (count : (tuples.card : ℝ) ≤ M^(n+1))
    (sparse : ∀ t ∈ tuples, ¬zeroDet t → mass t ≤ eps)
    (bounded : ∀ t ∈ tuples, mass t ≤ 1)
    (fibers : ((tuples.filter zeroDet).card : ℝ) ≤ M^n*K) :
    M ≤ K/(c-eps) := by
  let bad := tuples.filter zeroDet
  let rest := tuples.filter (fun t => ¬ zeroDet t)
  have both : (∑ t ∈ bad, mass t) + (∑ t ∈ rest, mass t) = ∑ t ∈ tuples, mass t :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hb : ∑ t ∈ bad, mass t ≤ M^n*K := by
    calc
      _ ≤ ∑ _ ∈ bad, (1:ℝ) := by
        apply sum_le_sum
        intro t ht
        exact bounded t (mem_filter.mp ht).1
      _ = (bad.card : ℝ) := by simp
      _ ≤ _ := fibers
  have hr : ∑ t ∈ rest, mass t ≤ eps*M^(n+1) := by
    have hcard : (rest.card : ℝ) ≤ M^(n+1) :=
      (by exact_mod_cast (card_le_card (filter_subset (fun t => ¬zeroDet t) tuples)) :
        (rest.card : ℝ) ≤ (tuples.card : ℝ)).trans count
    calc
      _ ≤ ∑ _ ∈ rest, eps := by
        apply sum_le_sum
        intro t ht
        exact sparse t (mem_filter.mp ht).1 (mem_filter.mp ht).2
      _ = eps*(rest.card : ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard hε
  have h : (c-eps)*M^(n+1) ≤ M^n*K := by linarith
  apply (le_div_iff₀ (sub_pos.mpr hc)).2
  apply le_of_mul_le_mul_left (a:=M^n) _ (pow_pos hM n)
  calc M^n*(M*(c-eps)) = (c-eps)*M^(n+1) := by ring
       _ ≤ _ := h

/-- Distinct canonical exponents agree at every level of a divisor if
and only if their difference is annihilated in the projective group. -/
theorem common_layer_iff {G : Type*} [Group G] (u : G) (m n : ℤ) :
    u^m=u^n ↔ u^(m-n)=1 := by rw [zpow_sub, ← div_eq_mul_inv, div_eq_one]

/-- The weighted sum of squared bucket occupancies controls the square of
the weighted total coverage. Empty layers and unoccupied buckets are allowed. -/
theorem weighted_list_collision {J : Type*} (layers : Finset J) (L : ℕ)
    (w : J → ℝ) (n : J → Fin L → ℝ) {θ M : ℝ}
    (hθM : 0 ≤ θ*M) (hw : ∀ j ∈ layers, 0 ≤ w j)
    (hprob : ∑ j ∈ layers, w j = 1)
    (coverage : θ*M ≤ ∑ j ∈ layers, w j * ∑ c, n j c) :
    θ^2*M^2 ≤ L * ∑ j ∈ layers, w j * ∑ c, (n j c)^2 := by
  have layer (j : J) : (∑ c, n j c)^2 ≤ (L : ℝ) * ∑ c, (n j c)^2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := n j))
  calc
    θ^2*M^2 = (θ*M)^2 := (mul_pow ..).symm
    _ ≤ (∑ j ∈ layers, w j * ∑ c, n j c)^2 := by
      simpa only [sq] using mul_self_le_mul_self hθM coverage
    _ ≤ (∑ j ∈ layers, w j) * ∑ j ∈ layers, w j * (∑ c, n j c)^2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul layers hw
        (fun j hj => mul_nonneg (hw j hj) (sq_nonneg _)) (fun j _ => by ring)
    _ = ∑ j ∈ layers, w j * (∑ c, n j c)^2 := by rw [hprob, one_mul]
    _ ≤ ∑ j ∈ layers, w j * (L * ∑ c, (n j c)^2) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (layer j) (hw j hj)
    _ = _ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun j _ => by ring

/-- The finite collision estimate with actual partial bucket assignments.
`none` denotes a row outside the layer's list. At most `B` rows have the
same exponent as any given row. Pairs of different exponents have weighted
agreement at most `eps`. -/
theorem weighted_list_row_bound {J I E : Type*} [DecidableEq E]
    (layers : Finset J) (rows : Finset I) (L : ℕ) (w : J → ℝ)
    (label : J → I → Option (Fin L)) (exponent : I → E) {θ eps B : ℝ}
    (nonempty : rows.Nonempty) (hθ : 0 ≤ θ) (hε : 0 ≤ eps)
    (hw : ∀ j ∈ layers, 0 ≤ w j) (hprob : ∑ j ∈ layers, w j = 1)
    (coverage : θ*rows.card ≤ ∑ j ∈ layers, w j *
      ∑ i ∈ rows, if label j i = none then (0 : ℝ) else 1)
    (multiplicity : ∀ i ∈ rows, ((rows.filter (fun t => exponent t = exponent i)).card : ℝ) ≤ B)
    (cross : ∀ i ∈ rows, ∀ t ∈ rows, exponent i ≠ exponent t →
      (∑ j ∈ layers, if label j i ≠ none ∧ label j i = label j t then w j else 0) ≤ eps)
    (gap : L*eps < θ^2) :
    (rows.card : ℝ) ≤ B*L/(θ^2-L*eps) := by
  classical
  let f (j : J) (i : I) (c : Fin L) : ℝ := if label j i = some c then 1 else 0
  let n (j : J) (c : Fin L) := ∑ i ∈ rows, f j i c
  let g (j : J) (i t : I) : ℝ :=
    if label j i ≠ none ∧ label j i = label j t then w j else 0
  have covered (j : J) :
      (∑ c, n j c) = ∑ i ∈ rows, if label j i = none then (0 : ℝ) else 1 := by
    dsimp [n]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    cases h : label j i <;> simp [f,h]
  have low := weighted_list_collision layers L w n
    (show 0 ≤ θ*(rows.card : ℝ) by positivity) hw hprob
    (by simpa only [covered] using coverage)
  have dot (j : J) (i t : I) : w j * (∑ c, f j i c * f j t c) = g j i t := by
    cases x : label j i with
    | none => simp [f, g, x]
    | some a =>
      cases y : label j t with
      | none => simp [f, g, x, y]
      | some b =>
        by_cases h : a = b
        · subst b
          simp [f, g, x, y, ← ite_mul]
        · simp [f, g, x, y, h, Ne.symm h, ← ite_mul]
  have energy (j : J) :
      w j * (∑ c, (n j c)^2) = ∑ i ∈ rows, ∑ t ∈ rows, g j i t := by
    dsimp [n]
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by simpa only [mul_sum] using dot j i t
  have row_cap (i : I) (hi : i ∈ rows) :
      (∑ t ∈ rows, ∑ j ∈ layers, g j i t) ≤ B + rows.card*eps := by
    calc
      _ ≤ ∑ t ∈ rows, ((if exponent t = exponent i then (1 : ℝ) else 0) + eps) := by
        apply sum_le_sum
        intro t ht
        by_cases h : exponent t = exponent i
        · have ub : ∑ j ∈ layers, g j i t ≤ ∑ j ∈ layers, w j := by
            apply sum_le_sum
            intro j hj
            dsimp [g]
            split_ifs <;> simp [hw j hj]
          simp only [h, if_true]
          linarith [hprob]
        · simpa [h, g] using cross i hi t ht (Ne.symm h)
      _ = ((rows.filter (fun t => exponent t = exponent i)).card : ℝ) + rows.card*eps := by
        simp [sum_add_distrib]
      _ ≤ _ := add_le_add_right (multiplicity i hi) _
  have total :
      (∑ j ∈ layers, w j * ∑ c, (n j c)^2) ≤ rows.card * (B + rows.card*eps) := by
    simp_rw [energy]
    rw [sum_comm]
    calc
      _ = ∑ i ∈ rows, ∑ t ∈ rows, ∑ j ∈ layers, g j i t := by
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _i ∈ rows, (B + rows.card*eps) := sum_le_sum row_cap
      _ = _ := by simp [mul_add]
  have h := low.trans (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg L))
  have card_pos : 0 < (rows.card : ℝ) := by exact_mod_cast nonempty.card_pos
  apply (le_div_iff₀ (sub_pos.mpr gap)).2
  apply le_of_mul_le_mul_left (a := (rows.card : ℝ)) _ card_pos
  nlinarith only [h]

end DecimalBlocks.UnitWindowAgreement
