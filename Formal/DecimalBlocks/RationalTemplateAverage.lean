import Mathlib.Tactic

/-! Mean distance to an integer on a finite rational grid, and one common column
for finitely many rows whose means are known. -/

namespace DecimalBlocks.RationalTemplateAverage

open Finset

/-- Sum of the numerators of the distances ||j/q||, for 0 ≤ j < q. -/
def mass (q : ℕ) : ℕ := ∑ j ∈ range q, min j (q-j)

lemma mass_add_two (n : ℕ) : mass (n+2) = mass n + n + 1 := by
  unfold mass
  rw [sum_range_succ']
  have h : (∑ j ∈ range (n+1), min (j+1) (n+2-(j+1))) =
      ∑ j ∈ range (n+1), (min j (n-j) + 1) := by
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    omega
  rw [h, sum_add_distrib, sum_range_succ]
  simp
  omega

lemma mass_even (m : ℕ) : mass (2*m) = m*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, mass_add_two, ih]
    ring

lemma mass_odd (m : ℕ) : mass (2*m+1) = m*(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, mass_add_two, ih]
    ring

theorem mass_eq_quarter (q : ℕ) : mass q = q^2 / 4 := by
  have hp : q = 2*(q/2) ∨ q = 2*(q/2)+1 := by omega
  generalize hm : q/2 = m at hp
  rcases hp with h | h
  · rw [h, mass_even, show (2*m)^2 = 4*(m*m) by ring]
    omega
  · rw [h, mass_odd, show (2*m+1)^2 = 4*(m*(m+1))+1 by ring]
    omega

theorem nine_mass_ge {q : ℕ} (hq : 2 ≤ q) : 2*q^2 ≤ 9*mass q := by
  have hp : q = 2*(q/2) ∨ q = 2*(q/2)+1 := by omega
  generalize hm : q/2 = m at hp
  rcases hp with h | h
  · rw [h, mass_even]
    nlinarith
  · have hmpos : 1 ≤ m := by omega
    have hsq : 1*1 ≤ m*m := Nat.mul_le_mul hmpos hmpos
    rw [h, mass_odd]
    nlinarith

/-- The rational mean is at least 2/9, with equality at order three. -/
theorem grid_mean {q : ℕ} (hq : 2 ≤ q) :
    (2/9 : ℚ) ≤ ((mass q : ℚ) / q) / q := by
  have hp : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hn : 2*(q:ℚ)^2 ≤ 9*(mass q:ℚ) := by exact_mod_cast nine_mass_ge hq
  apply (le_div_iff₀ hp).2
  apply (le_div_iff₀ hp).2
  nlinarith

/-- Numerator of the circular distance of the multiplier k in a row r modulo q. -/
def rowNumerator (q r k : ℕ) : ℕ :=
  min ((k*r)%q) (q - (k*r)%q)

theorem coprime_row_mass {q r : ℕ} (hq : 0 < q) (hr : q.Coprime r) :
    (∑ k ∈ range q, rowNumerator q r k) = mass q := by
  let f (x : Fin q) : Fin q := ⟨(x.val * r) % q, Nat.mod_lt _ hq⟩
  have inj : Function.Injective f := by
    intro x y h
    have eqmod : x.val * r ≡ y.val * r [MOD q] := congrArg Fin.val h
    have heq := Nat.ModEq.cancel_right_of_coprime hr eqmod
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using heq
  have perm := (Finite.injective_iff_bijective.mp inj).sum_comp (fun x : Fin q => min x.val (q-x.val))
  unfold mass
  rw [← Fin.sum_univ_eq_sum_range (rowNumerator q r), ← Fin.sum_univ_eq_sum_range]
  exact perm

theorem repeated_row_mass {q r : ℕ} (hq : 0 < q) (hr : q.Coprime r) (g : ℕ) :
    (∑ k ∈ range (g*q), rowNumerator q r k) = g * mass q := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul]
    apply congrArg (g * mass q + ·)
    rw [← coprime_row_mass hq hr]
    apply sum_congr rfl
    intro k _
    have hm : (g*q + k)*r % q = k*r % q := by
      rw [show (g*q+k)*r = k*r + q*(g*r) by ring, Nat.add_mul_mod_self_left]
    simp only [rowNumerator, hm]

theorem common_factor_row (g q r k : ℕ) :
    rowNumerator (g*q) (g*r) k = g * rowNumerator q r k := by
  have hm : k*(g*r)%(g*q) = g*((k*r)%q) := by
    rw [show k*(g*r)=g*(k*r) by ring, Nat.mul_mod_mul_left]
  unfold rowNumerator
  rw [hm, ← Nat.mul_sub_left_distrib]
  exact Nat.mul_min_mul_left ..

/-- The whole row is covered even when its order q is a proper divisor of the
full period g*q. After reduction the numerator r is coprime to q. -/
theorem row_mean_bound (g q r : ℕ) (hq : 2 ≤ q) (hr : q.Coprime r) :
    2*(g*q)^2 ≤ 9 * ∑ k ∈ range (g*q), rowNumerator (g*q) (g*r) k := by
  simp_rw [common_factor_row, ← Finset.mul_sum]
  rw [repeated_row_mass (by omega) hr]
  calc
    2*(g*q)^2 = g^2*(2*q^2) := by ring
    _ ≤ g^2*(9*mass q) := Nat.mul_le_mul_left _ (nine_mass_ge hq)
    _ = _ := by ring

/-- Reduced order expressed by gcd. -/
theorem row_mean_bound_gcd (q r : ℕ) (hq : 0 < q) (order : 2 ≤ q / q.gcd r) :
    2*q^2 ≤ 9 * ∑ k ∈ range q, rowNumerator q r k := by
  let g := q.gcd r
  have hg : 0 < g := Nat.gcd_pos_of_pos_left r hq
  have hq' : g * (q/g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)
  have hr' : g * (r/g) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)
  have hc : (q/g).Coprime (r/g) := Nat.coprime_div_gcd_div_gcd hg
  simpa only [hq', hr'] using row_mean_bound g (q/g) (r/g) order hc

/-- A single multiplier works for all rows after their contributions are added. -/
theorem exists_common_column {n q : ℕ} (hq : 0 < q) (f : Fin n → Fin q → ℚ) (c : ℚ)
    (row : ∀ j, (q : ℚ)*c ≤ ∑ k, f j k) :
    ∃ k, (n : ℚ)*c ≤ ∑ j, f j k := by
  letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  by_contra! bad
  have lower := Finset.sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => row j)
  have upper := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Fin q)))
    Finset.univ_nonempty (fun k _ => bad k)
  rw [Finset.sum_comm] at lower
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lower upper
  linarith [mul_left_comm (q : ℚ) (n : ℚ) c]

/-- For rows with possibly different reduced orders, choose one common k in
the full period. The summands are exactly the rational circular distances. -/
theorem common_multiplier_distance {n q : ℕ} (hq : 0 < q) (r : Fin n → ℕ)
    (orders : ∀ j, 2 ≤ q / q.gcd (r j)) :
    ∃ k : Fin q, (n : ℚ) * (2/9) ≤
      ∑ j, (rowNumerator q (r j) k.val : ℚ) / q := by
  apply exists_common_column hq
  intro j
  have hn := row_mean_bound_gcd q (r j) hq (orders j)
  rw [← Fin.sum_univ_eq_sum_range] at hn
  have hh : (2:ℚ)*(q:ℚ)^2 ≤ 9*(∑ k : Fin q, (rowNumerator q (r j) k.val : ℚ)) := by
    exact_mod_cast hn
  rw [← Finset.sum_div, le_div_iff₀ (show (0:ℚ) < q by exact_mod_cast hq)]
  nlinarith

end DecimalBlocks.RationalTemplateAverage
