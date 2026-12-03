import Mathlib

/-! Clearing two related square fits. The proof works over any field.
The rational-root interpretation in the note uses characteristic 97. -/
namespace DecimalBlocks.CarryShiftLinearRank

open Polynomial
variable {F : Type*} [Field F]

noncomputable def cleared (U V W Y H K : F[X]) : F[X] :=
  (K^2 * (W * V - U * Y) - H^2 * V * Y)^2 -
  4 * H^2 * K^2 * U * V * Y^2

theorem congruent (U V W Y H K G T : F[X]) (N : ℕ)
    (a : X^N ∣ U - V * G^2)
    (b : X^N ∣ W - Y * T^2)
    (c : X^N ∣ H - K * (T - G)) :
    X^N ∣ cleared U V W Y H K := by
  let I := Ideal.span ({X^N} : Set F[X])
  let f := Ideal.Quotient.mk I
  have zero (P : F[X]) : X^N ∣ P ↔ f P = 0 := by
    exact Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  have ha := (zero _).mp a
  have hb := (zero _).mp b
  have hc := (zero _).mp c
  simp only [map_sub, map_mul, map_pow, sub_eq_zero] at ha hb hc
  apply (zero _).mpr
  simp only [cleared, map_sub, map_mul, map_pow, map_ofNat, ha, hb, hc]
  ring

theorem degree_bound (U V W Y H K : F[X]) (r s m : ℕ)
    (u : U.natDegree ≤ r) (v : V.natDegree ≤ r)
    (w : W.natDegree ≤ s) (y : Y.natDegree ≤ s)
    (h : H.natDegree ≤ m+1) (k : K.natDegree ≤ 1) :
    (cleared U V W Y H K).natDegree ≤ 2*(r+s) + 4*m + 4 := by
  have mul {P Q : F[X]} {i j : ℕ} (a : P.natDegree ≤ i) (b : Q.natDegree ≤ j) :
      (P*Q).natDegree ≤ i+j := natDegree_mul_le.trans (Nat.add_le_add a b)
  have sq {P : F[X]} {i : ℕ} (a : P.natDegree ≤ i) :
      (P^2).natDegree ≤ 2*i := natDegree_pow_le.trans (Nat.mul_le_mul_left _ a)
  have sub {P Q : F[X]} {i : ℕ} (a : P.natDegree ≤ i) (b : Q.natDegree ≤ i) :
      (P-Q).natDegree ≤ i := (natDegree_sub_le _ _).trans (max_le a b)
  have cross : (W*V-U*Y).natDegree ≤ r+s := by
    exact sub ((mul w v).trans (by omega)) (mul u y)
  have num : (K^2 * (W * V - U * Y) - H^2 * V * Y).natDegree ≤ 2*(m+1)+r+s := by
    exact sub ((mul (sq k) cross).trans (by omega)) (mul (mul (sq h) v) y)
  have four : (4 : F[X]).natDegree ≤ 0 := by simp
  exact sub ((sq num).trans (by omega))
    ((mul (mul (mul (mul (mul four (sq h)) (sq k)) u) v) (sq y)).trans (by omega))

/-- If the two fitted lengths are small enough, the cleared relation
is an exact polynomial identity. -/
theorem exact_square (U V W Y H K G T : F[X]) (N r s m : ℕ)
    (a : X^N ∣ U - V * G^2)
    (b : X^N ∣ W - Y * T^2)
    (c : X^N ∣ H - K * (T - G))
    (u : U.natDegree ≤ r) (v : V.natDegree ≤ r)
    (w : W.natDegree ≤ s) (y : Y.natDegree ≤ s)
    (h : H.natDegree ≤ m+1) (k : K.natDegree ≤ 1)
    (gap : 2*(r+s)+4*m+4 < N) :
    (K^2 * (W * V - U * Y) - H^2 * V * Y)^2 =
      4 * H^2 * K^2 * U * V * Y^2 := by
  apply sub_eq_zero.mp
  change cleared U V W Y H K = 0
  by_contra ne
  have lower := natDegree_le_of_dvd (congruent U V W Y H K G T N a b c) ne
  rw [natDegree_X_pow] at lower
  exact (not_le_of_gt gap) (lower.trans (degree_bound U V W Y H K r s m u v w y h k))

/-- The extreme shifts 20 and 29 give the same wrap bit outside the 7 interval. -/
theorem wrap_agrees (x a b : ℝ) (ha : 20 ≤ a) (ha' : a ≤ 29)
    (hb : 20 ≤ b) (hb' : b ≤ 29)
    (hx : x < 7/10 ∨ 8/10 ≤ x) :
    (1 ≤ x + a/99 ↔ 1 ≤ x + b/99) := by
  rcases hx with h|h <;> constructor <;> intro h' <;> linarith

section Order

variable {R : Type*} [CommRing R]

/-- Common square terms cancel when two carry series are subtracted. -/
theorem difference [IsDomain R] (P K g h c d L : R) (hne : P ≠ 0)
    (hc : P*c = g^2-K) (hd : P*d = h^2-K) (hl : h-g = P*L) :
    d-c = L*(h+g) := by
  apply mul_left_cancel₀ hne
  calc
    P * (d-c) = h^2-g^2 := by rw [mul_sub,hd,hc]; ring
    _ = (h-g)*(h+g) := by ring
    _ = P * (L*(h+g)) := by rw [hl,mul_assoc]

/-- Three equal-step shifts leave a sum supported by the two wrap indicators. -/
theorem second_difference (P D g h k a b c L U V : R)
    (h₁ : b-a = (D*U+L)*(h+g))
    (h₂ : c-b = (D*V+L)*(k+h))
    (h₃ : k-g = P*(D*(U+V)+2*L)) :
    c-2*b+a-2*P*L^2 =
      D*(V*(k+h)-U*(h+g)+P*L*(U+V)) := by
  linear_combination h₂ - h₁ + L*h₃

/-- The high-coefficient relation used in the two-column rank test. -/
theorem pair_relation (g h k : R) :
    k*((g+h)^2-g^2)-h*((g+k)^2-g^2) = h*k*(h-k) := by ring

theorem block_cost (u t : ℤ) (hu : 0 ≤ u ∧ u < 100) (ht : 0 ≤ t ∧ t ≤ 2)
    (h1 : t = 1 → 70 ≤ u ∧ u < 80) (h2 : t = 2 → 79 ≤ u) :
    11 + 2*(if u ≠ 80 then 1 else 0) - 4*(if 70 ≤ u ∧ u < 80 then 1 else 0)
      + 81*(if t=1 then 1 else 0) ≤ 2*u+49-99*t := by
  split_ifs <;> omega

theorem block_size (a b : ℤ) (ha : 0 ≤ a ∧ a < 100) (hb : 0 ≤ b ∧ b < 100)
    (hd : b-a = 9 ∨ b-a = 10 ∨ b-a = -91 ∨ b-a = -90) :
    9 ≤ a+b ∧ a+b ≤ 189 := by omega

theorem point_count {ι : Type*} (I : Finset ι) (N G : ℤ)
    (h u : ι → ℤ) (hh : ∀ i ∈ I, 0 ≤ h i) (hu : ∀ i ∈ I, u i ≤ 189*99)
    (lower : 9*99*(N-1) ≤ G)
    (order : 9*G ≤ 99*∑ i ∈ I, h i*u i) :
    N-1 ≤ 231*∑ i ∈ I, h i := by
  have bound : (∑ i ∈ I, h i*u i) ≤ (∑ i ∈ I, h i)*(189*99) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hu i hi) (hh i hi))
  linarith

theorem negative_threshold (N G L M K c : ℤ)
    (hk : K ≤ M)
    (lower : 99*(11*N + 2*L - 4*M + 81*K - 96) ≤ G)
    (upper : c ≤ 99*(189*99)*K - 9*G) :
    c ≤ -9801*N - 18*99*L + 18018*99*M + 864*99 := by
  linarith

end Order
end DecimalBlocks.CarryShiftLinearRank
