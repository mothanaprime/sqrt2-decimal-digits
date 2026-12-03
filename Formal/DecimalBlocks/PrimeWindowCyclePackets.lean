import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowCyclePackets

open Finset

def pellUnit : Zsqrtd 2 := ⟨3, 2⟩

theorem pell_parity (n : ℕ) : (pellUnit^n).re % 2 = 1 ∧
    (pellUnit^n).im % 4 = (2*(n:ℤ))%4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Zsqrtd.mul_re, Zsqrtd.mul_im]
    change (_ * 3 + 2 * _ * 2) % 2 = 1 ∧ (_ * 2 + _ * 3) % 4 = _
    push_cast
    omega

/-- On an odd multiple of a power of two, the coefficient of sqrt(2)
has exactly one more factor of two than the exponent. -/
theorem exact_two_part (h m : ℕ) : ∃ w : ℤ, Odd w ∧
    (pellUnit^(2^h*(2*m+1))).im = (2:ℤ)^(h+1)*w := by
  induction h with
  | zero =>
    have hmod := (pell_parity (2*m+1)).2
    push_cast at hmod
    simp only [pow_zero, one_mul, zero_add, pow_one]
    refine ⟨2*((pellUnit^(2*m+1)).im/4)+1, ⟨_, rfl⟩, ?_⟩
    omega
  | succ h ih =>
    rcases ih with ⟨w,hw,eq⟩
    let n := 2^h*(2*m+1)
    have parity := (pell_parity n).1
    have oddRe : Odd (pellUnit^n).re := ⟨(pellUnit^n).re/2, by omega⟩
    refine ⟨(pellUnit^n).re*w, oddRe.mul hw, ?_⟩
    have ex : 2^(h+1)*(2*m+1)=n+n := by dsimp [n]; rw [pow_succ]; ring
    rw [ex, pow_add, Zsqrtd.mul_im]
    change (pellUnit^n).im = _ at eq
    rw [eq, pow_succ (2:ℤ) (h+1)]
    ring

/-- Equality of two normalized, equally balanced four-edge ratios cancels
all real-unit shifts before the private reduction. -/
theorem cancel_equal_balance {K : Type*} [CommGroup K] (c d u : K) (h a : ℤ) :
    c * u^(-h) = u^a * (d*u^(-h)) ↔ c = u^a*d := by
  rw [← mul_assoc, mul_left_inj]

/-- The two copies of each terminal decimal scale cancel in a four-cycle. -/
theorem cycle_scale {K : Type*} [CommGroup K] (x y A B C D : K) :
    (x*A)*(y*B)/((x*C)*(y*D)) = A*B/(C*D) := by
  rw [div_eq_div_iff_mul_eq_mul]
  ac_rfl

/-- Four prime moduli of size at least L cannot all divide a nonzero
integer of absolute value strictly below L^4. -/
theorem four_coprime_moduli {p q r s L n : ℕ}
    (pq : p.Coprime q) (pr : p.Coprime r) (ps : p.Coprime s)
    (qr : q.Coprime r) (qs : q.Coprime s) (rs : r.Coprime s)
    (hp : p ∣ n) (hq : q ∣ n) (hr : r ∣ n) (hs : s ∣ n)
    (lp : L ≤ p) (lq : L ≤ q) (lr : L ≤ r) (ls : L ≤ s)
    (small : n < L^4) : n=0 := by
  by_contra nz
  have prod : (p*q)*(r*s) ∣ n :=
    (((pr.mul_right ps).symm.mul_right (qr.mul_right qs).symm).symm).mul_dvd_of_dvd_of_dvd
      (pq.mul_dvd_of_dvd_of_dvd hp hq) (rs.mul_dvd_of_dvd_of_dvd hr hs)
  have lower : (L*L)*(L*L) ≤ (p*q)*(r*s) :=
    Nat.mul_le_mul (Nat.mul_le_mul lp lq) (Nat.mul_le_mul lr ls)
  have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) prod
  have : L^4=(L*L)*(L*L) := by ring
  omega

/-- The list counts may vary by pivot. A pair assigned to one list entry
is charged once to its corresponding ordered-pair collision budget. -/
theorem incidence_bound {P A : Type*} (pivots : Finset P) (labels : Finset A)
    (load : P → A → ℕ) (M B : ℕ)
    (energy : ∑ v ∈ pivots, ∑ a ∈ labels, (load v a)^2 ≤
      pivots.card*M + B*M*(M-1)) :
    (∑ v ∈ pivots, ∑ a ∈ labels, load v a)^2 ≤
      (pivots.card*labels.card)*(pivots.card*M+B*M*(M-1)) := by
  calc
    _ ≤ pivots.card * ∑ v ∈ pivots, (∑ a ∈ labels, load v a)^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ pivots.card * ∑ v ∈ pivots, (labels.card * ∑ a ∈ labels, (load v a)^2) :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun v _ => sq_sum_le_card_mul_sum_sq))
    _ = (pivots.card*labels.card)*(∑ v ∈ pivots, ∑ a ∈ labels, (load v a)^2) := by
      rw [← Finset.mul_sum, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ energy

end DecimalBlocks.PrimeWindowCyclePackets
