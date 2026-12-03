import DecimalBlocks.PrimeStrideArithmetic
import Mathlib.Tactic

/-! Integral half-unit and product estimates behind the height of an exact
endpoint fraction. Ridout's theorem is used in the accompanying written proof. -/

namespace DecimalBlocks.PrimeWindowHeightRidout

open DecimalBlocks.PrimeStrideArithmetic

def halfUnit : ℤ√2 := ⟨1, 1⟩

theorem square_halfUnit : halfUnit^2 = pellUnit := by decide

theorem square_root_coefficient (m : ℕ) :
    (pellUnit^m).im = 2 * (halfUnit^m).re * (halfUnit^m).im := by
  have h : pellUnit^m = (halfUnit^m)^2 := by
    rw [← square_halfUnit, ← pow_mul, Nat.mul_comm, pow_mul]
  rw [h, pow_two, Zsqrtd.mul_im]
  ring

theorem half_re_mod_two (m : ℕ) : ((halfUnit^m).re : ZMod 2) = 1 := by
  induction m with
  | zero => simp
  | succ n ih =>
    simp [pow_succ, Zsqrtd.mul_re, halfUnit] at ih ⊢
    simpa [show (2 : ZMod 2) = 0 by decide] using ih

theorem half_re_mod_five (m : ℕ) : ((halfUnit^m).re : ZMod 5) ≠ 0 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m < 3
    · interval_cases m <;> decide
    · have prior := ih (m-3) (by omega)
      have hpow : halfUnit^m = halfUnit^(m-3) * halfUnit^3 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 3 ≤ m)]
      rw [hpow, Zsqrtd.mul_re]
      push_cast
      have real_three : ((halfUnit^3).re : ZMod 5) = 2 := by decide
      have root_three : ((halfUnit^3).im : ZMod 5) = 0 := by decide
      rw [real_three, root_three]
      simpa using mul_ne_zero prior (by decide : (2 : ZMod 5) ≠ 0)

theorem ten_coprime_half_re (m : ℕ) : Nat.Coprime 10 (halfUnit^m).re.natAbs := by
  have lift (p : ℕ) (hn : ((halfUnit^m).re : ZMod p) ≠ 0) :
      ¬ p ∣ (halfUnit^m).re.natAbs := by
    intro d
    exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (Int.natCast_dvd.2 d))
  change Nat.Coprime (2*5) _
  apply Nat.coprime_mul_iff_left.2
  constructor
  · apply Nat.prime_two.coprime_iff_not_dvd.2
    apply lift
    rw [half_re_mod_two]
    decide
  · exact (by decide : Nat.Prime 5).coprime_iff_not_dvd.2 (lift 5 (half_re_mod_five m))

/-- Exact powers of 2 and 5 in the conductor can be removed from the half-unit's
imaginary coefficient, with just the one factor 2 lost on squaring. -/
theorem half_conductor (E m : ℕ) (hE : E ≠ 0) :
    let g := Nat.gcd (10^E) (pellUnit^m).im.natAbs
    2 ∣ g ∧ ((g/2 : ℕ) : ℤ) ∣ (halfUnit^m).im := by
  let g := Nat.gcd (10^E) (pellUnit^m).im.natAbs
  change 2 ∣ g ∧ ((g/2 : ℕ) : ℤ) ∣ (halfUnit^m).im
  have hdS : g ∣ 10^E := Nat.gcd_dvd_left _ _
  have hdv : g ∣ (pellUnit^m).im.natAbs := Nat.gcd_dvd_right _ _
  have him : (pellUnit^m).im.natAbs = 2 * (halfUnit^m).re.natAbs * (halfUnit^m).im.natAbs := by
    rw [square_root_coefficient, Int.natAbs_mul, Int.natAbs_mul]
    rfl
  have hcop := Nat.Coprime.of_dvd_left hdS ((ten_coprime_half_re m).pow_left E)
  have hg2 : 2 ∣ g := by
    apply Nat.dvd_gcd
    · exact dvd_pow (by decide : 2 ∣ 10) hE
    · rw [him]; exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hgC : g ∣ 2*(halfUnit^m).im.natAbs := by
    apply hcop.dvd_of_dvd_mul_left
    simpa [him, mul_left_comm, mul_comm, mul_assoc] using hdv
  refine ⟨hg2, Int.natCast_dvd.2 ?_⟩
  apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
  rwa [Nat.mul_div_cancel' hg2]

/-- The whole extracted divisor, including truncation at finite decimal depth. -/
theorem half_conductor_eq (E m : ℕ) (hE : E ≠ 0) :
    Nat.gcd (10^E) (pellUnit^m).im.natAbs =
      2 * Nat.gcd (10^E/2) (halfUnit^m).im.natAbs := by
  let g := Nat.gcd (10^E) (pellUnit^m).im.natAbs
  let C := (halfUnit^m).im.natAbs
  obtain ⟨hg, hC⟩ := half_conductor E m hE
  have hS : 2 ∣ 10^E := dvd_pow (by decide : 2 ∣ 10) hE
  have hg' : 2 ∣ g := hg
  have hS' : g/2 ∣ 10^E/2 := by
    apply (Nat.dvd_div_iff_mul_dvd hS).2
    rw [Nat.mul_div_cancel' hg']
    exact Nat.gcd_dvd_left _ _
  change g = 2 * Nat.gcd (10^E/2) C
  apply Nat.dvd_antisymm
  · nth_rw 1 [← Nat.mul_div_cancel' hg']
    exact Nat.mul_dvd_mul_left 2 (Nat.dvd_gcd hS' (Int.natCast_dvd.1 hC))
  · apply Nat.dvd_gcd
    · nth_rw 2 [← Nat.mul_div_cancel' hS]
      exact Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_left _ _)
    · rw [square_root_coefficient, Int.natAbs_mul, Int.natAbs_mul]
      change _ ∣ 2 * (halfUnit^m).re.natAbs * C
      rw [mul_right_comm]
      exact (Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_right _ _)).trans (dvd_mul_right _ _)

/-- The coefficient after multiplication by the conjugate half-unit. The sign
of its norm can be absorbed in a factor `sgn = ±1`. -/
theorem half_reduced_second {g C : ℤ} (k : ℤ) (hg : k ∣ g) (hC : k ∣ C)
    (A h c sgn : ℤ) : k ∣ sgn * (g*c*A - h*C) := by
  apply dvd_mul_of_dvd_right
  exact dvd_sub (((dvd_mul_of_dvd_left hg c).mul_right A)) (dvd_mul_of_dvd_right hC h)

theorem half_embedding {R : Type*} [CommRing R] (h g c A C t : R) (ht : t^2 = 2) :
    (h+g*c*t)*(A-C*t) = (h*A-2*g*c*C) + (g*c*A-h*C)*t := by
  linear_combination -(g*c*C)*ht

theorem rotated_norm {R : Type*} [CommRing R] (h g c A C : R) :
    (h*A-2*g*c*C)^2-2*(g*c*A-h*C)^2 =
      (h^2-2*g^2*c^2)*(A^2-2*C^2) := by ring

/-- For a general base the extracted divisor may be split between the two
coordinates of a rotated point. The product still sees the full divisor. -/
theorem half_product_from_congruences {g A C h x y : ℤ} (hs : g ∣ 2*A*C)
    (hx : g ∣ x-h*A) (hy : g ∣ y+h*C) : g ∣ 2*x*y := by
  have hx' := dvd_mul_of_dvd_left hx (2*y)
  have hy' := dvd_mul_of_dvd_left hy (2*h*A)
  have hp := dvd_mul_of_dvd_left hs (h^2)
  convert dvd_sub (dvd_add hx' hy') hp using 1
  ring

/-- Imaginary coordinate for the even exponent, also the binary doubling
step of the local lifting calculation. -/
theorem pell_square_im (D x y : ℤ) :
    ((⟨x,y⟩ : ℤ√D)^2).im = 2*x*y := by
  rw [pow_two, Zsqrtd.mul_im]
  change x*y+y*x = 2*x*y
  ring

/-- Imaginary coordinate of the conjugate unit times the square, for odd m. -/
theorem pell_conjugate_square_im (D u v x y : ℤ) :
    ((⟨u,-v⟩ : ℤ√D) * (⟨x,y⟩ : ℤ√D)^2).im =
      2*u*x*y-v*(x^2+D*y^2) := by
  simp only [pow_two, Zsqrtd.mul_im, Zsqrtd.mul_re]
  ring

/-- The product lies in the ground field even for norm -1, when delta
can be chosen to be a square root of -1 in the coefficient field. -/
theorem pell_local_forms {R : Type*} [CommRing R] (D u v x y delta : R)
    (hn : delta^2 = u^2-D*v^2) :
    (v*x-(u+delta)*y)*(v*x-(u-delta)*y) =
      -v*(2*u*x*y-v*(x^2+D*y^2)) := by
  linear_combination -(y^2) * hn

theorem pell_local_determinant {R : Type*} [CommRing R] (u v delta : R) :
    v * (-(u-delta)) - v * (-(u+delta)) = 2*v*delta := by ring

/-- At most two half-exponent residue classes occur in the cyclic subgroup of
the unit modulo scalar units. No restriction on the surrounding group is needed. -/
theorem half_class_remainder {G : Type*} [Group G] (z : G) (n j : ℕ)
    (hj : j ≤ 1) (hd : 0 < orderOf z) (hz : z^(2*n+j) = 1) :
    2*(n % orderOf z)+j = 0 ∨ 2*(n % orderOf z)+j = orderOf z := by
  have hr := Nat.mod_lt n hd
  have hp : z^(2*(n % orderOf z)+j) = 1 := by
    rw [pow_add, Nat.mul_comm 2 _, pow_mul, pow_mod_orderOf,
      ← pow_mul, Nat.mul_comm n 2, ← pow_add]
    exact hz
  obtain ⟨t, ht⟩ := orderOf_dvd_of_pow_eq_one hp
  have hs : 2*(n % orderOf z)+j < orderOf z * 2 := by omega
  have ht' : t < 2 := by
    by_contra! h
    exact (not_le_of_gt hs) (ht ▸ Nat.mul_le_mul_left (orderOf z) h)
  interval_cases t <;> simp_all

/-- Compatible adjacent rounding in the smooth-modulus progression. Setting
one of the two multipliers to one also gives the prime-power propagation step. -/
theorem proportional_rounding {a b d e n m : ℤ} {theta : ℝ} (h : a*d = b*e)
    (small : |(a:ℝ)*((n:ℝ)-(d:ℝ)*theta)-(b:ℝ)*((m:ℝ)-(e:ℝ)*theta)| < 1) :
    a*n = b*m := by
  have hr : (a:ℝ)*d = (b:ℝ)*e := by exact_mod_cast h
  have he : (a:ℝ)*((n:ℝ)-(d:ℝ)*theta)-(b:ℝ)*((m:ℝ)-(e:ℝ)*theta) =
      ((a*n-b*m : ℤ) : ℝ) := by
    push_cast
    linear_combination -theta * hr
  rw [he] at small
  have hs : |a*n-b*m| < (1:ℤ) := by exact_mod_cast small
  obtain ⟨hl, hu⟩ := abs_lt.mp hs
  omega

/-- Remove a scalar unit factor modulo `k` from a quadratic product. In the
three-ideal argument this is applied to the prime generators in succession. -/
theorem cofactor_second_divisor {k p Q x y : ℤ} (hp : IsCoprime k p)
    (hQ : k ∣ Q) (hprod : k ∣ x*Q+y*p) : k ∣ y := by
  apply hp.dvd_of_dvd_mul_right
  convert dvd_sub hprod (dvd_mul_of_dvd_right hQ x) using 1
  ring

/-- `T = √U`, `x` is the first absolute embedding, `y` the absolute second
coefficient, `w` the product of the two finite-place factors. -/
theorem height_product {x y w g S U T B K : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hg : 0 < g) (hS : 0 < S)
    (hU : 0 < U) (hT : 0 < T)
    (h1 : x ≤ K*g*B/(U*T)) (h2 : y ≤ K*g*B*T/S) (h3 : w ≤ 2/g) :
    x*y*w ≤ 2*K^2*g*B^2/(S*U) := by
  calc
    x*y*w ≤ (K*g*B/(U*T))*(K*g*B*T/S)*(2/g) :=
      mul_le_mul (mul_le_mul h1 h2 hy (hx.trans h1)) h3 hw
        (mul_nonneg (hx.trans h1) (hy.trans h2))
    _ = _ := by field_simp; ring

/-- Analogous product for the normalized nonzero cofactor of three distinct
prime ideals. Its two embedding bounds retain the powers of `N`. -/
theorem three_prime_product {x y w g S U B K N : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hg : 0 < g) (hS : 0 < S)
    (hU : 0 < U) (h1 : x ≤ K*B*U^2*Real.sqrt U/S^2)
    (h2 : y ≤ K*B*N^3/(U*Real.sqrt U)) (h3 : w ≤ 2/g) :
    x*y*w ≤ 2*K^2*B^2*U*N^3/(g*S^2) := by
  have hs := Real.sqrt_pos.2 hU
  calc
    x*y*w ≤ (K*B*U^2*Real.sqrt U/S^2)*(K*B*N^3/(U*Real.sqrt U))*(2/g) :=
      mul_le_mul (mul_le_mul h1 h2 hy (hx.trans h1)) h3 hw
        (mul_nonneg (hx.trans h1) (hy.trans h2))
    _ = _ := by field_simp; ring

end DecimalBlocks.PrimeWindowHeightRidout
