import Mathlib.Tactic

namespace DecimalBlocks.WeakBinarySumset

/-- Eliminate the square of the sparse digit series after removing its diagonal. -/
theorem pair_identity (P s y w z E : ℝ) (hs : s = 1 ∨ s = -1)
    (hquad : (P + 27*s*y)^2 = E) (hpair : y^2 = w + 2*z) :
    1458*z = E - P^2 - 54*s*P*y - 729*w := by
  rcases hs with rfl | rfl <;> nlinarith only [hquad, hpair]

/-- A subunit error before division preserves the integer part whenever
the integer numerator has nonzero remainder. This also handles signed numerators. -/
theorem stable_floor (v : ℝ) (J : ℤ) (q : ℕ) (hq : 0 < q)
    (hrem : J % (q:ℤ) ≠ 0) (near : |(q:ℝ)*v - J| < 1) :
    ⌊v⌋ = J / (q:ℤ) := by
  have qpos : (0:ℤ) < q := by exact_mod_cast hq
  have hlo : (1:ℤ) ≤ J % (q:ℤ) := by
    have := Int.emod_nonneg J qpos.ne'
    omega
  have hhi : J % (q:ℤ) + 1 ≤ (q:ℤ) := by
    have := Int.emod_lt_of_pos J qpos
    omega
  have he := Int.emod_add_ediv J (q:ℤ)
  have eqR : ((J % (q:ℤ):ℤ):ℝ) + (q:ℝ) * ((J/(q:ℤ):ℤ):ℝ) = J := by exact_mod_cast he
  have lowR : (1:ℝ) ≤ ((J % (q:ℤ):ℤ):ℝ) := by exact_mod_cast hlo
  have highR : ((J % (q:ℤ):ℤ):ℝ) + 1 ≤ (q:ℝ) := by exact_mod_cast hhi
  have hh := abs_lt.mp near
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  apply Int.floor_eq_iff.mpr
  constructor
  · apply le_of_mul_le_mul_left (a := (q:ℝ)) _ qp
    linarith
  · apply lt_of_mul_lt_mul_left (a := (q:ℝ)) _ qp.le
    rw [mul_add, mul_one]
    linarith

/-- The small remainder on a quiet interval is sufficient at full block precision. -/
theorem quiet_block_floor (scale v : ℝ) (J : ℤ) (m : ℕ)
    (r : ((10:ℤ)^m*J) % 1458 ≠ 0)
    (h : |1458*scale*v - J| < 1/(10:ℝ)^m) :
    ⌊(10:ℝ)^m*scale*v⌋ = ((10:ℤ)^m*J)/1458 := by
  apply stable_floor _ _ 1458 (by decide) r
  push_cast
  have e : 1458*((10:ℝ)^m*scale*v) - (10:ℝ)^m*(J:ℝ) =
      (10:ℝ)^m * (1458*scale*v - J) := by ring
  rw [e, abs_mul,
    abs_of_pos (pow_pos (by norm_num : (0:ℝ) < 10) _)]
  have p : (0:ℝ) < (10:ℝ)^m := by positivity
  have ht := (lt_div_iff₀ p).mp h
  simpa [mul_comm] using ht

/-- Numerators encountered while reading the decimal expansion of c / 729. -/
def residue (c : ℕ) : ℕ → ℕ
  | 0 => c
  | n+1 => (10 * residue c n) % 729

def periodDigits (c : ℕ) : List ℕ :=
  (List.range 81).map fun n => 10 * residue c n / 729

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cycles :
    (residue 1 81 = 1 ∧ residue 4 81 = 4) ∧
    ((List.range 81).map (residue 1)).toFinset =
      ((List.range 81).map fun i => 1+9*i).toFinset ∧
    ((List.range 81).map (residue 4)).toFinset =
      ((List.range 81).map fun i => 4+9*i).toFinset := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem digit_histograms : ∀ d : Fin 10,
    (periodDigits 1).count d.val = 8 + (if d.val = 1 then 1 else 0) ∧
    (periodDigits 4).count d.val = 8 + (if d.val = 4 then 1 else 0) := by decide

set_option maxRecDepth 12000 in
theorem digit_sums : (periodDigits 1).sum = 361 ∧ (periodDigits 4).sum = 364 := by decide

/-- Normalize a nonnegative series with possibly large decimal coefficients.
The carry left over at the right endpoint is retained in the identity. -/
theorem carry_mass (u d c : ℕ → ℕ) (step : ∀ k, u (k+1) + c (k+1) = d (k+1) + 10*c k)
    (N : ℕ) :
    (∑ k ∈ Finset.range N, u (k+1)) + c N =
      (∑ k ∈ Finset.range N, d (k+1)) + 9*(∑ k ∈ Finset.range N, c k) + c 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    have hs := step n
    omega

/-- If a tail coefficient never exceeds eight in the next k places, its
unnormalized value is bounded even if the last position sends a carry. -/
theorem eight_run (b : ℕ → ℝ) (t : ℕ → ℝ) (k : ℕ)
    (step : ∀ i < k, 10*t i = b i + t (i+1))
    (small : ∀ i < k, b i ≤ 8) :
    (10:ℝ)^k * (t 0 - 8/9) ≤ t k - 8/9 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (fun i hi => step i (by omega)) (fun i hi => small i (by omega))
    have h' := step k (by omega)
    have h'' := small k (by omega)
    rw [pow_succ]
    linarith only [show 10 * (10^k * (t 0 - 8/9)) ≤ 10 * (t k - 8/9) by linarith only [h],
      h', h'', show (10:ℝ)^k * 10 * (t 0 - 8/9) = 10 * (10^k * (t 0 - 8/9)) by ring]

/-- The first normalized digit being nine forces a coefficient at least nine
unless the unnormalized remainder at the far endpoint is sufficiently large. -/
theorem nine_witness (b : ℕ → ℝ) (t : ℕ → ℝ) (k : ℕ)
    (step : ∀ i < k, 10*t i = b i + t (i+1))
    (hit : 9/10 ≤ t 0) (terminal : t k < 8/9 + 10^k/90) :
    ∃ i < k, 8 < b i := by
  by_contra! h
  have H := eight_run b t k step h
  have hp : (0:ℝ) ≤ 10^k := by positivity
  have hmin : (10:ℝ)^k/90 ≤ (10:ℝ)^k * (t 0-8/9) := by
    calc _ = (10:ℝ)^k * (9/10-8/9) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hp
  linarith

/-- Actual decimal digits may differ from the two selected letters: retain
their signed series e before applying the exact quadratic identity. -/
theorem perturbed_pair_identity (P s y w z e F : ℝ) (hs : s = 1 ∨ s = -1)
    (hsqrt : (P + 27*s*y + 9*e)^2 = F) (hpair : y^2 = w + 2*z) :
    1458*z = F-P^2-54*s*P*y-729*w-18*P*e-486*s*y*e-81*e^2 := by
  rcases hs with rfl | rfl <;> nlinarith only [hsqrt, hpair]

/-- Allow an arbitrary signed difference between the two decimal digits. -/
theorem alphabet_pair_identity (P t y w z e F : ℝ)
    (hsqrt : (P+9*t*y+9*e)^2 = F) (hpairs : y^2 = w+2*z) :
    162*t^2*z = F-P^2-18*P*t*y-81*t^2*w-18*P*e-162*t*y*e-81*e^2 := by
  linear_combination hsqrt - 81*t^2*hpairs

/-- Approaching a terminating decimal strictly from below gives a block of nines
when the two endpoints enclose exactly the last cell of the block. -/
theorem terminal_shadow_nines (B J : ℤ) (v : ℝ) (pos : 0 < B)
    (lo : (B:ℝ)*J-1 < v) (hi : v < (B:ℝ)*J) : ⌊v⌋ % B = B-1 := by
  have hf : ⌊v⌋ = (B-1)+B*(J-1) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [hf, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Convert the energy of high-representation centres into a count-or-height bound. -/
theorem high_energy_le {α : Type*} (E : Finset α) (u : α → ℕ) (B : ℕ)
    (bound : ∀ m ∈ E, u m ≤ B) :
    ∑ m ∈ E, (u m)^2 ≤ E.card * B^2 := by
  calc
    ∑ m ∈ E, (u m)^2 ≤ ∑ _m ∈ E, B^2 :=
      Finset.sum_le_sum (fun m hm => Nat.pow_le_pow_left (bound m hm) 2)
    _ = E.card * B^2 := by simp

/-- Written without division, the pair count is a(a-1) ≤ 16N+aE.
A square-root bound results even when unrestricted sums outside the half-prefix
have many more representations. -/
theorem half_prefix_size (a E R N : ℝ) (hR : 1 ≤ R) (hE : 0 ≤ E)
    (hN : N ≤ R^2) (hpairs : a*(a-1) ≤ 16*N+a*E) :
    a ≤ E+1+4*R := by
  by_contra! h
  have first : 4*R < a := by linarith
  have second : 4*R < a-1-E := by linarith
  have pos : 0 ≤ 4*R := by linarith
  have positive : 0 < a := by linarith
  have p : (4*R)*(4*R) < a*(a-1-E) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right first.le pos)
      (mul_lt_mul_of_pos_left second positive)
  nlinarith only [p, hpairs, hN]

/-- A concrete absorption step for the all-prefix alternative.
Here R is sqrt N, Q contains the logarithmic endpoint loss, and W is U+1. -/
theorem absorb_errors (N R Q W E K : ℝ) (hR : 0 ≤ R) (hN : R^2 = N)
    (hW : 0 ≤ W) (hK : 1 ≤ K) (hlarge : 8*K*Q ≤ N)
    (hsmall : 8*K*W ≤ R)
    (hcount : N ≤ K*(E*(Q+W) + W*R + W^2 + Q)) :
    N ≤ 2*K*E*(Q+W) := by
  have hKpos : 0 ≤ K := by linarith
  have hKW : W ≤ K*W := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) hW]
  have hWR : W ≤ R := by linarith
  have hKR := mul_le_mul_of_nonneg_right hsmall hR
  have hsq := mul_le_mul_of_nonneg_left hWR (mul_nonneg hKpos hW)
  nlinarith only [hN, hcount, hKR, hsq, hlarge]

end DecimalBlocks.WeakBinarySumset
