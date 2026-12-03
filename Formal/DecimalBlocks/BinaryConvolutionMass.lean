import Mathlib.Tactic
import Mathlib.Data.Real.Pi.Bounds

namespace DecimalBlocks.BinaryConvolutionMass

open scoped BigOperators

/-- Over a finite window the signed recurrence leaves only the two endpoint tails. -/
theorem window_mass (b : ℤ) (t a : ℕ → ℤ)
    (rec : ∀ j, b * t j = a j + t (j+1)) (n : ℕ) :
    (∑ j ∈ Finset.range n, a j) + b * (t n - t 0) =
      (b-1) * ∑ j ∈ Finset.range n, t (j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    linear_combination ih - rec n

/-- A positive binary square tail is at least two except at odd coefficients. -/
theorem binary_tail_lower {prev coeff next : ℤ}
    (rec : 2 * prev = coeff + next) (pos : 0 < next) :
    2 - (if coeff % 2 = 0 then 0 else 1 : ℤ) ≤ next := by
  split <;> omega

/-- Count the loss of one per odd coefficient in an arbitrary binary carry window. -/
theorem binary_window_lower (t a : ℕ → ℤ)
    (rec : ∀ j, 2 * t j = a j + t (j+1)) (pos : ∀ j, 0 < t (j+1)) (n : ℕ) :
    2 * (n : ℤ) - (∑ j ∈ Finset.range n, if a j % 2 = 0 then 0 else 1 : ℤ) ≤
      (∑ j ∈ Finset.range n, a j) + 2 * (t n - t 0) := by
  rw [window_mass 2 t a rec n]
  norm_num
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun j _ => binary_tail_lower (rec j) (pos j))
  simpa [Finset.sum_sub_distrib, mul_comm] using h

/-- The three estimates for two triangular weight functions combine without a
further loss in their common discrepancy term. -/
theorem two_weight_combination (d e p q mass discrepancy r₁ r₂ : ℝ)
    (discrepancy_le : discrepancy ≤ mass - (1-d))
    (estimate_lo : 2*d*(1/p+1/q)*mass - 2*discrepancy ≤ r₁+r₂)
    (estimate_hi : r₁+r₂ ≤ mass - 1 + e^2/d) :
    3-2*d-e^2/d ≤ (3-2*d/p-2*d/q)*mass := by
  have total := le_trans estimate_lo estimate_hi
  simp only [div_eq_mul_inv] at total ⊢
  linarith

/-- The two exact rational parameters used for the binary digit-count certificate. -/
theorem binary_two_weight_constant (mass : ℝ)
    (h :
      let d := (2257 : ℝ) / 10000
      let e := (882 : ℝ) / 10000
      let p := 1+2*(d-e)
      let q := 1+3*d-e
      3-2*d-e^2/d ≤ (3-2*d/p-2*d/q)*mass) :
    (22990929194271 : ℝ)/10799244036280 ≤ 2*mass := by
  dsimp only at h
  norm_num at h ⊢
  linarith

theorem rational_constant_improvement :
    (212893 : ℝ)/100000 < 22990929194271/10799244036280 := by norm_num

/-- One periodized triangular weight, at an integer lattice point. -/
def gridHat (width period shift j : ℕ) : ℚ :=
  let residue := (j + shift) % period
  let distance := min residue (period - residue)
  (↑(width - distance) : ℚ) / width

/-- The three-weight certificate uses lattice spacing 1/48 on [0, 2]. -/
def threeHatGrid (j : ℕ) : ℚ :=
  (16 * gridHat 8 58 6 j + 14 * gridHat 14 70 10 j +
    15 * gridHat 15 72 10 j) / 27

theorem three_hat_grid_bound : ∀ j : Fin 97,
    0 ≤ threeHatGrid j.val ∧ threeHatGrid j.val ≤ 1 := by
  native_decide

/-- The first 48 trapezoids have width 1/48 in the original variable. -/
theorem three_hat_grid_integral :
    (∑ j ∈ Finset.range 48, (threeHatGrid j + threeHatGrid (j+1)) / 96) =
      43/1296 := by native_decide

theorem three_hat_parameters :
    (16 + 14 + 15 : ℚ)/27 = 5/3 ∧
    (16*8 + 14*14 + 15*15 : ℚ)/(27*48) = 61/144 ∧
    (2 : ℚ)/27*(16*8/58 + 14*14/70 + 15*15/72) = 9433/15660 := by
  norm_num

/-- Algebraic elimination after the Fourier lower bounds and the integral upper bound. -/
theorem binary_three_hat_constant (mass weightedIntegral : ℝ)
    (lower : 9433/15660*mass - 5/3*mass + 5/3 - 61/144 ≤ weightedIntegral)
    (upper : weightedIntegral ≤ 43/1296 + mass - 1) :
    207640/96981 ≤ 2*mass := by linarith

/-- Chebyshev coefficients for a finite Fourier certificate. -/
def cosineWeights : List ℤ :=
  [100010, 192152, 170338, 139052, 104170, 71400, 44957, 26825, 16729,
   12726, 12133, 12467, 12082, 10405, 7739, 4835, 2418, 876, 175]

/-- The other polynomial is 251135 minus the odd sine sum, written in sin θ. -/
def sineMarginWeights : List ℤ :=
  (List.range 19).map fun n =>
    if n = 0 then 251135 else
    if n % 2 = 0 then 0 else (-1 : ℤ)^((n+1)/2) * cosineWeights[n]!

/-- Bernstein controls on [0,1] of the polynomial at 2u-1.
For the n-th Chebyshev polynomial the un-elevated signed numerator at j
is (-1)^(n-j) * choose (2*n) (2*j). -/
def bernsteinControls (weights : List ℤ) : List ℚ :=
  let degree := weights.length - 1
  (List.range weights.length).map fun k =>
    ((List.range weights.length).map (fun n =>
      ((weights[n]! : ℤ) : ℚ) * ((List.range (min n k + 1)).map (fun j =>
        (-1 : ℚ)^(n-j) * (Nat.choose (2*n) (2*j) : ℚ) *
          (Nat.choose (degree-n) (k-j) : ℚ))).sum)).sum / (Nat.choose degree k : ℚ)

/-- Midpoint de Casteljau subdivision, retaining the controls on the left half. -/
def leftControls (controls : List ℚ) : List ℚ :=
  (List.range controls.length).map fun k =>
    ((List.range (k+1)).map fun j =>
      (Nat.choose k j : ℚ) * controls[j]!).sum / 2^k

def positiveControls : ℕ → List ℚ → Bool
  | 0, controls => controls.all (fun q => decide (0 ≤ q))
  | depth+1, controls =>
    controls.all (fun q => decide (0 ≤ q)) ||
      (positiveControls depth (leftControls controls) &&
       positiveControls depth (leftControls controls.reverse).reverse)

theorem fourier_weight_controls_verified :
    positiveControls 7 (bernsteinControls cosineWeights) = true ∧
    positiveControls 7 (bernsteinControls sineMarginWeights) = true := by native_decide

theorem fourier_weight_integral_and_denominator :
    (113 : ℚ)/355 * ((List.range 9).map (fun k =>
      (2 : ℚ) * (cosineWeights[2*k+1]! : ℚ)/(2*k+1))).sum =
        1001212740168/6041035 ∧
    251135 + ((List.range 10).map (fun k => cosineWeights[2*k]!)).sum =
      721886 := by native_decide

theorem binary_fourier_weight_constant (mass : ℝ)
    (fourier : 1001212740168/6041035 - (100010 : ℝ) ≤ 721886 * (mass - 1)) :
    4757987421828/2180469296005 ≤ 2*mass := by linarith

theorem pi_lt_weight_denominator : Real.pi < (355 : ℝ)/113 := by
  calc Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
       _ < 355/113 := by norm_num

/-- The finite-prefix certificate uses a negative even cosine coefficient at
26 and the sign opposite to the odd cosine coefficient at frequency 29. -/
def prefixCosine : List ℤ :=
  [139250, 267503, 236952, 192999, 143950, 97959, 61060, 36052, 22467,
   17448, 17104, 17862, 17393, 14922, 10953, 6634, 3074, 871, 0, 0, 301,
   503, 475, 296, 107, 0, -20, 0, 17, 15, 6]

def prefixOddSine (k : ℕ) : ℤ :=
  if k = 14 then -15 else prefixCosine[2*k+1]!

def prefixSineMargin (sign : ℤ) : List ℤ :=
  (List.range 31).map fun n =>
    if n = 0 then 346940 else if n % 2 = 0 then 0 else
      sign * (-1 : ℤ)^(n/2) * prefixOddSine (n/2)

theorem prefix_fourier_controls_verified :
    positiveControls 6 (bernsteinControls prefixCosine) = true ∧
    positiveControls 5 (bernsteinControls (prefixSineMargin 1)) = true ∧
    positiveControls 5 (bernsteinControls (prefixSineMargin (-1))) = true ∧
    ∀ k : Fin 15, |prefixOddSine k| ≤ prefixCosine[2*k.val+1]! := by native_decide

theorem prefix_fourier_parameters :
    ((List.range 15).map (fun k =>
      ((prefixOddSine k : ℤ) : ℚ)/(2*k+1))).sum = 20533797458828/56751695 ∧
    (139250 : ℤ) + 346940 + ((List.range 15).map (fun (k : ℕ) =>
      max (0 : ℤ) prefixCosine[2*k+2]!)).sum = 1000049 ∧
    ((List.range 15).map (fun (k : ℕ) =>
      (2*(k:ℤ)+4) * max (0 : ℤ) prefixCosine[2*k+2]!)).sum = (3225494 : ℤ) ∧
    ((List.range 15).map (fun (k : ℕ) =>
      ((2*(k:ℤ)+1) * prefixOddSine k)^2)).sum = (821556507490 : ℤ) := by native_decide

/-- A rational bound on the total variation cost kept in the finite-prefix estimate. -/
theorem prefix_fourier_error_factor :
    3225494 + 346940 + Real.pi/(2*Real.sqrt 2) * Real.sqrt 821556507490
      < (4579 : ℝ)/1000 * 1000049 := by
  have hroot : (141421 : ℝ)/100000 < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hrootUpper : Real.sqrt 821556507490 ≤ 906398 :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hpi : Real.pi/(2*Real.sqrt 2) ≤ (111073 : ℝ)/100000 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith [pi_lt_weight_denominator]
  have hproduct := mul_le_mul hpi hrootUpper (Real.sqrt_nonneg _) (by norm_num)
  linarith

theorem prefix_fourier_main_factor :
    (43966056087446806 : ℝ)/20147838920734525 ≤
      2 * (1 + (2/Real.pi * (20533797458828/56751695) - 139250)/1000049) ∧
    (21821 : ℝ)/10000 < 43966056087446806/20147838920734525 := by
  constructor
  · have h : (226 : ℝ)/355 ≤ 2/Real.pi := by
      apply (div_le_div_iff₀ (by norm_num) Real.pi_pos).2
      linarith [pi_lt_weight_denominator]
    linarith
  · norm_num

/-- Sum of the vertical side lengths of the midpoint-subdivided Bernstein
control polygons, which bounds the total variation of the polynomial. -/
def controlVariation : ℕ → List ℚ → ℚ
  | 0, controls => (controls.zipWith (fun x y => |y-x|) controls.tail).sum
  | depth+1, controls =>
    controlVariation depth (leftControls controls) +
      controlVariation depth (leftControls controls.reverse).reverse

/-- The right half in the transformed variable corresponds to sin θ in [0,1].
Adding the constant 346940 leaves all control differences unchanged. -/
def prefixSineVariation : ℚ :=
  let controls := bernsteinControls (prefixSineMargin 1)
  controlVariation 2 (leftControls controls.reverse).reverse

theorem prefix_fourier_variation_cost :
    prefixSineVariation < 550766 ∧
    (3225494 + 346940 + 550766 : ℚ) < (4123/1000)*1000049 := by native_decide

/-- Substitution in the arithmetic consequence of the Fourier estimates. -/
theorem prefix_fourier_finite_unrounded (eps eta : ℝ) (heta : 0 ≤ eta)
    (h : 2/Real.pi * (20533797458828/56751695) - 139250 ≤ 1000049 * eps +
      (3225494 + 346940 + Real.pi/(2*Real.sqrt 2) * Real.sqrt 821556507490)*eta) :
    43966056087446806/20147838920734525 - 2*(4579/1000)*eta ≤ 2*(1+eps) := by
  have hb := mul_le_mul_of_nonneg_right prefix_fourier_error_factor.le heta
  linarith only [h, hb, prefix_fourier_main_factor.1]

theorem prefix_fourier_finite (eps eta : ℝ) (heta : 0 ≤ eta)
    (h : 2/Real.pi * (20533797458828/56751695) - 139250 ≤ 1000049 * eps +
      (3225494 + 346940 + Real.pi/(2*Real.sqrt 2) * Real.sqrt 821556507490)*eta) :
    21821/10000 - 2*(4579/1000)*eta ≤ 2*(1+eps) := by
  linarith only [prefix_fourier_finite_unrounded eps eta heta h, prefix_fourier_main_factor.2]

theorem prefix_fourier_finite_variation (eps eta : ℝ) (heta : 0 ≤ eta)
    (h : 2/Real.pi * (20533797458828/56751695) - 139250 ≤ 1000049 * eps +
      (3225494 + 346940 + (prefixSineVariation : ℝ))*eta) :
    21821/10000 - 2*(4123/1000)*eta ≤ 2*(1+eps) := by
  have hv : (prefixSineVariation : ℝ) < 550766 := by
    exact_mod_cast prefix_fourier_variation_cost.1
  have hc : 3225494 + 346940 + (prefixSineVariation : ℝ) ≤ (4123/1000)*1000049 := by
    linarith
  have hb := mul_le_mul_of_nonneg_right hc heta
  have hm := prefix_fourier_main_factor.2.le.trans prefix_fourier_main_factor.1
  linarith

/-- Complete the square with the same constants for every even base and root. -/
theorem prefix_complete_square (digits target x e cost : ℝ)
    (hdigits : 0 ≤ digits) (hx : 0 ≤ x) (hk : 0 ≤ cost)
    (herr : e ≤ cost*x^2/4) (h : target-cost*(x*digits+e) ≤ digits^2) :
    Real.sqrt target - cost*x/2 ≤ digits := by
  have hnonneg : 0 ≤ digits+cost*x/2 := by positivity
  have hs := (Real.sqrt_le_left hnonneg).2 (show target ≤ (digits+cost*x/2)^2 by
    nlinarith only [h, mul_nonneg hk (sub_nonneg.mpr herr)])
  linarith

theorem original_binary_finite_subtraction (digits n : ℝ) (hdigits : 0 ≤ digits)
    (h : (21821/10000)*n - 20*digits-40 ≤ digits^2) :
    Real.sqrt ((21821/10000)*n) - 10 ≤ digits := by
  have hfinite := prefix_complete_square digits ((21821/10000)*n) 4 8 5 hdigits
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [h])
  norm_num at hfinite ⊢
  exact hfinite

theorem original_decimal_finite_subtraction (digits n : ℝ) (hdigits : 0 ≤ digits)
    (h : (196389/10000)*n - 5*(12*digits+56) ≤ digits^2) :
    Real.sqrt ((196389/10000)*n) - 30 ≤ digits := by
  have hfinite := prefix_complete_square digits ((196389/10000)*n) 12 56 5 hdigits
    (by norm_num) (by norm_num) (by norm_num) h
  norm_num at hfinite ⊢
  exact hfinite

theorem even_base_prefix_complete_square (digits b p n : ℝ)
    (hdigits : 0 ≤ digits) (hb : 2 ≤ b) (hp : 1 ≤ p)
    (h : (21821/10000)*(b-1)*n -
      (4123/1000)*((b+2*p)*digits+6*b+2*p-6) ≤ digits^2) :
    Real.sqrt ((21821/10000)*(b-1)*n) - (4123/2000)*(b+2*p) ≤ digits := by
  have hx : 4 ≤ b+2*p := by linarith
  have hmargin : 6*b+2*p-6 ≤ (4123/4000)*(b+2*p)^2 := by
    nlinarith [sq_nonneg (b+2*p-4)]
  have hs := prefix_complete_square digits ((21821/10000)*(b-1)*n)
    (b+2*p) (6*b+2*p-6) (4123/1000)
    hdigits (by linarith) (by norm_num) (by linarith only [hmargin]) (by linarith only [h])
  linarith

theorem binary_sqrt2_prefix_subtraction (digits n : ℝ) (hdigits : 0 ≤ digits)
    (h : (21821/10000)*n - (4123/1000)*(4*digits+8) ≤ digits^2) :
    Real.sqrt ((21821/10000)*n) - 8246/1000 ≤ digits ∧
    Real.sqrt ((21821/10000)*n) - 10 ≤ digits := by
  have hfinite := even_base_prefix_complete_square digits 2 1 n hdigits
    (by norm_num) (by norm_num) (by convert h using 1; ring)
  norm_num at hfinite ⊢
  exact ⟨by linarith, by linarith⟩

theorem decimal_sqrt2_prefix_subtraction (digits n : ℝ) (hdigits : 0 ≤ digits)
    (h : (196389/10000)*n - (4123/1000)*(12*digits+56) ≤ digits^2) :
    Real.sqrt ((196389/10000)*n) - 24738/1000 ≤ digits ∧
    Real.sqrt ((196389/10000)*n) - 30 ≤ digits := by
  have hfinite := even_base_prefix_complete_square digits 10 1 n hdigits
    (by norm_num) (by norm_num) (by convert h using 1; ring)
  norm_num at hfinite ⊢
  exact ⟨by linarith, by linarith⟩

/-- At this explicit threshold the unrounded squared coefficient absorbs the
entire ten-unit finite-prefix cost. Decimal square-root counts scale by three. -/
theorem exact_coefficient_absorbs_offset (n : ℝ) (hn : 2^38 ≤ n) :
    Real.sqrt ((21821/10000)*n) + 10 ≤
      Real.sqrt ((43966056087446806/20147838920734525)*n) := by
  have hroot : 524288 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by norm_num at hn ⊢; exact hn)
  have hsmall : Real.sqrt (21821/10000) ≤ (1477194 : ℝ)/1000000 :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hlarge : (1477217 : ℝ)/1000000 ≤ Real.sqrt (43966056087446806/20147838920734525) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  rw [Real.sqrt_mul (show (0 : ℝ) ≤ 21821/10000 by norm_num),
    Real.sqrt_mul (show (0 : ℝ) ≤ 43966056087446806/20147838920734525 by norm_num)]
  linarith only [hroot, mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg n),
    mul_le_mul_of_nonneg_right hlarge (Real.sqrt_nonneg n)]

theorem exact_decimal_coefficient_absorbs_offset (n : ℝ) (hn : 2^38 ≤ n) :
    Real.sqrt ((196389/10000)*n) + 30 ≤
      Real.sqrt (9*((43966056087446806/20147838920734525)*n)) := by
  rw [show (196389/10000 : ℝ)*n = 9*((21821/10000)*n) by ring,
    Real.sqrt_mul (show (0 : ℝ) ≤ 9 by norm_num),
    Real.sqrt_mul (show (0 : ℝ) ≤ 9 by norm_num),
    show Real.sqrt (9 : ℝ) = 3 by norm_num]
  linarith only [exact_coefficient_absorbs_offset n hn]

/-- At depth d the powers are b^(2^(d-1)), ..., b², b. -/
def digitSplitPowers (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | d+1 =>
    match digitSplitPowers b d with
    | [] => [b]
    | p :: ps => p*p :: p :: ps

/-- Splitting at the half-block place value gives the sum of the two digit sums. -/
def digitBlockSum : List ℕ → ℕ → ℕ
  | [], x => x
  | p :: ps, x =>
    if x = 0 then 0 else digitBlockSum ps (x/p) + digitBlockSum ps (x%p)

/-- Use an initial square-root guess on the scale of the answer. Verify the
two integer square inequalities and the leading digit before removing it. -/
def certifiedSqrtTwoPrefix (b n : ℕ) : Option ℕ :=
  let scale := b^n
  let radicand := 2*scale^2
  let root := Nat.sqrt.iter radicand (2*scale)
  if root^2 ≤ radicand && radicand < (root+1)^2 && scale ≤ root && root < 2*scale then
    some (digitBlockSum (digitSplitPowers b (n.log2+1)) (root-scale))
  else none

theorem sqrt_two_binary_prefix_witnesses :
    ([32, 118, 1878, 413593, 1650000] : List ℕ).map (certifiedSqrtTwoPrefix 2) =
      [some 16, some 64, some 950, some 206818, some 824652] := by native_decide

theorem sqrt_two_decimal_prefix_witnesses :
    ([32, 956, 550000] : List ℕ).map (certifiedSqrtTwoPrefix 10) =
      [some 137, some 4259, some 2477791] := by native_decide

def smallPrefixExceptions (b : ℕ) : List ℕ :=
  ((List.range 32).map Nat.succ).filter fun n =>
    match certifiedSqrtTwoPrefix b n with
    | some s => decide (10000*s^2 < (b-1)*21821*n)
    | none => true

theorem sqrt_two_small_exceptions :
    smallPrefixExceptions 2 = [1,2,3,4,5,6,8,9,10,11,12,13,14,15] ∧
    smallPrefixExceptions 10 = [1,2] ∧
    ((List.range 32).map Nat.succ).all (fun n =>
      (certifiedSqrtTwoPrefix 2 n).isSome && (certifiedSqrtTwoPrefix 10 n).isSome) = true := by
  native_decide

/-- A witnessed lower bound at i controls an entire interval to its right. -/
theorem prefix_interval_of_anchor {s : ℕ → ℕ} (mono : Monotone s) {i n last c v : ℕ}
    (atAnchor : s i = v) (hi : i ≤ n) (hn : n ≤ last)
    (arithmetic : c*last ≤ 10000*v^2) : c*n ≤ 10000*(s n)^2 := by
  calc c*n ≤ c*last := Nat.mul_le_mul_left _ hn
       _ ≤ 10000*v^2 := arithmetic
       _ ≤ 10000*(s n)^2 := by
         rw [← atAnchor]
         exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mono hi) 2)

theorem sqrt_two_binary_anchor_cover (s : ℕ → ℕ) (mono : Monotone s)
    (w₁ : s 32 = 16) (w₂ : s 118 = 64) (w₃ : s 1878 = 950)
    (w₄ : s 413593 = 206818) (w₅ : s 1650000 = 824652)
    (n : ℕ) (hn : 32 ≤ n) (hcap : n ≤ 2^38) : 21821*n ≤ 10000*(s n)^2 := by
  by_cases h₁ : n ≤ 117
  · exact prefix_interval_of_anchor mono w₁ hn h₁ (by norm_num)
  by_cases h₂ : n ≤ 1877
  · exact prefix_interval_of_anchor mono w₂ (by omega) h₂ (by norm_num)
  by_cases h₃ : n ≤ 413592
  · exact prefix_interval_of_anchor mono w₃ (by omega) h₃ (by norm_num)
  by_cases h₄ : n ≤ 19602073747
  · exact prefix_interval_of_anchor mono w₄ (by omega) h₄ (by norm_num)
  exact prefix_interval_of_anchor mono w₅ (by omega) hcap (by norm_num)

theorem sqrt_two_decimal_anchor_cover (s : ℕ → ℕ) (mono : Monotone s)
    (w₁ : s 32 = 137) (w₂ : s 956 = 4259) (w₃ : s 550000 = 2477791)
    (n : ℕ) (hn : 32 ≤ n) (hcap : n ≤ 2^38) : 196389*n ≤ 10000*(s n)^2 := by
  by_cases h₁ : n ≤ 955
  · exact prefix_interval_of_anchor mono w₁ hn h₁ (by norm_num)
  by_cases h₂ : n ≤ 923630
  · exact prefix_interval_of_anchor mono w₂ (by omega) h₂ (by norm_num)
  exact prefix_interval_of_anchor mono w₃ (by omega) hcap (by norm_num)

end DecimalBlocks.BinaryConvolutionMass
