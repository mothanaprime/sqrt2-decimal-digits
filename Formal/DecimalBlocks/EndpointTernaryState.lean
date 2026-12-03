import DecimalBlocks.BlockSwitchFrobenius
import DecimalBlocks.RealDigits

namespace DecimalBlocks.EndpointTernaryState

open Polynomial BlockSwitchFrobenius
open scoped BigOperators

/-- This flag refers to the first digit after a prefix of length `j`. -/
noncomputable def flag (x : ℝ) (j : ℕ) : ℤ :=
  if 5 ≤ radixBlock 10 j 1 x then 1 else 0

noncomputable def rounded (x : ℝ) (j : ℕ) : ℤ := ⌊(10 : ℝ)^j * x + 1/2⌋

theorem rounded_eq_floor_add_flag (x : ℝ) (j : ℕ) :
    rounded x j = ⌊(10 : ℝ)^j * x⌋ + flag x j := by
  let y := (10 : ℝ)^j * x
  have hd : radixBlock 10 j 1 x = ⌊10 * Int.fract y⌋ := by
    simpa [y] using radixBlock_eq_floor_fract 10 j 1 x
  have h₀ := Int.fract_nonneg y
  have h₁ := Int.fract_lt_one y
  have hxy : y = Int.fract y + ↑⌊y⌋ := by unfold Int.fract; ring
  change ⌊y + 1/2⌋ = ⌊y⌋ + flag x j
  unfold flag
  rw [hd]
  split_ifs with h
  · have h' : (5 : ℝ) ≤ 10 * Int.fract y := Int.le_floor.mp h
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  · have h' : 10 * Int.fract y < (5 : ℝ) := Int.floor_lt.mp (lt_of_not_ge h)
    simp only [add_zero]
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith

/-- Successive rounded prefixes give the signed digit with both carries. -/
theorem rounded_difference (x : ℝ) (j : ℕ) :
    rounded x (j+1) - 10 * rounded x j =
      radixBlock 10 j 1 x + flag x (j+1) - 10 * flag x j := by
  rw [rounded_eq_floor_add_flag, rounded_eq_floor_add_flag]
  change _ = ⌊(10 : ℝ)^(j+1)*x⌋ - 10 * ⌊(10 : ℝ)^j*x⌋ + _ - _
  ring

/-- A genuine 0 or 9 has signed digit equal to the flag change. -/
theorem endpoint_difference (x : ℝ) (j : ℕ)
    (h : radixBlock 10 j 1 x = 0 ∨ radixBlock 10 j 1 x = 9) :
    rounded x (j+1) - 10 * rounded x j = flag x (j+1) - flag x j := by
  rw [rounded_difference]
  rcases h with h | h <;> simp [flag, h]
  all_goals omega

theorem flag_binary (x : ℝ) (j : ℕ) : flag x j = 0 ∨ flag x j = 1 := by
  unfold flag
  split <;> simp

/-- Interior digits cannot disappear in the rounded difference. -/
theorem rounded_difference_zero_iff (x : ℝ) (j : ℕ) :
    rounded x (j+1) - 10 * rounded x j = 0 ↔
      (radixBlock 10 j 1 x = 0 ∨ radixBlock 10 j 1 x = 9) ∧
      flag x (j+1) = flag x j := by
  have hd : radixBlock 10 j 1 x = ⌊10 * Int.fract ((10 : ℝ)^j * x)⌋ := by
    simpa using radixBlock_eq_floor_fract 10 j 1 x
  have h₀ : 0 ≤ radixBlock 10 j 1 x := by
    rw [hd]
    apply Int.le_floor.mpr
    simp
  have h₁ : radixBlock 10 j 1 x < 10 := by
    rw [hd]
    apply Int.floor_lt.mpr
    have hf := Int.fract_lt_one ((10 : ℝ)^j*x)
    push_cast
    linarith
  rw [rounded_difference]
  unfold flag
  split_ifs <;> omega

/-- Finite polynomial for the signed differences of actual rounded prefixes. -/
noncomputable def signedCoeff (x : ℝ) : ℕ → ℤ
  | 0 => rounded x 0
  | j+1 => rounded x (j+1) - 10 * rounded x j

noncomputable def signedPrefix (x : ℝ) (N : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (N+1), monomial i (signedCoeff x i)

theorem signedPrefix_coeff (x : ℝ) {N j : ℕ} (hj : j ≤ N) :
    (signedPrefix x N).coeff j = signedCoeff x j := by
  simp [signedPrefix, finset_sum_coeff, coeff_monomial, Nat.lt_succ_of_le hj]

theorem endpoint_state_cut (x : ℝ) {N j : ℕ} (hj : j ≤ N)
    (h : ∀ i < N, radixBlock 10 i 1 x = 0 ∨ radixBlock 10 i 1 x = 9) :
    cutSum ((signedPrefix x N).map (Int.castRingHom (ZMod 3))) j =
      ((⌊x⌋ + flag x j : ℤ) : ZMod 3) := by
  apply differences_prefix _ (fun i => ((⌊x⌋ + flag x i : ℤ) : ZMod 3)) N _ _ j hj
  · rw [coeff_map, signedPrefix_coeff x (Nat.zero_le N)]
    simp [signedCoeff, rounded_eq_floor_add_flag]
  · intro i hi
    rw [coeff_map, signedPrefix_coeff x (by omega), signedCoeff, endpoint_difference x i (h i hi)]
    simp

/-- Polynomial cut of the cubic annihilator of the shifted square root. -/
theorem cubic_cut (g : (ZMod 3)[X]) (L j : ℕ) :
    cutSum (g^3 - C (2 * (10 : ZMod 3)^(2*L)) * g) j =
      cutSum g (j/3) + cutSum g j := by
  have h10 : (10 : ZMod 3) = 1 := by decide
  have h2 : (-2 : ZMod 3) = 1 := by decide
  have hp : g^3 - C (2 * (10 : ZMod 3)^(2*L)) * g = g^3 + g := by
    rw [h10, one_pow, mul_one, sub_eq_add_neg, ← neg_mul, ← map_neg, h2, map_one, one_mul]
  have hc : cutSum (g^3) j = cutSum g (j/3) := by simpa using prime_power_cut 3 1 g j
  rw [hp, ← hc]
  simp [cutSum, Finset.sum_add_distrib]

/-- The cut is the actual decimal-weighted integer prefix, before reduction. -/
theorem integer_cubic_cut (g : ℤ[X]) (L j : ℕ) :
    ((∑ i ∈ Finset.range (j+1),
      (g^3 - C (2 * (10 : ℤ)^(2*L)) * g).coeff i * 10^(j-i) : ℤ) : ZMod 3) =
      cutSum (g.map (Int.castRingHom (ZMod 3))) (j/3) +
      cutSum (g.map (Int.castRingHom (ZMod 3))) j := by
  rw [integer_cut_mod 3 10 (by decide)]
  simpa using cubic_cut (g.map (Int.castRingHom (ZMod 3))) L j

/-- A decimal-weighted cubic cut reads the two endpoint flags of the same real. -/
theorem endpoint_integer_cubic_cut (x : ℝ) {N j : ℕ} (L : ℕ) (hj : j ≤ N)
    (h : ∀ i < N, radixBlock 10 i 1 x = 0 ∨ radixBlock 10 i 1 x = 9) :
    let g := signedPrefix x N
    ((∑ i ∈ Finset.range (j+1),
      (g^3 - C (2 * (10 : ℤ)^(2*L)) * g).coeff i * 10^(j-i) : ℤ) : ZMod 3) =
      ((2 * ⌊x⌋ + flag x (j/3) + flag x j : ℤ) : ZMod 3) := by
  dsimp only
  rw [integer_cubic_cut, endpoint_state_cut x (by omega) h, endpoint_state_cut x hj h]
  push_cast
  ring

/-- The exceptional integer part forces a flip whenever the cubic cut vanishes. -/
theorem flags_flip {H u v : ℤ} (hH : (H : ZMod 3) = 1)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (h : ((2*H + u + v : ℤ) : ZMod 3) = 0) : u + v = 1 := by
  push_cast at h
  rw [hH] at h
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | decide | exact absurd h (by decide)

/-- Dividing a ternary digit index by three removes its last digit. -/
theorem ternary_floor_parent (t : ℝ) (m : ℕ) :
    ⌊(3 : ℝ)^(m+1) * t⌋₊ / 3 = ⌊(3 : ℝ)^m * t⌋₊ := by
  rw [← Nat.floor_div_ofNat]
  congr 1
  rw [pow_succ]
  ring

/-- The six residues a-2i for 0 ≤ i ≤ 5. -/
def sixResidues (a : ZMod 11) : Finset (ZMod 11) :=
  (Finset.range 6).image (fun i : ℕ => a - 2 * (i : ZMod 11))

theorem six_residue_intersections :
    ∀ a : ZMod 11, sixResidues a ∩ sixResidues (a+1) = {a+1} := by decide

theorem six_residue_intersection_card (H low : ZMod 11) :
    ((sixResidues (H-2*low)) ∩ sixResidues (H-2*low+1)).card = 1 := by
  rw [six_residue_intersections, Finset.card_singleton]

end DecimalBlocks.EndpointTernaryState
