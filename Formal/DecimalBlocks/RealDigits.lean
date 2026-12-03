import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Irrational
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace DecimalBlocks

/-- The integer represented by the next k radix-b digits after a prefix of length n. -/
noncomputable def radixBlock (b n k : ℕ) (x : ℝ) : ℤ :=
  ⌊(b : ℝ) ^ (n + k) * x⌋ - (b : ℤ) ^ k * ⌊(b : ℝ) ^ n * x⌋

theorem radixBlock_eq_floor_fract (b n k : ℕ) (x : ℝ) :
    radixBlock b n k x = ⌊(b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x)⌋ := by
  have h : (b : ℝ) ^ (n + k) * x =
      (b : ℝ) ^ k * Int.fract ((b : ℝ) ^ n * x) +
        (((b : ℤ) ^ k * ⌊(b : ℝ) ^ n * x⌋ : ℤ) : ℝ) := by
    simp only [Int.fract, pow_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    ring
  rw [radixBlock, h, Int.floor_add_intCast]
  omega

theorem radixBlock_mul_eq_iff (b n k : ℕ) (hb : 2 ≤ b) (m v : ℤ) (x : ℝ) :
    radixBlock b n k ((m : ℝ) * x) = v ↔
      (v : ℝ) / (b : ℝ)^k ≤ Int.fract ((b : ℝ)^n * ((m : ℝ) * x)) ∧
      Int.fract ((b : ℝ)^n * ((m : ℝ) * x)) < ((v : ℝ) + 1) / (b : ℝ)^k := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hk : (0 : ℝ) < (b : ℝ)^k := pow_pos hb' k
  rw [radixBlock_eq_floor_fract, Int.floor_eq_iff, div_le_iff₀ hk, lt_div_iff₀ hk]
  simp only [mul_comm ((b : ℝ)^k)]

theorem radixBlock_mul_eq_iff_tail (b n k : ℕ) (hb : 2 ≤ b) (m v : ℤ) (x : ℝ) :
    radixBlock b n k ((m : ℝ) * x) = v ↔
      (v : ℝ) / (b : ℝ)^k ≤ Int.fract ((m : ℝ) * Int.fract ((b : ℝ)^n * x)) ∧
      Int.fract ((m : ℝ) * Int.fract ((b : ℝ)^n * x)) < ((v : ℝ) + 1) / (b : ℝ)^k := by
  have he : (b : ℝ)^n * ((m : ℝ) * x) =
      (m : ℝ) * Int.fract ((b : ℝ)^n * x) +
        ((m * ⌊(b : ℝ)^n * x⌋ : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_mul]
    ring
  rw [radixBlock_mul_eq_iff b n k hb m v x, he, Int.fract_add_intCast]

theorem radixBlock_eq_prefix_mod (b n k : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) :
    radixBlock b n k x = ((⌊(b : ℝ)^(n+k) * x⌋₊ % b^k : ℕ) : ℤ) := by
  let q := ⌊(b : ℝ)^(n+k) * x⌋₊
  let p := ⌊(b : ℝ)^n * x⌋₊
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hdiv : q / b^k = p := by
    dsimp [q, p]
    rw [← Nat.floor_div_natCast]
    congr 1
    push_cast
    rw [pow_add]
    field_simp
    ring
  have hsum : q % b^k + b^k*p = q := by
    rw [← hdiv]
    exact Nat.mod_add_div q (b^k)
  have hsum' : ((q % b^k : ℕ) : ℤ) + (b : ℤ)^k * (p : ℤ) = (q : ℤ) := by
    exact_mod_cast hsum
  unfold radixBlock
  rw [← Int.natCast_floor_eq_floor (show 0 ≤ (b : ℝ)^(n+k) * x by positivity),
      ← Int.natCast_floor_eq_floor (show 0 ≤ (b : ℝ)^n * x by positivity)]
  change (q : ℤ) - (b : ℤ)^k * (p : ℤ) = ((q % b^k : ℕ) : ℤ)
  omega

/-- Taking the complement of an irrational reflects every word value in b^k - 1. -/
theorem radixBlock_int_sub (b n k : ℕ) (hb : 2 ≤ b) (c : ℤ) (x : ℝ) (hx : Irrational x) :
    radixBlock b n k ((c : ℝ) - x) = (b : ℤ)^k - 1 - radixBlock b n k x := by
  have hb' : b ≠ 0 := by omega
  have hf (j : ℕ) : ⌊(b : ℝ)^j * ((c : ℝ) - x)⌋ =
      (b : ℤ)^j * c - ⌊(b : ℝ)^j * x⌋ - 1 := by
    have hi : Irrational ((b : ℝ)^j * x) := by
      simpa using hx.natCast_mul (m := b^j) (pow_ne_zero j hb')
    have hni : (b : ℝ)^j * x ∉ Set.range Int.cast := by
      rintro ⟨p, hp⟩
      exact hi.ne_int p hp.symm
    have he : (b : ℝ)^j * ((c : ℝ) - x) =
        -((b : ℝ)^j * x) + (((b : ℤ)^j * c : ℤ) : ℝ) := by
      push_cast
      ring
    rw [he, Int.floor_add_intCast, Int.floor_neg,
      (Int.ceil_eq_floor_add_one_iff_not_mem _).2 hni]
    ring
  unfold radixBlock
  rw [hf (n+k), hf n, pow_add (b : ℤ)]
  ring

/-- Zero-based positions, so decimalDigit x 0 is the first digit after the point. -/
noncomputable def decimalPrefix (x : ℝ) (n : ℕ) : ℕ := ⌊(10 : ℝ)^n * x⌋₊
noncomputable def decimalWindow (x : ℝ) (n : ℕ) : ℕ := decimalPrefix x (n+4) % 10000
noncomputable def decimalDigit (x : ℝ) (n : ℕ) : ℕ := decimalPrefix x (n+1) % 10

theorem decimalPrefix_succ_div (x : ℝ) (n : ℕ) :
    decimalPrefix x (n + 1) / 10 = decimalPrefix x n := by
  unfold decimalPrefix
  rw [← Nat.floor_div_ofNat]
  congr 1
  rw [pow_succ]
  ring

theorem decimalWindow_overlap (x : ℝ) (n : ℕ) :
    decimalWindow x n % 1000 = decimalWindow x (n+1) / 10 := by
  have h := decimalPrefix_succ_div x (n+4)
  change decimalPrefix x (n+4) % 10000 % 1000 =
    decimalPrefix x (n+4+1) % 10000 / 10
  omega

theorem decimalDigit_window_last (x : ℝ) (n : ℕ) :
    decimalDigit x (n + 3) = decimalWindow x n % 10 := by
  change decimalPrefix x (n+4) % 10 = decimalPrefix x (n+4) % 10000 % 10
  omega

theorem decimalWindow_forces_digit (x : ℝ) (hx : 0 ≤ x) (n m d : ℕ) (hm : 0 < m)
    (hsame : m * decimalWindow x n / 1000 = (m * (decimalWindow x n + 1) - 1) / 1000)
    (hdigit : m * decimalWindow x n / 1000 % 10 = d) :
    decimalDigit ((m : ℝ) * x) n = d := by
  let t := (10 : ℝ)^n * x
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let A : ℕ := ⌊10000 * t⌋₊
  let w := A % 10000
  let a := A / 10000
  let R := m * w / 1000
  have hA : decimalPrefix x (n + 4) = A := by
    dsimp [decimalPrefix, A, t]
    congr 1
    rw [pow_add]
    ring
  have hw : decimalWindow x n = w := by rw [decimalWindow, hA]
  rw [hw] at hsame hdigit
  have hlow : 1000 * R ≤ m * w := by dsimp [R]; omega
  have hhigh : m * (w+1) ≤ 1000 * (R+1) := by dsimp [R]; omega
  have hlow' : (1000 : ℝ) * R ≤ (m : ℝ) * w := by exact_mod_cast hlow
  have hhigh' : (m : ℝ) * ((w : ℝ) + 1) ≤ 1000 * ((R : ℝ) + 1) := by exact_mod_cast hhigh
  have hsplit : A = w + 10000 * a := (Nat.mod_add_div A 10000).symm
  have hsplit' : (A : ℝ) = (w : ℝ) + 10000 * (a : ℝ) := by exact_mod_cast hsplit
  have hlo : (A : ℝ) ≤ 10000 * t := Nat.floor_le (by positivity)
  have hhi : 10000 * t < (A : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hsplit'] at hlo hhi
  have hlo' := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) m)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hhi' := mul_lt_mul_of_pos_left hhi hm'
  have hval : ⌊10 * (m : ℝ) * t⌋₊ = 10 * (m * a) + R := by
    apply (Nat.floor_eq_iff (by positivity)).2
    push_cast
    constructor <;> nlinarith only [hlow', hhigh', hlo', hhi']
  have he : decimalPrefix ((m : ℝ) * x) (n+1) = ⌊10 * (m : ℝ) * t⌋₊ := by
    dsimp [decimalPrefix, t]
    congr 1
    rw [pow_succ]
    ring
  rw [decimalDigit, he, hval]
  change m * w / 1000 % 10 = d at hdigit
  change R % 10 = d at hdigit
  omega

theorem decimalWindow_forces (x : ℝ) (hx : 0 ≤ x) (n m : ℕ) (hm : 0 < m)
    (hsame : m * decimalWindow x n / 1000 = (m * (decimalWindow x n + 1) - 1) / 1000)
    (hseven : m * decimalWindow x n / 1000 % 10 = 7) :
    decimalDigit ((m : ℝ) * x) n = 7 :=
  decimalWindow_forces_digit x hx n m 7 hm hsame hseven

end DecimalBlocks
