import Mathlib.Tactic

namespace DecimalBlocks.HundredOneLateWindows

def shifts : List ℕ := [2, 7, 20, 31, 39, 46, 59, 66, 85, 94]
def avoidsSeven (w : ℕ) : Bool :=
  w%10 != 7 && w/10%10 != 7 && w/100%10 != 7 && w/1000%10 != 7
def clean (u e : ℕ) : Bool :=
  shifts.all fun a => avoidsSeven ((10000*((u+a)%101)+e)/101)
def nxt (u e : ℕ) : ℕ := (u+e)%101

/-- Longest remaining clean path after self-loops are omitted. Only
ten states have an outgoing clean non-loop. -/
def rank : ℕ → ℕ
  | 0 => 4 | 1 => 2 | 3 => 3 | 24 => 3 | 50 => 5
  | 61 => 2 | 62 => 1 | 97 => 2 | 99 => 2 | 100 => 3 | _ => 0

theorem rank_le_five (u : Fin 101) : rank u.val ≤ 5 := by
  revert u
  native_decide

/-- Every one of the 101 × 10000 real division transitions is checked. -/
theorem clean_edge_certificate : ∀ u : Fin 101, ∀ e : Fin 10000,
    clean u.val e.val = true →
      (u.val = 0 ∧ e.val = 0) ∨ (u.val = 100 ∧ e.val = 9999) ∨
      rank (nxt u.val e.val) + 1 ≤ rank u.val := by native_decide

def hit (u e : ℕ) : ℕ := if clean u e then 0 else 1

/-- A nonzero nearest-integer difference can be charged to a rank drop
on a clean edge. A hit pays for the difference and a rank rise of five. -/
theorem step_budget (u : Fin 101) (e : Fin 10000) (cost : ℕ)
    (one : cost ≤ 1)
    (loops : ((u.val = 0 ∧ e.val = 0) ∨ (u.val = 100 ∧ e.val = 9999)) → cost = 0) :
    cost + rank (nxt u.val e.val) ≤ rank u.val + 6*hit u.val e.val := by
  by_cases hc : clean u.val e.val = true
  · simp [hit, hc]
    rcases clean_edge_certificate u e hc with h | h | h
    · obtain ⟨hu, he⟩ := h
      simp [loops (Or.inl ⟨hu,he⟩), nxt, hu, he]
    · obtain ⟨hu, he⟩ := h
      simp [loops (Or.inr ⟨hu,he⟩), nxt, hu, he]
    · omega
  · have bounded : rank (nxt u.val e.val) ≤ 5 :=
      rank_le_five ⟨nxt u.val e.val, Nat.mod_lt _ (by decide)⟩
    simp [hit, hc]
    omega

theorem path_budget (N : ℕ) (cost hits height : ℕ → ℕ)
    (step : ∀ i, cost i + height (i+1) ≤ height i + 6*hits i) :
    (∑ i ∈ Finset.range N, cost i) + height N ≤
      height 0 + 6*(∑ i ∈ Finset.range N, hits i) := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    have h := step n
    omega

/-- Boundary term includes c₀, and the starting rank is at most five. -/
theorem support_budget (N K H : ℕ) (cost hits height : ℕ → ℕ)
    (step : ∀ i, cost i + height (i+1) ≤ height i + 6*hits i)
    (start : height 0 ≤ 5) (support : K ≤ 1 + ∑ i ∈ Finset.range N, cost i)
    (count : H = ∑ i ∈ Finset.range N, hits i) : K ≤ 6*H+6 := by
  have h := path_budget N cost hits height step
  omega

/-- If an actual tail is sufficiently close to an integer, the nearest
integer at the next block is exactly 10000 times that integer. -/
theorem nearest_on_loop (x : ℝ) (I : ℤ) (h : |x-(I:ℝ)| ≤ 1/(101*10000)) :
    ⌊10000*x+1/2⌋ = 10000*I := by
  apply Int.floor_eq_iff.mpr
  rw [abs_le] at h
  push_cast
  constructor <;> linarith

/-- Exact finite polynomial and completed square, retaining the +4
from the total approximation error in the integer-tail argument. -/
theorem finite_prefix_square (N K H : ℕ) (hk : K ≤ 6*H+6)
    (charge : 2*N ≤ 8 + 3*K*(K+1) + 6*K) :
    N ≤ 54*H^2+135*H+85 ∧ 8*N ≤ 27*(4*H+5)^2+5 := by
  have product : K*(K+1) ≤ (6*H+6)*(6*H+7) :=
    Nat.mul_le_mul hk (by omega)
  constructor <;> nlinarith

theorem finite_hit_lower (N K H : ℕ) (hk : K ≤ 6*H+6)
    (charge : 2*N ≤ 8 + 3*K*(K+1) + 6*K) :
    (Real.sqrt ((8*(N:ℝ)-5)/27)-5)/4 ≤ H := by
  have h : 8*(N:ℝ) ≤ 27*(4*(H:ℝ)+5)^2+5 := by
    exact_mod_cast (finite_prefix_square N K H hk charge).2
  have r : Real.sqrt ((8*(N:ℝ)-5)/27) ≤ 4*(H:ℝ)+5 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  linarith

open Polynomial

/-- The translated difference is divisible in ℤ[X]. Thus the quotient
has integral coefficients, in any degree and for any integer modulus. -/
theorem translated_difference (g : Polynomial ℤ) (c r : ℤ) :
    ∃ P : Polynomial ℤ,
      g.comp (C c * X + C r) - C (g.eval r) = C c * P := by
  have h := Polynomial.sub_dvd_eval_sub (C c * X + C r) (C r) (g.map C)
  simp only [add_sub_cancel_right, Polynomial.eval_map] at h
  change C c * X ∣ g.comp (C c * X + C r) - g.comp (C r) at h
  rw [Polynomial.comp_C] at h
  exact dvd_trans (dvd_mul_right (C c) X) h

/-- Every block power preserves the forbidden fractional residue. -/
theorem block_preserves_residue (g : Polynomial ℤ) (r : ℤ) (n : ℕ) :
    ((10000:ℤ)^n * g.eval r) % 101 = g.eval r % 101 := by
  have unit : (10000:ℤ) ≡ 1 [ZMOD 101] := by decide
  have eqn := (unit.pow n).mul_right (g.eval r)
  simpa [Int.ModEq] using eqn

theorem block_residue_nonzero (g : Polynomial ℤ) (r : ℤ) (n : ℕ)
    (hr : g.eval r % 101 ≠ 0) : ((10000:ℤ)^n * g.eval r) % 101 ≠ 0 := by
  rwa [block_preserves_residue]

/-- Six simultaneous positive observations single out eleven consecutive
cells and determine the entire unshifted four-digit word. -/
theorem six_shifts_read_9075 : ∀ u : Fin 101, ∀ e : Fin 10000,
    let seen := [5,18,29,37,57,83].all (fun k =>
      !(avoidsSeven ((10000*((u.val+k)%101)+e.val)/101)))
    (seen = true ↔ u.val = 91 ∧ 6647 ≤ e.val ∧ e.val ≤ 6657) ∧
    (seen = true → (10000*u.val+e.val)/101 = 9075) := by
  native_decide

/-- The source is unshifted; the observed rows use these nine other labels. -/
def sensor (i : Fin 9) : ℕ := #[5,18,29,37,44,57,64,83,92][i.val]!
def offset (h k : ℕ) : ℕ := 100*((10^h*k)%101)
def gridAfter (t o : ℕ) : ℕ := (t+o)%10100
def originalCell (o i : ℕ) : ℕ := (7070+i+10100-o)%10100

/-- On a half-open real cell, the translated two-digit word is the
indicated integer. This includes rational inputs on the lower boundary. -/
theorem actual_two_digit_word (z : ℝ) (t a : ℕ)
    (low : (t:ℝ) ≤ 10100*z) (high : 10100*z < (t:ℝ)+1) :
    ⌊100*(z+(a:ℝ)/101)⌋ % 100 = (((t+100*a)%10100/101:ℕ):ℤ) := by
  let w := (t+100*a)/101
  have l : 101*w ≤ t+100*a := by dsimp [w]; omega
  have h : t+100*a+1 ≤ 101*(w+1) := by dsimp [w]; omega
  have lr : 101*(w:ℝ) ≤ (t:ℝ)+100*a := by exact_mod_cast l
  have hr : (t:ℝ)+100*a+1 ≤ 101*((w:ℝ)+1) := by exact_mod_cast h
  have eqn : ⌊100*(z+(a:ℝ)/101)⌋ = (w:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [eqn]
  have rem : w%100 = (t+100*a)%10100/101 := by dsimp [w]; omega
  exact_mod_cast rem

/-- Once the first observed digit is 7, its shifted grid cell is exactly
7070+i, so only 1010 of the 10100 source cells need be inspected. -/
theorem first_positive_coverage (t o : ℕ) (ht : t < 10100) (ho : o < 10100)
    (hit₁ : gridAfter t o / 1010 = 7) :
    ∃ i : Fin 1010, t = originalCell o i.val := by
  unfold gridAfter at hit₁
  refine ⟨⟨(t+o)%10100-7070, by omega⟩, ?_⟩
  simp only [originalCell]
  omega

/-- Value is the least possible original two-digit word for an informative
pair. Its successor is the only other possibility. -/
def forcedFirstWord (h a b : ℕ) : Option ℕ :=
  match h, a, b with
  | 0, 5, 5 => some 72
  | 0, 5, 37 | 0, 5, 57 => some 70
  | 0, 5, 44 | 0, 5, 64 => some 73
  | 2, 5, 29 => some 75
  | 2, 5, 92 => some 78
  | _, _, _ => none

def jointCells (h a b : ℕ) : List ℕ :=
  ((List.range 1010).map (originalCell (offset h a))).filter fun t =>
    gridAfter t (offset h b) / 101 % 10 == 7

/-- The candidates counted below coincide with the original, unshifted
grid definition, in both directions, including the half-open endpoints. -/
theorem mem_jointCells (t h a b : ℕ) (ht : t < 10100) :
    t ∈ jointCells h a b ↔
      gridAfter t (offset h a) / 1010 = 7 ∧ gridAfter t (offset h b) / 101 % 10 = 7 := by
  have ho : offset h a < 10100 := by unfold offset; omega
  simp only [jointCells, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, second⟩
    refine ⟨?_, second⟩
    unfold gridAfter originalCell
    omega
  · rintro ⟨first, second⟩
    obtain ⟨i, hi⟩ := first_positive_coverage t (offset h a) ht ho first
    exact ⟨⟨i.val, i.isLt, hi.symm⟩, second⟩

/-- Complete classification in all four phases and for all 81 ordered
pairs. Every case has 101 compatible source cells. Any unlisted pair
admits an actual source whose first digit is different from 7. -/
theorem adjacent_pair_classification : ∀ h : Fin 4, ∀ i j : Fin 9,
    let a := sensor i
    let b := sensor j
    let cells := jointCells h.val a b
    cells.length = 101 ∧
      (match forcedFirstWord h.val a b with
      | none => cells.any (fun t => t/1010 != 7)
      | some w =>
        cells.all (fun t => t/1010 == 7 && (t/101 == w || t/101 == w+1)) &&
        cells.any (fun t => t/101 == w) && cells.any (fun t => t/101 == w+1)) = true := by
  native_decide

end DecimalBlocks.HundredOneLateWindows
