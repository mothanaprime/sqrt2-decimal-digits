import Mathlib.Tactic

namespace DecimalBlocks.UniformDigitCoupling

abbrev Digit := ZMod 10

/-- Each two-digit entry adds one unit of mass to that ordered pair.
The baseline contributes one unit on every allowed cell. -/
private def extra : ℕ → ℕ → List ℕ
  | 1, 1 => [22, 25, 36, 39, 42, 45, 53, 53, 64, 68, 76, 79, 87, 87, 94, 98]
  | 1, 2 => [25, 29, 36, 39, 44, 44, 51, 51, 63, 68, 73, 76, 87, 87, 95, 98]
  | 1, 3 => [25, 25, 36, 39, 44, 44, 51, 58, 66, 68, 72, 79, 87, 87, 91, 92]
  | 1, 4 => [21, 25, 39, 39, 43, 45, 53, 56, 62, 67, 72, 77, 88, 88, 91, 96]
  | 1, 5 => [21, 21, 32, 38, 43, 43, 54, 54, 66, 66, 77, 77, 82, 88, 99, 99]
  | 2, 2 => [16, 16, 38, 38, 44, 49, 51, 55, 63, 63, 71, 79, 87, 87, 94, 95]
  | 2, 3 => [15, 15, 32, 36, 44, 47, 56, 58, 61, 68, 72, 77, 84, 89, 91, 99]
  | 2, 4 => [17, 18, 32, 35, 43, 46, 58, 59, 61, 65, 76, 79, 81, 87, 92, 93]
  | 2, 5 => [18, 18, 31, 31, 43, 46, 56, 57, 62, 62, 79, 79, 83, 87, 94, 94]
  | 3, 3 => [17, 19, 22, 27, 42, 45, 56, 56, 61, 61, 78, 78, 84, 84, 95, 99]
  | 3, 4 => [11, 13, 21, 28, 45, 45, 56, 56, 62, 62, 79, 79, 87, 87, 93, 98]
  | 3, 5 => [11, 11, 22, 29, 43, 47, 53, 54, 64, 69, 72, 76, 86, 88, 97, 98]
  | 4, 4 => [15, 18, 21, 29, 36, 39, 51, 52, 62, 67, 73, 75, 83, 87, 96, 98]
  | 4, 5 => [11, 17, 21, 29, 33, 33, 54, 56, 62, 69, 76, 77, 82, 84, 98, 98]
  | 5, 5 => [18, 18, 22, 22, 33, 33, 47, 47, 66, 66, 71, 71, 89, 89, 94, 94]
  | _, _ => []

/-- The two missing digits are 0 and d+1. The five distances account for
translation in the cyclic group, without requiring independent reflections. -/
def live (d : Fin 5) (a : Digit) : Bool := decide (a ≠ 0 ∧ a.val ≠ d.val+1)

def table (d e : Fin 5) (a b : Digit) : ℕ :=
  if live d a && live e b then
    1 + (if d≤e then (extra (d.val+1) (e.val+1)).count (10*a.val+b.val)
         else (extra (e.val+1) (d.val+1)).count (10*b.val+a.val))
  else 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
/-- Exact integer certificates of row/column mass 10 and diagonal mass 8.
After division by 80 they give the three requested marginals. -/
theorem certificate (d e : Fin 5) :
    (∀ a : Digit, (∑ b : Digit, table d e a b) = if live d a then 10 else 0) ∧
    (∀ b : Digit, (∑ a : Digit, table d e a b) = if live e b then 10 else 0) ∧
    (∀ k : Digit, (∑ a : Digit, table d e a (k-a))=8) := by
  fin_cases d <;> fin_cases e <;> decide

theorem positive_cell (d e : Fin 5) (a b : Digit) (ha : live d a) (hb : live e b) :
    1 ≤ table d e a b := by
  simp [table, ha, hb]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Any omitted pair is a translate of one of the five normalized pairs. -/
theorem translate_pair : ∀ x y : Digit, x ≠ y → ∃ s : Digit, ∃ d : Fin 5,
    ∀ a : Digit, live d (a-s) = decide (a≠x ∧ a≠y) := by decide

private theorem sum_sub (s : Digit) (f : Digit → ℕ) : (∑ b, f (b-s))= ∑ b, f b :=
  (Equiv.subRight s).sum_comp f

/-- Translate the certificates to arbitrary support pairs. Each allowed
cell costs at least 1 of 80 units, even when the two supports differ. -/
theorem eight_coupling {x y u v : Digit} (hxy : x≠y) (huv : u≠v) :
    ∃ W : Digit → Digit → ℕ,
      (∀ a, (∑ b, W a b) = if a≠x ∧ a≠y then 10 else 0) ∧
      (∀ b, (∑ a, W a b) = if b≠u ∧ b≠v then 10 else 0) ∧
      (∀ k, (∑ a, W a (k-a))=8) ∧
      (∀ a b, a≠x → a≠y → b≠u → b≠v → 1≤W a b) := by
  obtain ⟨s,d,ds⟩ := translate_pair x y hxy
  obtain ⟨t,e,et⟩ := translate_pair u v huv
  refine ⟨fun a b => table d e (a-s) (b-t), ?_, ?_, ?_, ?_⟩
  · intro a
    rw [sum_sub t (table d e (a-s)), (certificate d e).1, ds]
    simp
  · intro b
    rw [sum_sub s (fun a => table d e a (b-t)), (certificate d e).2.1, et]
    simp
  · intro k
    have diff (a : Digit) : k-a-t = (k-s-t)-(a-s) := by abel
    calc
      _ = ∑ a : Digit, table d e (a-s) (k-s-t-(a-s)) :=
        Finset.sum_congr rfl fun a _ => congrArg (table d e (a-s)) (diff a)
      _ = _ := by
        rw [sum_sub s (fun a => table d e a (k-s-t-a)), (certificate d e).2.2]
  · intro a b ax ay bu bv
    apply positive_cell
    · simp [ds,ax,ay]
    · simp [et,bu,bv]

end DecimalBlocks.UniformDigitCoupling
