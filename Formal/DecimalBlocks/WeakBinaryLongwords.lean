import DecimalBlocks.WeakBinaryBlocks

namespace DecimalBlocks.WeakBinaryLongwords

/-- Read four consecutive bits at offset i, numbered from the right.
Both three-cycles are invariant under reversal as dictionaries. -/
def block (w i : ℕ) : ℕ := (w / 2 ^ i) % 16

def subwords (w count : ℕ) : Finset ℕ :=
  (Finset.range count).image (block w)

def necklace (flip : Bool) : Finset ℕ :=
  if flip then {6, 11, 13} else {2, 4, 9}

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- In an eleven-bit window with distinct bits at positions 3 and 7, at most
four observed four-words force all rotations of one primitive three-cycle. -/
theorem eleven_bits : ∀ w : Fin 2048,
    w.val / 8 % 2 ≠ w.val / 128 % 2 → (subwords w.val 8).card ≤ 4 →
    necklace false ⊆ subwords w.val 8 ∨ necklace true ⊆ subwords w.val 8 := by
  decide +kernel

/-- With one extra nonconstant word available, both neighbors of a four-word
can be legal only when the central word itself belongs to the necklace. -/
theorem central_necklace : ∀ (w : Fin 64) (flip : Bool),
    ((subwords w.val 3) \ (necklace flip)).card ≤ 1 →
    0 ∉ subwords w.val 3 → 15 ∉ subwords w.val 3 →
    block w.val 1 ∈ necklace flip := by decide

/-- Consecutive allowed four-words have the same component indicator for
a mixed dictionary. Its two components are the three-cycle and a constant. -/
theorem mixed_adjacent : ∀ (w : Fin 32) (flip high : Bool),
    let e := necklace flip
    let c := if high then 15 else 0
    block w.val 0 ∈ insert c e → block w.val 1 ∈ insert c e →
    (block w.val 0 = c ↔ block w.val 1 = c) := by decide

theorem constant_window (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (c : Fin 10)
    (pos : 0 < c.val) (proper : c.val < 9)
    (word : decimalWindow x n = 1111*c.val) :
    decimalDigit (37*x) n = c.val := by
  have h : ∀ d : Fin 10, 0 < d.val → d.val < 9 →
      37*(1111*d.val)/1000 = (37*(1111*d.val+1)-1)/1000 ∧
      37*(1111*d.val)/1000%10 = d.val := by decide
  obtain ⟨hb,hd⟩ := h c pos proper
  apply decimalWindow_forces_digit x hx n 37 _ (by decide) <;> rwa [word]

end DecimalBlocks.WeakBinaryLongwords
