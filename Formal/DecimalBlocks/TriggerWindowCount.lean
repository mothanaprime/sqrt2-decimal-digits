import Mathlib.Tactic

namespace DecimalBlocks.TriggerWindowCount

/-- A null label hits no row; label `some r` hits row r. -/
def missingAfter {K : ℕ} (missing : Finset (Fin K)) :
    Option (Fin K) → Finset (Fin K)
  | none => missing
  | some r => missing.erase r

/-- A legal extension keeps at least one row absent from the current window. -/
def legalExtensions {K : ℕ} (missing : Finset (Fin K)) : Finset (Option (Fin K)) :=
  Finset.univ.filter fun next => (missingAfter missing next).Nonempty

theorem extensions_singleton {K : ℕ} (r : Fin K) :
    legalExtensions {r} = Finset.univ.erase (some r) := by
  ext next
  cases next with
  | none => simp [legalExtensions, missingAfter]
  | some s =>
    by_cases h : s = r
    · subst s; simp [legalExtensions, missingAfter]
    · simp [legalExtensions, missingAfter, h, Ne.symm h]

theorem extensions_of_two_missing {K : ℕ} (missing : Finset (Fin K))
    (h : 2 ≤ missing.card) :
    legalExtensions missing = Finset.univ := by
  ext next
  simp only [legalExtensions, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  cases next with
  | none =>
    change missing.Nonempty
    exact Finset.card_pos.mp (by omega)
  | some s =>
    apply Finset.card_pos.mp
    have lower := Finset.pred_card_le_card_erase (s := missing) (a := s)
    change 0 < (missing.erase s).card
    omega

theorem extension_count {K : ℕ} (missing : Finset (Fin K)) (hm : missing.Nonempty) :
    (legalExtensions missing).card = K + if 2 ≤ missing.card then 1 else 0 := by
  by_cases h : 2 ≤ missing.card
  · rw [extensions_of_two_missing missing h]
    simp [h, Nat.add_comm]
  · have hpos := Finset.card_pos.mpr hm
    have hone : missing.card = 1 := by omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hone
    rw [if_neg h, hr, extensions_singleton, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Nat.add_comm]

/-- Summing the extensions separates the baseline K choices per prefix and
the extra single choice for prefixes with at least two missing labels. -/
theorem total_extension_count {K : ℕ} {α : Type*} (prefixes : Finset α)
    (missing : α → Finset (Fin K)) (legal : ∀ p ∈ prefixes, (missing p).Nonempty) :
    ∑ p ∈ prefixes, (legalExtensions (missing p)).card =
      prefixes.card * K + (prefixes.filter fun p => 2 ≤ (missing p).card).card := by
  classical
  calc
    _ = ∑ p ∈ prefixes, (K + if 2 ≤ (missing p).card then 1 else 0) :=
      Finset.sum_congr rfl fun p hp => extension_count _ (legal p hp)
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_boole]

/-- A 2 hits no row. A 0 or 1 gives a 7 precisely in row 7. -/
theorem sparse_inputs (r : Fin 9) :
    (10*r.val + 2)/9 ≠ 7 ∧
    ((10*r.val)/9 = 7 ↔ r.val = 7) ∧ ((10*r.val+1)/9 = 7 ↔ r.val = 7) := by
  have hr := r.isLt
  omega

/-- The leading two digits of a safe row used to mark a different translated row. -/
def pairStart (r : Fin 9) : ℕ :=
  match r.val with
  | 1 => 60
  | 2 => 50
  | 3 => 40
  | 4 => 30
  | 5 => 20
  | 6 => 10
  | 7 => 95
  | 8 => 85
  | _ => 0

/-- For each nonzero offset an entire closed two-digit cylinder in the safe
row translates strictly inside the open decimal seven cylinder. -/
theorem guarded_pair : ∀ r : Fin 9, r.val ≠ 0 → ∃ carry : Fin 2,
    630+900*carry.val < 9*pairStart r+100*r.val ∧
    9*(pairStart r+1)+100*r.val < 720+900*carry.val := by decide

/-- A nonintegral rational truncation still stays half a grid step from all
integers after a perturbation of at most half a grid step. -/
theorem marked_truncation_separation (a D : ℤ) (hD : 0 < D) (hnd : ¬ D ∣ a)
    (y : ℝ) (hnear : |(D:ℝ)*y-a| ≤ 1/2) (t : ℤ) :
    1/2 ≤ (D:ℝ)*|y-t| := by
  have hn : a-D*t ≠ 0 := sub_ne_zero.mpr (fun h => hnd ⟨t,h⟩)
  have hi : (1:ℝ) ≤ |(a:ℝ)-(D:ℝ)*t| := by exact_mod_cast Int.one_le_abs hn
  have hpos : (0:ℝ) < D := by exact_mod_cast hD
  have htriangle : |(a:ℝ)-(D:ℝ)*t| ≤ (D:ℝ)*|y-t| + |(D:ℝ)*y-a| := by
    calc
      _ = |(D:ℝ)*(y-t) + ((a:ℝ)-D*y)| := by congr 1; ring
      _ ≤ |(D:ℝ)*(y-t)| + |(a:ℝ)-D*y| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_of_pos hpos, abs_sub_comm (a:ℝ) (D*y)]
  linarith

/-- If the loss in one step is bounded by an earlier surviving mass discounted by
one half per elapsed step, each step preserves at least half the preceding mass. -/
theorem survival_halves (mass : ℕ → ℝ)
    (loss : ∀ n, ∃ j k : ℕ, j + k = n ∧
      mass n - mass (n + 1) ≤ mass j / (2 : ℝ) ^ (k + 1)) :
    ∀ n, mass n ≤ 2 * mass (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨j, k, hjk, hloss⟩ := loss n
    have chain : ∀ i : ℕ, j + i ≤ n → mass j ≤ (2 : ℝ) ^ i * mass (j + i) := by
      intro i
      induction i with
      | zero => simp
      | succ i prev =>
        intro bound
        have step := ih (j + i) (by omega)
        calc
          mass j ≤ (2 : ℝ) ^ i * mass (j + i) := prev (by omega)
          _ ≤ (2 : ℝ) ^ i * (2 * mass (j + i + 1)) :=
            mul_le_mul_of_nonneg_left step (by positivity)
          _ = (2 : ℝ) ^ (i + 1) * mass (j + (i + 1)) := by
            rw [pow_succ, Nat.add_assoc]
            ring
    have past := chain k (by omega)
    rw [hjk] at past
    have hl := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (k + 1))).mp hloss
    rw [pow_succ] at hl
    have cancel : (2 : ℝ) ^ k * (2 * (mass n - mass (n + 1))) ≤
        (2 : ℝ) ^ k * mass n := by
      calc
        _ = (mass n - mass (n + 1)) * ((2 : ℝ) ^ k * 2) := by ring
        _ ≤ mass j := hl
        _ ≤ _ := past
    have half := le_of_mul_le_mul_left cancel (by positivity)
    linarith

end DecimalBlocks.TriggerWindowCount
