import Mathlib.Tactic
import Mathlib.Analysis.Normed.Group.AddCircle

namespace DecimalBlocks.BinaryForbiddenShortWindows

/-- A common multiple of several block differences gives one sufficient
test for separation on the circle for every component. -/
theorem block_phase_of_multiple {d m : ℕ} (hm : 0 < m)
    (z : AddCircle (1 : ℝ)) {η : ℝ} (h : η < ‖(m*d) • z‖) :
    η / m < ‖d • z‖ := by
  rw [mul_smul] at h
  apply (div_lt_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
  rw [mul_comm]
  exact h.trans_le norm_nsmul_le

/-- The first bit is the most significant; only adjacent 0,1 is disallowed. -/
def avoidRise : List Bool → Prop
  | [] => True
  | a :: w => (w.head? = some true → a = true) ∧ avoidRise w

private theorem zero_tail (w : List Bool) (h : avoidRise (false :: w)) :
    false :: w = List.replicate (w.length + 1) false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hb : b = false := by
      cases b with
      | false => rfl
      | true => exact Bool.noConfusion (h.1 rfl)
    subst b
    rw [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons false) (ih h.2)

private theorem zero_valid (k : ℕ) : avoidRise (List.replicate k false) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [List.replicate_succ]
    refine ⟨?_, ih⟩
    cases k <;> simp [List.replicate_succ]

/-- All possible single-switch words, including both constant words. -/
def switchWord (k z : ℕ) : List Bool := List.replicate k true ++ List.replicate z false

theorem valid_switch (k z : ℕ) : avoidRise (switchWord k z) := by
  induction k with
  | zero => simpa [switchWord] using zero_valid z
  | succ k ih =>
    simp only [switchWord, List.replicate_succ, List.cons_append]
    exact ⟨fun _ => rfl, ih⟩

theorem classify (w : List Bool) (h : avoidRise w) :
    ∃ k z : ℕ, w = switchWord k z := by
  induction w with
  | nil => exact ⟨0,0,rfl⟩
  | cons b w ih =>
    cases b with
    | false => exact ⟨0,w.length+1,zero_tail w h⟩
    | true =>
      obtain ⟨k,z,hk⟩ := ih h.2
      exact ⟨k+1,z,congrArg (List.cons true) hk⟩

def value : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 2 ^ w.length else 0) + value w

private theorem zero_value (z : ℕ) : value (List.replicate z false) = 0 := by
  induction z with
  | zero => rfl
  | succ z ih => simp [List.replicate_succ, value, ih]

/-- The cylinder left endpoint, in units of 2 to the negative word length. -/
theorem switch_value (k z : ℕ) :
    value (switchWord k z) + 2^z = 2^(k+z) := by
  induction k with
  | zero => simp [switchWord,zero_value]
  | succ k ih =>
    change 2^(switchWord k z).length + value (switchWord k z) + 2^z = 2^(k+1+z)
    rw [Nat.add_assoc, ih]
    simp only [switchWord, List.length_append, List.length_replicate]
    rw [show k+1+z = k+z+1 by omega, pow_succ]
    omega

def allSwitches (n : ℕ) : List (List Bool) :=
  (List.range (n+1)).map fun k => switchWord k (n-k)

theorem switches_complete {n : ℕ} (w : List Bool) :
    w ∈ allSwitches n ↔ w.length = n ∧ avoidRise w := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hkn : k < n+1 := List.mem_range.mp hk
    refine ⟨?_,valid_switch ..⟩
    simp only [switchWord,List.length_append,List.length_replicate]
    omega
  · rintro ⟨h,hv⟩
    obtain ⟨k,z,rfl⟩ := classify _ hv
    simp only [switchWord,List.length_append,List.length_replicate] at h
    refine List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),?_⟩
    rw [show n-k=z by omega]

private theorem count_ones (k z : ℕ) :
    ((switchWord k z).filter id).length = k := by simp [switchWord]

theorem switch_count (n : ℕ) :
    (allSwitches n).Nodup ∧ (allSwitches n).length = n+1 := by
  refine ⟨List.nodup_range.map ?_,by simp [allSwitches]⟩
  intro k j h
  have h' := congrArg (fun (w : List Bool) => (w.filter id).length) h
  simpa only [count_ones] using h'

/-- In a unimodular basis of consecutive convergents the strip of height
one forces the coefficients to be nonnegative and the first positive. -/
theorem strip_coordinates {x : ℝ} (hx : 0 < x)
    {a b q r : ℤ} (hq : 0 < q) (hr : 0 ≤ r)
    (hk : 0 < a*q+b*r) (hs : |(a : ℝ)*x-b| < 1) :
    1 ≤ a ∧ 0 ≤ b := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hs
  have ha : 1 ≤ a := by
    by_contra! h
    have ha' : a ≤ 0 := by omega
    have hax := mul_nonpos_of_nonpos_of_nonneg
      (show (a : ℝ) ≤ 0 by exact_mod_cast ha') hx.le
    have hb' : (b : ℝ) < 1 := by linarith
    have hb1 : b < 1 := by exact_mod_cast hb'
    have hb : b ≤ 0 := by omega
    have h1 := mul_nonpos_of_nonpos_of_nonneg ha' hq.le
    have h2 := mul_nonpos_of_nonpos_of_nonneg hb hr
    omega
  have hax := mul_nonneg (show (0 : ℝ) ≤ a by exact_mod_cast (show 0 ≤ a by omega)) hx.le
  have hb' : (-1 : ℝ) < b := by linarith
  have hb : (-1 : ℤ) < b := by exact_mod_cast hb'
  exact ⟨ha,by omega⟩

/-- Before the next denominator, the sole candidate on the opposite side
of the origin is the intermediate convergent with coefficients (1,1). -/
theorem opposite_candidate {x : ℝ} (hx : 0 < x) (hx' : x < 1)
    {a b q r : ℤ} (hq : 0 < q) (hr : 0 ≤ r)
    (hk : 0 < a*q+b*r) (hk' : a*q+b*r < 2*q+r)
    (hs : |(a : ℝ)*x-b| < 1) (hneg : (a : ℝ)*x-b < 0) :
    a = 1 ∧ b = 1 := by
  obtain ⟨ha,_⟩ := strip_coordinates hx hq hr hk hs
  have hb' : (0 : ℝ) < b := by
    have hax := mul_pos (show (0:ℝ) < a by exact_mod_cast (show 0 < a by omega)) hx
    linarith
  have hb : 1 ≤ b := by
    have : (0:ℤ) < b := by exact_mod_cast hb'
    omega
  have hae : a = 1 := by
    by_contra h
    have h1 := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ a by omega) hq.le
    have h2 := mul_le_mul_of_nonneg_right hb hr
    nlinarith
  subst a
  obtain ⟨hl,_⟩ := abs_lt.mp hs
  have hup : (b : ℝ) < 2 := by push_cast at hl; linarith
  have : b < 2 := by exact_mod_cast hup
  exact ⟨rfl,by omega⟩

end DecimalBlocks.BinaryForbiddenShortWindows
