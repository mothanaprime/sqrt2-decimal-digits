import DecimalBlocks.RealDigits
import Mathlib.Tactic

namespace DecimalBlocks.WeakBinaryBlocks

/-- Triples in a seven-bit word; 0 represents digit 1 and 1 represents digit 4. -/
def triples (w : Fin 128) : Finset ℕ :=
  (Finset.range 5).image (fun i => (w.val / 2^i) % 8)

set_option maxRecDepth 8192 in
theorem seven_bit_alternatives : ∀ w : Fin 128, (triples w).card ≤ 3 →
    w.val / 16 % 2 = w.val / 4 % 2 ∨
    triples w = {1,2,4} ∨ triples w = {3,5,6} := by decide

/-- All rotations of the two nonconstant binary necklaces of period three
force one decimal digit of the actual multiple 37x after four source digits. -/
theorem necklace_window (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (d : ℕ)
    (words : (d=2 ∧ (decimalWindow x n=1141 ∨ decimalWindow x n=1411 ∨
                     decimalWindow x n=4114)) ∨
             (d=3 ∧ (decimalWindow x n=1441 ∨ decimalWindow x n=4414 ∨
                     decimalWindow x n=4144))) :
    decimalDigit (37*x) n = d := by
  rcases words with ⟨rfl,h|h|h⟩ | ⟨rfl,h|h|h⟩ <;>
    apply decimalWindow_forces_digit x hx n 37 _ (by decide) <;> rw [h]

def rotation4 (a b : Fin 10) (j : Fin 3) : ℕ :=
  match j.val with
  | 0 => 1101*a.val+10*b.val
  | 1 => 1011*a.val+100*b.val
  | _ => 110*a.val+1001*b.val

def target (a b : Fin 10) : ℕ := ((110*a.val+b.val)/3)%9

private theorem rotation_certificate : ∀ a b : Fin 10,
    a.val % 3 = b.val % 3 → a.val % 3 ≠ 0 → a ≠ b → ∀ j : Fin 3,
    0 < target a b ∧ target a b < 9 ∧
    37*rotation4 a b j/1000 = (37*(rotation4 a b j+1)-1)/1000 ∧
    37*rotation4 a b j/1000%10 = target a b := by decide

theorem all_necklaces (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (a b : Fin 10)
    (same : a.val % 3 = b.val % 3) (nonzero : a.val % 3 ≠ 0) (diff : a ≠ b)
    (j : Fin 3) (word : decimalWindow x n = rotation4 a b j) :
    decimalDigit (37*x) n = target a b := by
  obtain ⟨_,_,bounds,digit⟩ := rotation_certificate a b same nonzero diff j
  apply decimalWindow_forces_digit x hx n 37 _ (by decide) <;> rwa [word]

private theorem power_shape (h : ℕ) : ∃ t : ℕ, 10^h = 1+9*h+27*t := by
  induction h with
  | zero => exact ⟨0,rfl⟩
  | succ h ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨3*h+10*t, by rw [pow_succ,ht]; ring⟩

/-- The full modulus conditions in Kaneko's theorem in every base 10^h
with h not divisible by three. -/
theorem kaneko_moduli (h : ℕ) (good : ¬ 3 ∣ h) :
    Nat.Coprime 243 (10^h) ∧ 243 ∣ 729 ∧ 243 ∣ 54*(10^h-1) ∧
      ¬ 243 ∣ 161*(10^h-1)^2 := by
  obtain ⟨t,ht⟩ := power_shape h
  have hd : 10^h-1 = 9*(h+3*t) := by omega
  refine ⟨(by decide : Nat.Coprime 243 10).pow_right h, by decide, ?_, ?_⟩
  · exact ⟨2*(h+3*t), by rw [hd]; ring⟩
  · intro divides
    obtain ⟨k,hk⟩ := divides
    have hk' : 81*(161*(h+3*t)^2) = 81*(3*k) := by
      calc
        _ = 161*(10^h-1)^2 := by rw [hd]; ring
        _ = _ := by rw [hk]; ring
    have hthree : 3 ∣ 161*(h+3*t)^2 :=
      ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 81) hk'⟩
    have hs : 3 ∣ (h+3*t)^2 :=
      (Nat.prime_three.dvd_mul.mp hthree).resolve_left (by decide)
    have hh := Nat.prime_three.dvd_of_dvd_pow hs
    omega

private def allowed (a : Fin 10) : Prop := a.val=1 ∨ a.val=4

private instance (a : Fin 10) : Decidable (allowed a) := by unfold allowed; infer_instance

/-- Counts carry changes on allowed digits. Across any number of isolated
or consecutive outside digits the excess is at most one. -/
theorem jump_budget (a t : ℕ → Fin 10) (c : ℕ → Fin 4)
    (carry : ∀ n, 10*(c n).val+(a n).val = 3*(t n).val+1+(c (n+1)).val) (N : ℕ) :
    ((Finset.range N).filter (fun n => allowed (a n) ∧ c n ≠ c (n+1))).card ≤
      ((Finset.range N).filter (fun n => ¬allowed (a n))).card + 1 := by
  have one (n : ℕ) :
      (if allowed (a n) ∧ c n ≠ c (n+1) then 1 else 0) +
          (if (c n).val=3 then 1 else 0) ≤
      (if ¬allowed (a n) then 1 else 0) +
          (if (c (n+1)).val=3 then 1 else 0) := by
    have he := carry n
    simp only [allowed,Ne,Fin.ext_iff] at *
    split_ifs <;> omega
  have all (k : ℕ) :
      ((Finset.range k).filter (fun n => allowed (a n) ∧ c n ≠ c (n+1))).card +
         (if (c 0).val=3 then 1 else 0) ≤
      ((Finset.range k).filter (fun n => ¬allowed (a n))).card +
         (if (c k).val=3 then 1 else 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have oh := one k
      simp only [Finset.card_filter,Finset.sum_range_succ] at *
      omega
  have h := all N
  split_ifs at h <;> omega

/-- The endpoints of a carry segment with no jump have the same
transformed digit whenever they have the same source digit, at any lag. -/
theorem lag_rigidity (a t : ℕ → Fin 10) (c : ℕ → Fin 4)
    (carry : ∀ n, 10*(c n).val+(a n).val = 3*(t n).val+1+(c (n+1)).val)
    (i h : ℕ) (stable : ∀ j ≤ h, c (i+j) = c (i+j+1)) (same : a i = a (i+h)) :
    t i = t (i+h) := by
  have flat (j : ℕ) (hj : j ≤ h+1) : c (i+j)=c i := by
    induction j with
    | zero => simp
    | succ j ih => exact (stable j (by omega)).symm.trans (ih (by omega))
  have left := carry i
  have right := carry (i+h)
  have hfirst := flat 1 (by omega)
  have hend := flat (h+1) le_rfl
  rw [←Nat.add_assoc] at hend
  rw [hfirst,same] at left
  rw [hend,flat h (by omega)] at right
  apply Fin.ext
  omega

end DecimalBlocks.WeakBinaryBlocks
