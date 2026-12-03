import DecimalBlocks.ReflectedSevenEntropy

namespace DecimalBlocks.ReflectedSevenOptimal

inductive Special | four | five deriving DecidableEq

/-- Action of the two no-marker carry matrices on a terminal-weight column. -/
def step : Special → ℤ × ℤ → ℤ × ℤ
  | .four, (a,b) => (5*a+4*b, 4*a+4*b)
  | .five, (a,b) => (6*a+2*b, 5*a+4*b)

def marker : Special → ℤ × ℤ | .four => (0,1) | .five => (1,0)
def trace : Special → ℤ | .four => 9 | .five => 10

def column (k : Special) (v : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => v
  | t+1 => step k (column k v t)

def delta (k : Special) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((step k v).1+(9-trace k)*v.1, (step k v).2+(9-trace k)*v.2)

theorem column_delta (k : Special) (v : ℤ × ℤ) (t : ℕ) :
    column k (delta k v) t = delta k (column k v t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [column, ih]
    cases k <;> rcases column _ v t with ⟨a,b⟩ <;> simp [delta,step,trace]
    ring_nf
    trivial

def a (k : Special) (t : ℕ) : ℤ := (column k (marker k) t).2

def ordinary {R : Type*} [Ring R] (t : ℕ) (x : R) : R := x^t*(x-9)-8^t

def exceptional {R : Type*} [Ring R] (k : Special) (t : ℕ) (x : R) : R :=
  x^t*(x-1)*(x-9) - ((x-trace k)*a k t + a k (t+1))

private def Dominates (v : ℤ × ℤ) (b : ℤ) : Prop := b<v.1 ∧ b<v.2

private theorem step_lower (k : Special) {v : ℤ × ℤ} {b : ℤ} (hb : 0≤b)
    (hv : Dominates v b) : Dominates (step k v) (8*b) := by
  rcases v with ⟨x,y⟩
  cases k <;> simp [Dominates,step] at * <;> omega

/-- Both columns at t=14 are checked by reduction in the kernel. -/
theorem columns_at_fourteen (k : Special) :
    (8:ℤ)^14 < (column k (marker k) 14).1 ∧
    (8:ℤ)^14 < (column k (marker k) 14).2 ∧
    (8:ℤ)^15 < (column k (delta k (marker k)) 14).1 ∧
    (8:ℤ)^15 < (column k (delta k (marker k)) 14).2 := by
  cases k <;> decide

theorem column_bounds (k : Special) {t : ℕ} (ht : 14 ≤ t) :
    (8:ℤ)^t < a k t ∧ (8:ℤ)^(t+1) < a k (t+1) + (9-trace k)*a k t := by
  have both (n : ℕ) (hn : 14 ≤ n) :
      Dominates (column k (marker k) n) (8^n) ∧
      Dominates (column k (delta k (marker k)) n) (8^(n+1)) := by
    induction n, hn using Nat.le_induction with
    | base =>
      obtain ⟨h₁,h₂,h₃,h₄⟩ := columns_at_fourteen k
      exact ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    | succ n _ ih =>
      constructor
      · simpa [column,pow_succ, mul_comm] using step_lower k (by positivity) ih.1
      · simpa [column,pow_succ, mul_comm] using step_lower k (by positivity) ih.2
  obtain ⟨u,v⟩ := both t ht
  rw [column_delta] at v
  exact ⟨u.2,v.2⟩

/-- At the ordinary root, both exceptional polynomials are strictly negative for t≥14. -/
theorem large_separation (k : Special) {t : ℕ} (ht : 14≤t) {x : ℝ}
    (hx : 9≤x) (zero : ordinary t x = 0) : exceptional k t x < 0 := by
  obtain ⟨h₁,h₂⟩ := column_bounds k ht
  have h₁' : (8:ℝ)^t < a k t := by exact_mod_cast h₁
  have h₂' : (8:ℝ)^(t+1) < a k (t+1) + (9-(trace k:ℝ))*a k t := by exact_mod_cast h₂
  have p := mul_le_mul_of_nonneg_left h₁'.le (sub_nonneg.mpr hx)
  have q : x^t*(x-9) = 8^t := sub_eq_zero.mp zero
  unfold exceptional
  rw [show x^t*(x-1)*(x-9) = (x-1)*(x^t*(x-9)) by ring, q]
  rw [pow_succ] at h₂'
  nlinarith only [p,h₂']

/-- Rational separators x for t=0,...,13 (window length L=t+1). -/
def separatorNumerator : ℕ → ℕ
  | 0 => 9556 | 1 => 9503 | 2 => 9455 | 3 => 9411 | 4 => 9373
  | 5 => 9340 | 6 => 9312 | 7 => 9287 | 8 => 9265 | 9 => 9245
  | 10 => 9226 | 11 => 9207 | 12 => 9190 | _ => 9174

def separator (t : Fin 14) : ℚ := (separatorNumerator t.val : ℚ)/1000

set_option maxRecDepth 8000 in
theorem finite_separation (t : Fin 14) :
    9 < separator t ∧ separator t < 10 ∧ exceptional .five t.val (separator t) < 0 ∧
    (if t.val < 12 then
        0 < exceptional .four t.val (separator t) ∧ ordinary t.val (separator t) < 0
     else 0 < ordinary t.val (separator t) ∧ exceptional .four t.val (separator t) < 0) := by
  fin_cases t <;> decide +kernel

private theorem a_upper (k : Special) (t : ℕ) : a k t ≤ (9:ℤ)^t := by
  suffices h : (column k (marker k) t).1 ≤ (9:ℤ)^t ∧
      (column k (marker k) t).2 ≤ (9:ℤ)^t from h.2
  induction t with
  | zero => cases k <;> decide
  | succ t ih =>
    have hp : 0 ≤ (9:ℤ)^t := by positivity
    cases k <;> rcases hh : column _ (marker _) t with ⟨u,v⟩ <;>
      rw [hh] at ih <;> simp only [column,hh,step,pow_succ] at * <;> omega

theorem exceptional_increasing (k : Special) (t : ℕ) :
    StrictMonoOn (exceptional (R:=ℝ) k t) (Set.Ici 9) := by
  intro x hx y _ hxy
  change 9≤x at hx
  have hxpos : 0<x := by linarith
  have coeff : (a k t : ℝ) ≤ (9:ℝ)^t := by exact_mod_cast a_upper k t
  have xpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9) hx t
  have xpos := pow_pos hxpos t
  have gap : 0 < x^t*(x-1) - (a k t:ℝ) := by
    nlinarith only [coeff,xpow, mul_pos xpos (show 0 < x-2 by linarith)]
  have slope := mul_le_mul (pow_le_pow_left₀ hxpos.le hxy.le t)
    (show x-1≤y-1 by linarith) (show 0≤x-1 by linarith) (pow_nonneg (hxpos.le.trans hxy.le) t)
  have comp := (mul_lt_mul_of_pos_right (show x-9<y-9 by linarith) gap).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_right slope (a k t:ℝ)) (show 0≤y-9 by linarith))
  unfold exceptional
  linarith only [comp]

private theorem ordinary_increasing (t : ℕ) :
    StrictMonoOn (ordinary (R:=ℝ) t) (Set.Ici 9) := by
  intro x hx y _ hxy
  change 9≤x at hx
  have xpos : 0<x := by linarith
  apply sub_lt_sub_right
  exact (mul_lt_mul_of_pos_left (show x-9<y-9 by linarith) (pow_pos xpos t)).trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ xpos.le hxy.le t) (by linarith))

/-- Ordering of all three candidate roots, uniformly in the window length L=t+1. -/
theorem optimal_root (t : ℕ) {r₀ r₄ r₅ : ℝ} (h₀ : 9≤r₀) (h₄ : 9≤r₄) (h₅ : 9≤r₅)
    (e₀ : ordinary t r₀=0) (e₄ : exceptional .four t r₄=0) (e₅ : exceptional .five t r₅=0) :
    if t < 12 then r₄<r₀ ∧ r₄<r₅ else r₀<r₄ ∧ r₀<r₅ := by
  have order {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ici 9)) {x y}
      (hx : 9≤x) (hy : 9≤y) (h : f x < f y) : x<y := by
    exact lt_of_not_ge fun hh => (not_le_of_gt h) (hf.monotoneOn hy hx hh)
  by_cases ht : 14 ≤ t
  · rw [if_neg (by omega : ¬t<12)]
    exact ⟨order (exceptional_increasing _ _) h₀ h₄ (e₄ ▸ large_separation .four ht h₀ e₀),
      order (exceptional_increasing _ _) h₀ h₅ (e₅ ▸ large_separation .five ht h₀ e₀)⟩
  · let i : Fin 14 := ⟨t, by omega⟩
    let x : ℝ := (separator i : ℝ)
    obtain ⟨low,_,neg₅,h⟩ := finite_separation i
    have hx : 9≤x := (show (9:ℝ)<x by dsimp [x]; exact_mod_cast low).le
    have exc (k) : ((exceptional k i.val (separator i):ℚ):ℝ) = exceptional k t x := by
      simp [exceptional,x,i]
    have ord : ((ordinary i.val (separator i):ℚ):ℝ) = ordinary t x := by simp [ordinary,x,i]
    have h₅x : exceptional .five t x < 0 := by rw [←exc]; exact_mod_cast neg₅
    have right₅ := order (exceptional_increasing _ _) hx h₅ (e₅ ▸ h₅x)
    split <;> rename_i hcase
    · rw [if_pos (show i.val<12 from hcase)] at h
      have a₄ : 0 < exceptional .four t x := by rw [←exc]; exact_mod_cast h.1
      have a₀ : ordinary t x < 0 := by rw [←ord]; exact_mod_cast h.2
      have left₄ := order (exceptional_increasing _ _) h₄ hx (e₄ ▸ a₄)
      exact ⟨left₄.trans (order (ordinary_increasing _) hx h₀ (e₀ ▸ a₀)), left₄.trans right₅⟩
    · rw [if_neg (show ¬i.val<12 from hcase)] at h
      have a₀ : 0 < ordinary t x := by rw [←ord]; exact_mod_cast h.1
      have a₄ : exceptional .four t x < 0 := by rw [←exc]; exact_mod_cast h.2
      have left₀ := order (ordinary_increasing _) h₀ hx (e₀ ▸ a₀)
      exact ⟨left₀.trans (order (exceptional_increasing _ _) hx h₄ (e₄ ▸ a₄)), left₀.trans right₅⟩

end DecimalBlocks.ReflectedSevenOptimal
