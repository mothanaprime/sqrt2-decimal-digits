import DecimalBlocks.RealDigits
import Mathlib.Tactic

namespace DecimalBlocks.WeakDigitDynamics

open Finset

private theorem prefixStep (x : ℝ) (n : ℕ) :
    decimalPrefix x (n+1) = 10*decimalPrefix x n + decimalDigit x n := by
  have := decimalPrefix_succ_div x n
  unfold decimalDigit
  omega

private theorem repeatedPair (m : ℕ) (j : ℤ)
    (lo : -9 ≤ 9*(m:ℤ)-100*j) (hi : 9*(m:ℤ)-100*j ≤ 0) :
    (m/10)%10 = m%10 := by
  have split := Int.emod_add_ediv j 9
  have hlow := Int.emod_nonneg j (by decide : (9:ℤ) ≠ 0)
  have hupp := Int.emod_lt_of_pos j (by decide : (0:ℤ) < 9)
  interval_cases h : j % 9 <;> omega

/-- Three copies of a digit in the given residue class force an equal
adjacent pair at the same position in the rational affine image. -/
theorem three_copies_force_equal {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (r n d : ℕ) (rel : 27*z = 9*x - r)
    (res : d % 3 = r % 3)
    (h₀ : decimalDigit x n = d) (h₁ : decimalDigit x (n+1) = d)
    (h₂ : decimalDigit x (n+2) = d) :
    decimalDigit z n = decimalDigit z (n+1) := by
  let p := decimalPrefix x n
  let m := decimalPrefix z (n+2)
  let t := (10:ℝ)^n*x
  let w := (10:ℝ)^n*z
  have pref : decimalPrefix x (n+3) = 1000*p + 111*d := by
    dsimp [p]
    have s₀ := prefixStep x n
    have s₁ := prefixStep x (n+1)
    have s₂ := prefixStep x (n+2)
    change decimalPrefix x (n+2) = _ at s₁
    change decimalPrefix x (n+3) = _ at s₂
    rw [h₀] at s₀
    rw [h₁] at s₁
    rw [h₂] at s₂
    omega
  have px : 1000*(p:ℝ)+111*d ≤ 1000*t ∧ 1000*t < 1000*p+111*d+1 := by
    have low := Nat.floor_le (show 0 ≤ (10:ℝ)^(n+3)*x by positivity)
    have high := Nat.lt_floor_add_one ((10:ℝ)^(n+3)*x)
    change (decimalPrefix x (n+3):ℝ) ≤ _ at low
    change _ < (decimalPrefix x (n+3):ℝ) + 1 at high
    rw [pref,pow_add] at low high
    push_cast at low high
    dsimp [t]
    constructor <;> linarith
  have mz : (m:ℝ) ≤ 100*w ∧ 100*w < m+1 := by
    have low := Nat.floor_le (show 0 ≤ (10:ℝ)^(n+2)*z by positivity)
    have high := Nat.lt_floor_add_one ((10:ℝ)^(n+2)*z)
    change (m:ℝ) ≤ _ at low
    change _ < (m:ℝ) + 1 at high
    rw [pow_add] at low high
    dsimp [w]
    constructor <;> linarith
  have pmod : (10:ℕ)^n % 3 = 1 := by norm_num [Nat.pow_mod]
  have hmod : ((10:ℕ)^n*r)%3 = r%3 := by rw [Nat.mul_mod,pmod]; simp
  have multiple : (3:ℤ) ∣ 9*(p:ℤ)+(d:ℤ)-((10:ℕ)^n*r:ℕ) := by omega
  obtain ⟨j,hj⟩ := multiple
  have hj' : 9*(p:ℝ)+d-(10:ℝ)^n*r = 3*j := by exact_mod_cast hj
  have scaled : 27*w = 9*t - (10:ℝ)^n*r := by
    dsimp [w,t]
    linear_combination (10:ℝ)^n * rel
  have dlt : d < 10 := h₀ ▸ Nat.mod_lt _ (by decide : 0 < 10)
  have dlt' : (d:ℝ) < 10 := by exact_mod_cast dlt
  have dpos : (0:ℝ) ≤ d := by positivity
  obtain ⟨pl,pu⟩ := px
  obtain ⟨ml,mu⟩ := mz
  have low' : (-10:ℝ) < 9*(m:ℝ)-100*j := by linarith
  have high' : 9*(m:ℝ)-100*j < 1 := by linarith
  have low : (-10:ℤ) < 9*(m:ℤ)-100*j := by exact_mod_cast low'
  have high : 9*(m:ℤ)-100*j < 1 := by exact_mod_cast high'
  have pair := repeatedPair m j (by omega) (by omega)
  have div := decimalPrefix_succ_div z (n+1)
  change m / 10 = decimalPrefix z (n+1) at div
  simpa only [decimalDigit,←div] using pair

/-- Each outside digit affects three triples, and each unequal pair whose
ends belong to the residue class affects two triples. -/
theorem changes_le_coloured {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (r N : ℕ) (rel : 27*z=9*x-r) (A : ℕ → Prop) [DecidablePred A]
    (hom : ∀ d, A d → d % 3 = r % 3) :
    ((range N).filter (fun n => decimalDigit z n ≠ decimalDigit z (n+1))).card ≤
    3*((range (N+2)).filter (fun n => ¬ A (decimalDigit x n))).card +
    2*((range (N+1)).filter (fun n => A (decimalDigit x n) ∧
       A (decimalDigit x (n+1)) ∧ decimalDigit x n ≠ decimalDigit x (n+1))).card := by
  classical
  let B := (range (N+2)).filter (fun n => ¬ A (decimalDigit x n))
  let C := (range (N+1)).filter (fun n => A (decimalDigit x n) ∧
    A (decimalDigit x (n+1)) ∧ decimalDigit x n ≠ decimalDigit x (n+1))
  let V := (range N).filter (fun n => decimalDigit z n ≠ decimalDigit z (n+1))
  have cover : V ⊆ (((B ∪ B.image (fun n => n-1)) ∪ B.image (fun n => n-2)) ∪ C) ∪
      C.image (fun n => n-1) := by
    intro n hn
    obtain ⟨hn,diff⟩ := mem_filter.mp hn
    have hN := mem_range.mp hn
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨hB,hB1⟩,hB2⟩,hC⟩,hC1⟩ := hnot
    have h₀ : A (decimalDigit x n) := by
      by_contra h
      exact hB (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
    have h₁ : A (decimalDigit x (n+1)) := by
      by_contra h
      exact hB1 (mem_image.mpr ⟨n+1,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩,by omega⟩)
    have h₂ : A (decimalDigit x (n+2)) := by
      by_contra h
      exact hB2 (mem_image.mpr ⟨n+2,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩,by omega⟩)
    have e₁ : decimalDigit x n = decimalDigit x (n+1) := by
      by_contra h
      exact hC (mem_filter.mpr ⟨mem_range.mpr (by omega),h₀,h₁,h⟩)
    have e₂ : decimalDigit x (n+1) = decimalDigit x (n+2) := by
      by_contra h
      exact hC1 (mem_image.mpr ⟨n+1,mem_filter.mpr ⟨mem_range.mpr (by omega),h₁,h₂,h⟩,by omega⟩)
    exact diff (three_copies_force_equal hx hz r n _ rel (hom _ h₀) rfl e₁.symm (e₁.trans e₂).symm)
  have count := card_le_card cover
  have c₁ := card_union_le B (B.image (fun n => n-1))
  have c₂ := card_union_le (B ∪ B.image (fun n => n-1)) (B.image (fun n => n-2))
  have c₃ := card_union_le ((B ∪ B.image (fun n => n-1)) ∪ B.image (fun n => n-2)) C
  have c₄ := card_union_le (((B ∪ B.image (fun n => n-1)) ∪ B.image (fun n => n-2)) ∪ C)
    (C.image (fun n => n-1))
  have d₁ : (B.image (fun n => n-1)).card ≤ B.card := card_image_le
  have d₂ : (B.image (fun n => n-2)).card ≤ B.card := card_image_le
  have d₃ : (C.image (fun n => n-1)).card ≤ C.card := card_image_le
  change V.card ≤ 3*B.card + 2*C.card
  omega

/-- A reverse crossing must be balanced by a forward crossing or an
interruption of the two-symbol alphabet. -/
theorem reverse_count (s : ℕ → ℕ) (a b N : ℕ) :
    ((range N).filter (fun n => s n=b ∧ s (n+1)=a)).card ≤
    ((range N).filter (fun n => s n=a ∧ s (n+1)=b)).card +
    ((range N).filter (fun n => ¬ (s n=a ∨ s n=b))).card + 1 := by
  classical
  have strong (k : ℕ) :
      (((range k).filter (fun n => s n=b ∧ s (n+1)=a)).card + if s k=b then 1 else 0) ≤
      (((range k).filter (fun n => s n=a ∧ s (n+1)=b)).card +
        ((range k).filter (fun n => ¬ (s n=a ∨ s n=b))).card +
        if s 0=b then 1 else 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [card_filter, sum_range_succ] at *
      split_ifs at * <;> omega
  have H := strong N
  split_ifs at H <;> omega

/-- A fixed oriented two-letter word and the digits outside its two
letters account for all changes of the affine image, with two lookahead digits. -/
theorem changes_le_oriented {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (r N a b : ℕ) (rel : 27*z=9*x-r) (ha : a%3=r%3) (hb : b%3=r%3) :
    ((range N).filter (fun n => decimalDigit z n ≠ decimalDigit z (n+1))).card ≤
    5*((range (N+2)).filter (fun n => ¬ (decimalDigit x n=a ∨ decimalDigit x n=b))).card +
    4*((range (N+1)).filter (fun n => decimalDigit x n=a ∧ decimalDigit x (n+1)=b)).card + 2 := by
  classical
  let s := decimalDigit x
  let P := (range (N+1)).filter (fun n => s n=a ∧ s (n+1)=b)
  let Q := (range (N+1)).filter (fun n => s n=b ∧ s (n+1)=a)
  let U (k : ℕ) := (range k).filter (fun n => ¬ (s n=a ∨ s n=b))
  let C := (range (N+1)).filter (fun n => (s n=a ∨ s n=b) ∧ (s (n+1)=a ∨ s (n+1)=b) ∧ s n≠s (n+1))
  have base := changes_le_coloured hx hz r N rel (fun d => d=a ∨ d=b)
    (by rintro d (rfl|rfl) <;> assumption)
  have cover : C ⊆ P ∪ Q := by
    intro n hn
    obtain ⟨inR,ha',hb',diff⟩ := mem_filter.mp hn
    simp only [P,Q,mem_union,mem_filter]
    rcases ha' with h|h <;> rcases hb' with g|g
    · exact False.elim (diff (h.trans g.symm))
    · exact Or.inl ⟨inR,h,g⟩
    · exact Or.inr ⟨inR,h,g⟩
    · exact False.elim (diff (h.trans g.symm))
  have cc := (card_le_card cover).trans (card_union_le _ _)
  have qq := reverse_count s a b (N+1)
  have growth : (U (N+1)).card ≤ (U (N+2)).card := by
    apply card_le_card
    intro n hn
    obtain ⟨hr,hp⟩ := mem_filter.mp hn
    have := mem_range.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  change _ ≤ 3*(U (N+2)).card + 2*C.card at base
  change Q.card ≤ P.card+(U (N+1)).card+1 at qq
  change _ ≤ 5*(U (N+2)).card + 4*P.card + 2
  omega

/-- The quadratic identity and the three divisibility inputs of
Kaneko's digit-change theorem at u = 243. -/
theorem sqrtTwo_kaneko_inputs (r : ℕ) (hr : r=1 ∨ r=2) :
    let z := (Real.sqrt 2 - (r:ℝ)/9)/3
    729*z^2 + 54*r*z + ((r:ℝ)^2-162) = 0 ∧ Nat.Coprime 10 243 ∧
    (243:ℤ) ∣ 729 ∧ (243:ℤ) ∣ (9*54*r) ∧ ¬ (243:ℤ) ∣ (81*((r:ℤ)^2-162)) := by
  have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rcases hr with rfl|rfl <;> dsimp <;> constructor
  · norm_num
    nlinarith
  · decide
  · norm_num
    nlinarith
  · decide

/-- A fully instantiated finite inequality for the decimal word 17 of sqrt(2). -/
theorem sqrtTwo_seventeen (N : ℕ) :
    let x := Real.sqrt 2
    let z := (x-1/9)/3
    ((range N).filter (fun n => decimalDigit z n ≠ decimalDigit z (n+1))).card ≤
    5*((range (N+2)).filter (fun n => ¬ (decimalDigit x n=1 ∨ decimalDigit x n=7))).card +
    4*((range (N+1)).filter (fun n => decimalDigit x n=1 ∧ decimalDigit x (n+1)=7)).card + 2 := by
  dsimp
  have hx := Real.sqrt_nonneg (2:ℝ)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  apply changes_le_oriented hx (by nlinarith) 1 N 1 7
  · norm_num
    ring
  · decide
  · decide

private def repunit : ℕ → ℕ
  | 0 => 0
  | n+1 => 10*repunit n+1

private theorem repunit_eq (n : ℕ) : (10:ℝ)^n = 9*repunit n+1 := by
  induction n with
  | zero => norm_num [repunit]
  | succ n ih => rw [pow_succ,ih,repunit]; push_cast; ring

private noncomputable def carry (x z : ℝ) (n : ℕ) : ℤ :=
  decimalPrefix x n - 3*(decimalPrefix z n:ℤ) - repunit n

private theorem carry_bounds {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (rel : x=3*z+1/9) (n : ℕ) : 0 ≤ carry x z n ∧ carry x z n < 4 := by
  have ex : (10:ℝ)^n*x = 3*((10:ℝ)^n*z)+repunit n+1/9 := by
    rw [rel,mul_add]
    linear_combination (1/9:ℝ) * repunit_eq n
  have bounds (w : ℝ) (hw : 0 ≤ w) :
      (decimalPrefix w n:ℝ) ≤ (10:ℝ)^n*w ∧ (10:ℝ)^n*w < (decimalPrefix w n:ℝ)+1 :=
    ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  obtain ⟨xl,xu⟩ := bounds x hx
  obtain ⟨zl,zu⟩ := bounds z hz
  have lo : (-1:ℝ) < (decimalPrefix x n:ℝ)-3*(decimalPrefix z n:ℝ)-repunit n := by linarith
  have hi : (decimalPrefix x n:ℝ)-3*(decimalPrefix z n:ℝ)-repunit n < 4 := by linarith
  have lo' : (-1:ℤ) < carry x z n := by unfold carry; exact_mod_cast lo
  have hi' : carry x z n < 4 := by unfold carry; exact_mod_cast hi
  omega

private theorem carry_step (x z : ℝ) (n : ℕ) :
    10*carry x z n + decimalDigit x n = 3*(decimalDigit z n:ℤ)+1+carry x z (n+1) := by
  simp only [carry,repunit,prefixStep x n,prefixStep z n]
  push_cast
  ring

private abbrev DigitState := Fin 10 × Fin 4

private def sourceDigit (v : DigitState) := (3*v.1.val+1+v.2.val)%10
private def leftCarry (v : DigitState) := (3*v.1.val+1+v.2.val)/10

private def potential (v : DigitState) : ℕ :=
  match v.1.val, v.2.val with
  | 0,0 | 1,3 | 3,1 | 6,2 => 2
  | 2,0 | 5,1 | 8,2 => 1
  | 9,3 => 3
  | _,_ => 0

private theorem potential_le : ∀ v : DigitState, potential v ≤ 3 := by decide

set_option maxRecDepth 8192 in
private theorem potential_step : ∀ u v : DigitState, u.2.val = leftCarry v →
    (if u.1 ≠ v.1 then 1 else 0) + potential u ≤
    3*(if ¬(sourceDigit v=1 ∨ sourceDigit v=7) then 1 else 0) +
    2*(if sourceDigit u=1 ∧ sourceDigit v=7 then 1 else 0) + potential v := by decide

/-- A carry certificate for the actual bounded-observer transformation,
including the finite endpoint cost of at most three. -/
theorem seventeen_carry_bound {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (rel : x=3*z+1/9) (N : ℕ) :
    ((range N).filter (fun n => decimalDigit z n ≠ decimalDigit z (n+1))).card ≤
    3*((range N).filter (fun n => ¬(decimalDigit x (n+1)=1 ∨ decimalDigit x (n+1)=7))).card +
    2*((range N).filter (fun n => decimalDigit x n=1 ∧ decimalDigit x (n+1)=7)).card + 3 := by
  classical
  let C (n : ℕ) : Fin 4 := ⟨(carry x z n).toNat,by
    have hb := carry_bounds hx hz rel n; omega⟩
  let S (n : ℕ) : DigitState :=
    (⟨decimalDigit z n,Nat.mod_lt _ (by decide)⟩,C (n+1))
  have repr (n : ℕ) : 10*(C n).val + decimalDigit x n =
      3*(S n).1.val + 1 + (S n).2.val := by
    have h := carry_step x z n
    have h₀ := carry_bounds hx hz rel n
    have h₁ := carry_bounds hx hz rel (n+1)
    dsimp [C,S]
    omega
  have digit (n : ℕ) : sourceDigit (S n)=decimalDigit x n := by
    unfold sourceDigit
    rw [←repr n]
    have hlt : decimalDigit x n<10 := Nat.mod_lt _ (by decide)
    omega
  have compat (n : ℕ) : (S n).2.val=leftCarry (S (n+1)) := by
    unfold leftCarry
    rw [←repr (n+1)]
    have hlt : decimalDigit x (n+1)<10 := Nat.mod_lt _ (by decide)
    change (C (n+1)).val = _
    omega
  have strong (k : ℕ) :
      ((range k).filter (fun n => decimalDigit z n ≠ decimalDigit z (n+1))).card + potential (S 0) ≤
      3*((range k).filter (fun n => ¬(decimalDigit x (n+1)=1 ∨ decimalDigit x (n+1)=7))).card +
      2*((range k).filter (fun n => decimalDigit x n=1 ∧ decimalDigit x (n+1)=7)).card +
      potential (S k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := potential_step (S k) (S (k+1)) (compat k)
      rw [digit k,digit (k+1)] at h
      have eqv : ((S k).1 ≠ (S (k+1)).1) ↔ decimalDigit z k ≠ decimalDigit z (k+1) := by
        simp [S,Fin.ext_iff]
      simp only [eqv] at h
      simp only [card_filter,sum_range_succ] at *
      omega
  have bound := strong N
  have endBound := potential_le (S N)
  omega

end DecimalBlocks.WeakDigitDynamics
