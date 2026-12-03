import DecimalBlocks.ExceptionalWindows

namespace DecimalBlocks.TwoMarkers
open Finset

/-- A seven-free word whose double can also avoid seven.  A 3 or 8 followed
by a digit at least 5 contributes a 7 to the double. -/
def SafeWord {r : ℕ} (v : Fin r → Fin 10) : Prop :=
  (∀ i, v i ≠ 7) ∧ ∀ (j : ℕ) (h : j+1<r),
    (v ⟨j,by omega⟩ = 3 ∨ v ⟨j,by omega⟩ = 8) → (v ⟨j+1,h⟩).val < 5

noncomputable def safeWords (r : ℕ) : Finset (Fin r → Fin 10) := by
  classical
  exact univ.filter SafeWord

@[simp] theorem mem_safeWords {r : ℕ} {v : Fin r → Fin 10} :
    v ∈ safeWords r ↔ SafeWord v := by
  classical
  simp [safeWords]


private def special (d : Fin 10) : Bool := decide (d=3 ∨ d=8)

private def Allowed (flag : Bool) (d : Fin 10) : Prop :=
  d≠7 ∧ (flag=true → d.val<5)

private def Legal (flag : Bool) {r : ℕ} (v : Fin r → Fin 10) : Prop :=
  SafeWord v ∧ ∀ i : Fin r, i.val=0 → flag=true → (v i).val<5

private theorem cons_legal {n : ℕ} (c : Bool) (d : Fin 10) (u : Fin n → Fin 10) :
    Legal c (Fin.cons d u) ↔ Allowed c d ∧ Legal (special d) u := by
  constructor
  · rintro ⟨⟨digits,pairs⟩,start⟩
    refine ⟨⟨by simpa using digits 0, fun h => by simpa using start 0 rfl h⟩,⟨?_,?_⟩,?_⟩
    · intro i
      simpa using digits i.succ
    · intro j hj
      simpa [Fin.cons] using pairs (j+1) (by omega)
    · intro i hz hs
      have sp : d=3 ∨ d=8 := of_decide_eq_true hs
      have edge := pairs 0 (by have := i.isLt; omega)
      have bound : (u ⟨0,by have := i.isLt; omega⟩).val<5 := by simpa [Fin.cons,sp] using edge
      simpa [show i=⟨0,by have := i.isLt; omega⟩ by apply Fin.ext; exact hz] using bound
  · rintro ⟨⟨hd,first⟩,⟨digits,pairs⟩,start⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hd
      · simpa using digits j
    · intro j hj
      cases j with
      | zero =>
        intro h
        have sp : d=3 ∨ d=8 := by simpa [Fin.cons] using h
        simpa [Fin.cons] using start ⟨0,by omega⟩ rfl (decide_eq_true sp)
      | succ j =>
        simpa [Fin.cons] using pairs j (by omega)
    · intro i hi hc
      have zi : i=0 := Fin.ext hi
      simpa [zi] using first hc

private noncomputable def states (n : ℕ) (flag : Bool) : Finset (Fin n → Fin 10) := by
  classical
  exact univ.filter (Legal flag)

private instance (c : Bool) (d : Fin 10) : Decidable (Allowed c d) :=
  inferInstanceAs (Decidable (d≠7 ∧ (c=true → d.val<5)))

private theorem count_step (n : ℕ) (flag : Bool) :
    (states (n+1) flag).card =
      ∑ d : Fin 10, if Allowed flag d then (states n (special d)).card else 0 := by
  classical
  let slice (d : Fin 10) := (states (n+1) flag).filter (fun v => v 0=d)
  have eq (d : Fin 10) : slice d =
      if Allowed flag d then (states n (special d)).image (Fin.cons d) else ∅ := by
    ext v
    by_cases ok : Allowed flag d
    · simp only [if_pos ok,slice,states,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · rintro ⟨lv,h⟩
        refine ⟨Fin.tail v,?_,by rw [←h,Fin.cons_self_tail]⟩
        apply ((cons_legal flag d _).mp _).2
        rwa [←h,Fin.cons_self_tail]
      · rintro ⟨u,hu,rfl⟩
        exact ⟨(cons_legal _ _ _).mpr ⟨ok,hu⟩,Fin.cons_zero _ _⟩
    · simp only [if_neg ok,slice,states,mem_filter,mem_univ,true_and,not_mem_empty,iff_false]
      rintro ⟨h,z⟩
      apply ok
      apply ((cons_legal flag d (Fin.tail v)).mp _).1
      rwa [←z,Fin.cons_self_tail]
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun v : Fin (n+1) → Fin 10 => v 0)
      (t:=univ) (s:=states _ _) (by intro v hv; exact mem_univ _)]
  apply sum_congr rfl
  intro d _
  change (slice d).card=_
  rw [eq d]
  split_ifs
  · apply card_image_of_injective
    intro u v h
    simpa only [Fin.tail_cons] using congrArg Fin.tail h
  · rfl

private theorem count_false (n : ℕ) : (states (n+1) false).card =
    7*(states n false).card+2*(states n true).card := by
  rw [count_step]
  simp [Fin.sum_univ_succ,Allowed,special,Fin.val_succ]
  omega

private theorem count_true (n : ℕ) : (states (n+1) true).card =
    4*(states n false).card+(states n true).card := by
  rw [count_step]
  simp [Fin.sum_univ_succ,Allowed,special,Fin.val_succ]
  omega

private theorem states_false (r : ℕ) : states r false = safeWords r := by
  classical
  ext v
  simp [states,Legal]

theorem safeWords_card_recurrence (r : ℕ) : (safeWords (r+2)).card =
    8*(safeWords (r+1)).card+(safeWords r).card := by
  simp only [←states_false]
  rw [count_false (r+1),count_true r,count_false r]
  ring

private theorem empty_state (c : Bool) : (states 0 c).card=1 := by
  classical
  have all : states 0 c=univ := by
    ext v
    simp [states,Legal,SafeWord]
  simp [all,Fintype.card_fun]

@[simp] theorem safeWords_card_zero : (safeWords 0).card=1 := by
  rw [←states_false,empty_state]

@[simp] theorem safeWords_card_one : (safeWords 1).card=9 := by
  simp [←states_false,count_false,empty_state]

private theorem card_growth (n : ℕ) :
    (safeWords n).card ≤ (safeWords (n+1)).card ∧
    (safeWords (n+1)).card ≤ 9*(safeWords n).card := by
  induction n with
  | zero => simp
  | succ n h =>
    change (safeWords (n+1)).card ≤ (safeWords (n+2)).card ∧ (safeWords (n+2)).card ≤ _
    rw [safeWords_card_recurrence n]
    omega

theorem safeWords_card (r : ℕ) :
    (safeWords r).card ≤ 9^(r%2)*73^(r/2) := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more r h _ =>
    have eq := safeWords_card_recurrence r
    have bound := (card_growth r).2
    have pair : (safeWords (r+2)).card ≤ 73*(safeWords r).card := by omega
    apply pair.trans
    rw [show (r+2)%2=r%2 by omega,show (r+2)/2=r/2+1 by omega,pow_succ]
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left 73 h

/-- The Perron root of the two-state transition matrix is 4+sqrt(17). -/
theorem safeWords_card_spectral (r : ℕ) :
    ((safeWords r).card:ℝ) ≤ 2*(4+Real.sqrt 17)^r := by
  let L : ℝ := 4+Real.sqrt 17
  have Lsq : L^2=8*L+1 := by dsimp [L]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤17)]
  change _ ≤ 2*L^r
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [safeWords_card_one,pow_one]
    dsimp [L]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤17),Real.sqrt_nonneg (17:ℝ)]
  | more r h h' =>
    rw [safeWords_card_recurrence,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_add,Lsq]
    rw [pow_succ] at h'
    linarith only [h,h']

theorem safeWords_ratio_zero :
    Filter.Tendsto (fun r : ℕ => ((safeWords r).card:ℝ)/9^r)
      Filter.atTop (nhds 0) := by
  let L : ℝ := 4+Real.sqrt 17
  have small : L/9<1 := by
    dsimp [L]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤17)]
  have pos : 0≤L/9 := by dsimp [L]; positivity
  apply squeeze_zero (fun _ => by positivity)
      (g:=fun r : ℕ => 2*(L/9)^r)
  · intro r
    rw [div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (safeWords_card_spectral r) (by positivity)
  · simpa using Filter.Tendsto.const_mul 2 (tendsto_pow_atTop_nhds_zero_of_lt_one pos small)

end DecimalBlocks.TwoMarkers
