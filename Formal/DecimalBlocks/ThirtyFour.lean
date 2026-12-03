import DecimalBlocks.ThirtyFourWindows
import DecimalBlocks.AperiodicReal
import DecimalBlocks.Complement
import Mathlib.Data.Real.Sqrt

namespace DecimalBlocks.ThirtyFour

open WindowArithmetic

/-- Beginning at some index, all digits are zero or two and two is always
followed by zero. Decimal digit positions are indexed from zero. -/
def IsolatedTwoTail (x : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, (decimalDigit x n = 0 ∨ decimalDigit x n = 2) ∧
    (decimalDigit x n = 2 → decimalDigit x (n+1) = 0)

private theorem seven_iff_digit (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    radixBlock 10 n 1 x = 7 ↔ decimalDigit x n = 7 := by
  rw [radixBlock_eq_prefix_mod 10 n 1 (by decide) x hx]
  change (decimalDigit x n : ℤ) = 7 ↔ decimalDigit x n = 7
  exact_mod_cast Iff.rfl

private theorem window_neighbors {u v : ℕ} (_hu : inside safeWindows u=true)
    (hv : inside safeWindows v=true) (adj : u%1000 = v/10) :
    (u%10 = 0 ∨ u%10 = 2) ∧ (u%10=2 → v%10=0) := by
  simp [inside,safeWindows] at hv
  omega

theorem isolated_of_no_seven (x : ℝ) (hx : 0 ≤ x) (irr : Irrational x)
    (bad : ¬HasBlockMultiplier 10 1 34 7 x) : IsolatedTwoTail x := by
  classical
  have stop (i : Fin 34) :
      ∃ t, ∀ n ≥ t, decimalDigit (((i.val+1 : ℕ):ℝ)*x) n ≠ 7 := by
    by_contra! h
    apply bad
    refine ⟨i.val+1,by omega,by omega,fun N => ?_⟩
    obtain ⟨n,hn,hit⟩ := h N
    exact ⟨n,hn,(seven_iff_digit _ (mul_nonneg (Nat.cast_nonneg _) hx) n).mpr hit⟩
  choose cut missed using stop
  let N := Finset.univ.sup cut
  let w := fun n => decimalWindow x (N+n)
  have bound (n : ℕ) : w n < 10000 := Nat.mod_lt _ (by decide)
  have overlap (n : ℕ) : w n % 1000 = w (n+1) / 10 := decimalWindow_overlap x (N+n)
  have avoid (n m : ℕ) (hm : 1 ≤ m) (hM : m ≤ 34) : ¬Forces 7 (w n) m := by
    intro h
    let i : Fin 34 := ⟨m-1, by omega⟩
    have hi : i.val+1=m := by dsimp [i]; omega
    have hcut : cut i ≤ N := Finset.le_sup (f:=cut) (Finset.mem_univ i)
    have nohit := missed i (N+n) (by omega)
    rw [hi] at nohit
    exact nohit (decimalWindow_forces x hx (N+n) m hm h.1 h.2)
  rcases graph_dichotomy w bound overlap avoid with ⟨t, ht⟩ | legal
  · exfalso
    apply not_irrational_of_eventuallyConstant_decimalDigit hx _ irr
    refine ⟨N+t+3, w t % 10, ?_⟩
    intro n hn
    let j := n-(N+t+3)
    have e : n = (N+(t+j))+3 := by dsimp [j]; omega
    rw [e, decimalDigit_window_last]
    exact congrArg (· % 10) (ht j)
  · refine ⟨N+6,fun n hn => ?_⟩
    let j := n-(N+6)
    have h := window_neighbors (legal j) (legal (j+1)) (overlap (j+3))
    have ha : decimalDigit x n = w (j+3)%10 := by
      change decimalDigit x n = decimalWindow x (N+(j+3))%10
      rw [← decimalDigit_window_last]; congr 1; dsimp [j]; omega
    have hb : decimalDigit x (n+1) = w ((j+1)+3)%10 := by
      change decimalDigit x (n+1) = decimalWindow x (N+((j+1)+3))%10
      rw [← decimalDigit_window_last]; congr 1; dsimp [j]; omega
    simpa only [ha,hb] using h

private theorem window_of_isolated {x : ℝ} {N : ℕ}
    (s : ∀ n ≥ N, (decimalDigit x n = 0 ∨ decimalDigit x n = 2) ∧
      (decimalDigit x n = 2 → decimalDigit x (n+1) = 0))
    (n : ℕ) (hn : N ≤ n) : inside safeWindows (decimalWindow x n) = true := by
  have step (j : ℕ) : decimalPrefix x (j+1) = 10*decimalPrefix x j + decimalDigit x j := by
    have h := decimalPrefix_succ_div x j
    unfold decimalDigit
    omega
  obtain ⟨d0,e0⟩ := s n hn
  obtain ⟨d1,e1⟩ := s (n+1) (by omega)
  obtain ⟨d2,e2⟩ := s (n+2) (by omega)
  obtain ⟨d3,_⟩ := s (n+3) (by omega)
  have h0 := step n
  have h1 := step (n+1)
  have h2 := step (n+2)
  have h3 := step (n+3)
  change decimalPrefix x (n+2) = _ at h1
  change decimalPrefix x (n+3) = _ at h2
  change decimalPrefix x (n+4) = _ at h3
  change decimalDigit x (n+1)=2 → decimalDigit x (n+2)=0 at e1
  change decimalDigit x (n+2)=2 → decimalDigit x (n+3)=0 at e2
  have value : decimalPrefix x (n+4) = 10000*decimalPrefix x n +
      (1000*decimalDigit x n + 100*decimalDigit x (n+1) +
       10*decimalDigit x (n+2) + decimalDigit x (n+3)) := by omega
  have cap : 1000*decimalDigit x n + 100*decimalDigit x (n+1) +
      10*decimalDigit x (n+2) + decimalDigit x (n+3) < 10000 := by omega
  simp [inside,safeWindows,decimalWindow,value,Nat.mod_eq_of_lt cap]
  omega

private def words : List ℕ := [0,2,20,200,202,2000,2002,2020]

/-- Each of the eight legal four-digit windows determines the current digit
of every positive multiple <= 34; every such determined digit differs from seven. -/
private theorem never_seven {u m : ℕ} (hu : inside safeWindows u=true) (hm : m≤34) :
    m*u/1000 = (m*(u+1)-1)/1000 ∧ m*u/1000%10 ≠ 7 := by
  have checks : ∀ i : Fin 35, words.all (fun u =>
      decide (i.val*u/1000=(i.val*(u+1)-1)/1000 ∧ i.val*u/1000%10 ≠ 7)) = true := by
    decide +kernel
  have mem : u ∈ words := by
    simp [inside,safeWindows] at hu
    simp [words]
    omega
  have h := List.all_eq_true.mp (checks ⟨m,by omega⟩) u mem
  simpa only [decide_eq_true_eq] using h

theorem no_seven_of_isolated (x : ℝ) (hx : 0 ≤ x) (tail : IsolatedTwoTail x) :
    ¬HasBlockMultiplier 10 1 34 7 x := by
  obtain ⟨N, legal⟩ := tail
  rintro ⟨m,hm,hM,hits⟩
  obtain ⟨n,hn,hh⟩ := hits N
  have h := never_seven (window_of_isolated legal n hn) hM
  have d := decimalWindow_forces_digit x hx n m _ hm h.1 rfl
  exact h.2 (d.symm.trans ((seven_iff_digit _ (mul_nonneg (Nat.cast_nonneg _) hx) n).mp hh))

/-- Exact survivor classification for the first 34 multiples and the digit seven. -/
theorem no_multiplier_seven_iff (x : ℝ) (hx : 0 ≤ x) (irr : Irrational x) :
    ¬HasBlockMultiplier 10 1 34 7 x ↔ IsolatedTwoTail x :=
  ⟨isolated_of_no_seven x hx irr, no_seven_of_isolated x hx⟩

theorem sqrt_two_no_multiplier_seven_iff :
    ¬HasBlockMultiplier 10 1 34 7 (Real.sqrt 2) ↔ IsolatedTwoTail (Real.sqrt 2) :=
  no_multiplier_seven_iff _ (Real.sqrt_nonneg _) irrational_sqrt_two

end DecimalBlocks.ThirtyFour
