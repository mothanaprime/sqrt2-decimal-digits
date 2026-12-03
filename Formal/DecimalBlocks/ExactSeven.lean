import DecimalBlocks.AperiodicReal
import DecimalBlocks.Complement
import DecimalBlocks.SevenWindows
import DecimalBlocks.LowerReal

namespace DecimalBlocks

private theorem infinitely_many_sevens_in_family (x : ℝ) (hx : 0 ≤ x) (irr : Irrational x) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 35 ∧
      ∀ N : ℕ, ∃ n ≥ N, decimalDigit ((m : ℝ) * x) n = 7 := by
  classical
  by_contra! bad
  have cutoff (i : Fin 35) := bad (i.val+1) (by omega) (by omega)
  choose cut missed using cutoff
  let N := Finset.univ.sup cut
  let w := fun n => decimalWindow x (N+n)
  have bound (n : ℕ) : w n < 10000 := Nat.mod_lt _ (by decide)
  have overlap (n : ℕ) : w n % 1000 = w (n+1) / 10 :=
    decimalWindow_overlap x (N+n)
  have avoid (n m : ℕ) (hm : 1 ≤ m) (hM : m ≤ 35) : ¬Seven.Forces (w n) m := by
    intro h
    let i : Fin 35 := ⟨m-1, by omega⟩
    have hi : i.val+1=m := by dsimp [i]; omega
    have hcut : cut i ≤ N := Finset.le_sup (f := cut) (Finset.mem_univ i)
    have nohit := missed i (N+n) (by omega)
    rw [hi] at nohit
    exact nohit (decimalWindow_forces x hx (N+n) m hm h.1 h.2)
  obtain ⟨t, ht⟩ := Seven.constant_of_avoiding w bound overlap avoid
  apply not_irrational_of_eventuallyConstant_decimalDigit hx _ irr
  refine ⟨N+t+3, w t % 10, ?_⟩
  intro n hn
  let j := n-(N+t+3)
  have e : n = (N+(t+j))+3 := by dsimp [j]; omega
  rw [e, decimalDigit_window_last]
  exact congrArg (· % 10) (ht j)

private theorem radixBlock_seven_digit (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    radixBlock 10 n 1 x = (decimalDigit x n : ℤ) := by
  simpa [decimalDigit, decimalPrefix] using radixBlock_eq_prefix_mod 10 n 1 (by decide) x hx

/-- Characterization of every universal multiplier bound for the actual real-digit problem. -/
theorem seven_bound_iff (M : ℕ) : UniformBlockBound 10 1 7 M ↔ 35 ≤ M := by
  constructor
  · intro h
    obtain ⟨x, hx, hirr, misses⟩ := LowerReal.exists_irrational_lower_witness
    obtain ⟨m, hm, hb, hits⟩ := h x hirr
    obtain ⟨n, _, hd⟩ := hits 0
    rw [radixBlock_seven_digit _ (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hx))] at hd
    by_contra! hM
    exact misses m (by omega) n (by exact_mod_cast hd)
  · intro h
    apply (uniformBlockBound_iff_unitInterval 10 1 7 M).mpr
    intro x hx _ irr
    obtain ⟨m, hm, hb, hits⟩ := infinitely_many_sevens_in_family x (le_of_lt hx) irr
    refine ⟨m,hm,by omega,?_⟩
    intro N
    obtain ⟨n,hn,hd⟩ := hits N
    refine ⟨n,hn,?_⟩
    rw [radixBlock_seven_digit _ (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hx)),hd]
    rfl

/-- The same exact characterization for the complementary digit two. -/
theorem two_bound_iff (M : ℕ) : UniformBlockBound 10 1 2 M ↔ 35 ≤ M := by
  have h := uniformBlockBound_complement_iff (b:=10) (by decide) 1 M 7
  exact (show UniformBlockBound 10 1 7 M ↔ UniformBlockBound 10 1 2 M from h).symm.trans (seven_bound_iff M)

end DecimalBlocks
