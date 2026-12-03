import DecimalBlocks.WindowArithmetic
import DecimalBlocks.FiniteGraph
import DecimalBlocks.AperiodicReal
import DecimalBlocks.Complement

namespace DecimalBlocks.WindowArithmetic

/-- A finite list of possible windows and a ranking of its strongly connected
components suffice to certify an upper bound for the real-digit problem. -/
theorem upper_of_windows (d M : ℕ) (windows : Array ℕ) (rank : Fin windows.size → ℕ)
    (enters : ∀ w : ℕ → ℕ, (∀ n, w n < 10000) →
      (∀ n, w n % 1000 = w (n+1)/10) →
      (∀ n m, 1 ≤ m → m ≤ M → ¬ Forces d (w n) m) →
      ∀ n, w (n+3) ∈ windows)
    (ordered : ∀ i j : Fin windows.size,
      windows[i]%1000 = windows[j]/10 → rank i ≤ rank j)
    (unique : ∀ i j k : Fin windows.size, windows[i]%1000 = windows[j]/10 →
      windows[i]%1000 = windows[k]/10 → rank j ≤ rank i → rank k ≤ rank i → j=k) :
    UniformBlockBound 10 1 (d : ℤ) M := by
  classical
  apply (uniformBlockBound_iff_unitInterval 10 1 (d : ℤ) M).mpr
  intro x hx _ irr
  have hx0 := le_of_lt hx
  by_contra bad
  have stops (i : Fin M) : ∃ t, ∀ n ≥ t, decimalDigit (((i.val+1 : ℕ) : ℝ)*x) n ≠ d := by
    by_contra! h
    apply bad
    refine ⟨i.val+1,by omega,by omega,?_⟩
    intro N
    obtain ⟨n,hn,hd⟩ := h N
    refine ⟨n,hn,?_⟩
    rw [radixBlock_eq_prefix_mod 10 n 1 (by decide) _ (mul_nonneg (Nat.cast_nonneg _) hx0)]
    simpa [decimalDigit, decimalPrefix] using congrArg (fun z : ℕ => (z : ℤ)) hd
  choose cut missed using stops
  let N := Finset.univ.sup cut
  let w := fun n => decimalWindow x (N+n)
  have bound (n : ℕ) : w n < 10000 := Nat.mod_lt _ (by decide)
  have overlap (n : ℕ) : w n % 1000 = w (n+1) / 10 := decimalWindow_overlap x (N+n)
  have avoid (n m : ℕ) (hm : 1 ≤ m) (hM : m ≤ M) : ¬ Forces d (w n) m := by
    intro h
    let i : Fin M := ⟨m-1, by omega⟩
    have hc : cut i ≤ N := Finset.le_sup (f:=cut) (Finset.mem_univ i)
    have nohit := missed i (N+n) (by omega)
    rw [show i.val+1=m by dsimp [i]; omega] at nohit
    exact nohit (decimalWindow_forces_digit x hx0 (N+n) m d hm h.1 h.2)
  have location (n : ℕ) : ∃ i : Fin windows.size, windows[i] = w (n+3) := by
    obtain ⟨i,hi,he⟩ := Array.getElem_of_mem (enters w bound overlap avoid n)
    exact ⟨⟨i,hi⟩,he⟩
  choose state hs using location
  let edge := fun (i : Fin windows.size) (_ : Unit) (j : Fin windows.size) =>
    windows[i]%1000 = windows[j]/10
  have path (n : ℕ) : edge (state n) () (state (n+1)) := by
    change windows[state n]%1000 = windows[state (n+1)]/10
    rw [hs,hs]
    exact overlap (n+3)
  obtain ⟨K,p,hp,period⟩ := eventuallyPeriodicOfReturnCertificate edge
    (fun i j => rank i ≤ rank j) (fun _ => le_rfl)
    (fun h e => le_trans h (ordered _ _ e))
    (fun e f hu hv => ⟨unique _ _ _ e f hu hv,Subsingleton.elim _ _⟩)
    state (fun _ => ()) path
  apply not_irrational_of_eventuallyPeriodic_decimalDigit hx0 _ irr
  refine ⟨N+K+6,p,hp,?_⟩
  intro n hn
  let j := n-(N+6)
  have hj : K ≤ j := by dsimp [j]; omega
  have he := congrArg (fun (i : Fin windows.size) => windows[i]) (period j hj).1
  change windows[state (j+p)] = windows[state j] at he
  rw [hs,hs] at he
  change decimalWindow x (N+(j+p+3)) = decimalWindow x (N+(j+3)) at he
  rw [show n+p = N+(j+p+3)+3 by dsimp [j]; omega, decimalDigit_window_last,
      show n = N+(j+3)+3 by dsimp [j]; omega, decimalDigit_window_last, he]

end DecimalBlocks.WindowArithmetic
