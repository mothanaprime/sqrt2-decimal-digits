import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowUncoloredSources

open Finset

/-- Deleting vertices of small positive degree costs at most the threshold
times the number of vertices, including for an arbitrary incidence relation. -/
theorem peel_incidence {V E : Type*} [DecidableEq V] (I : V → E → Prop)
    [∀ v, DecidablePred (I v)] (F : ℕ) (vertices : Finset V) (edges : Finset E) :
    ∃ core ⊆ edges, edges.card ≤ core.card + F * vertices.card ∧
      ∀ v ∈ vertices, (core.filter (I v)).card = 0 ∨ F ≤ (core.filter (I v)).card := by
  classical
  induction vertices using Finset.strongInductionOn generalizing edges with
  | _ vertices ih =>
    by_cases good : ∀ v ∈ vertices,
        (edges.filter (I v)).card = 0 ∨ F ≤ (edges.filter (I v)).card
    · exact ⟨edges, Subset.rfl, by omega, good⟩
    push_neg at good
    obtain ⟨v, hv, _, low⟩ := good
    let rest := edges.filter (fun e => ¬I v e)
    obtain ⟨core, hcore, size, hdeg⟩ := ih (vertices.erase v) (erase_ssubset hv) rest
    refine ⟨core, hcore.trans (filter_subset ..), ?_, ?_⟩
    · have part := filter_card_add_filter_neg_card_eq_card (s := edges) (I v)
      have count := card_erase_add_one hv
      change edges.card ≤ core.card + F * vertices.card
      rw [← count, Nat.mul_add, Nat.mul_one]
      change (edges.filter (fun e => ¬I v e)).card ≤ _ at size
      omega
    · intro w hw
      by_cases h : w = v
      · subst w
        left
        apply card_eq_zero.mpr
        apply Finset.eq_empty_of_forall_not_mem
        intro e he
        obtain ⟨h1, h2⟩ := mem_filter.mp he
        exact (mem_filter.mp (hcore h1)).2 h2
      · exact hdeg w (mem_erase.mpr ⟨h, hw⟩)

/-- The integer defect has the same value in every edge of a cell once
its interval has diameter smaller than one grid period. -/
theorem defect_unique {M a b : ℤ} (hM : 0 < M) (cong : M ∣ a-b)
    (small : |a-b| < M) : a = b := by
  by_contra ne
  have nz : 0 < (a-b).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)
  have le := Nat.le_of_dvd nz (Int.natAbs_dvd_natAbs.mpr cong)
  have hz : (M.natAbs : ℤ) ≤ ((a-b).natAbs : ℤ) := by exact_mod_cast le
  simp only [Int.natCast_natAbs, abs_of_pos hM] at hz
  omega

/-- Common endpoint words and a common defect force identical trailing
numerator digits. The grid period occurs on both sides and cancels. -/
theorem numerator_congruence {M T a b p p' : ℤ} (hM : M ≠ 0)
    (profiles : M*T ∣ a-b) (defect : a-M*p = b-M*p') : T ∣ p-p' := by
  obtain ⟨z, hz⟩ := profiles
  refine ⟨z, ?_⟩
  apply mul_left_cancel₀ hM
  linear_combination hz - defect

/-- Fractional cell coordinates in [0,1) leave a diameter of two grid units
for all signed errors having the same defect. -/
theorem signed_error_diameter {M x y h l r l' r' : ℝ}
    (hm : 0 < M) (ex : M*x=h+l-r) (ey : M*y=h+l'-r')
    (hl : 0 ≤ l) (hL : l < 1) (hr : 0 ≤ r) (hR : r < 1)
    (hl' : 0 ≤ l') (hL' : l' < 1) (hr' : 0 ≤ r') (hR' : r' < 1) :
    |x-y| < 2/M := by
  apply (lt_div_iff₀ hm).2
  rw [mul_comm, ← abs_of_pos hm, ← abs_mul, mul_sub]
  rw [ex, ey]
  apply abs_lt.mpr
  constructor <;> linarith

/-- Reduction of the signed quadratic norms retains the common residue. -/
theorem norm_congruence {T p p' Q Q' : ℤ} (hp : T ∣ p-p')
    (hq : T ∣ Q) (hq' : T ∣ Q') : T ∣ (p^2-2*Q^2)-(p'^2-2*Q'^2) := by
  obtain ⟨m, hm⟩ := hp
  obtain ⟨a, rfl⟩ := hq
  obtain ⟨b, rfl⟩ := hq'
  refine ⟨m*(p+p')-2*T*(a^2-b^2), ?_⟩
  linear_combination (p+p')*hm

/-- The identity used to convert the diameter of errors to a diameter of
leading norm mantissas, with the actual lag correction kept explicit. -/
theorem norm_mantissa {a B z e : ℝ} (root : a^2=2) (pos : B≠0) :
    ((a*(B*(1-z))+e)^2-2*(B*(1-z))^2)/B =
      2*a*(1-z)*e+e^2/B := by
  field_simp
  linear_combination B^2*(1-z)^2*root

end DecimalBlocks.PrimeWindowUncoloredSources
