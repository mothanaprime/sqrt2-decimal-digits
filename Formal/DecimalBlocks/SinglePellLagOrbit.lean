import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic

namespace DecimalBlocks.SinglePellLagOrbit

open Set

/-- Closure of the forward decimal orbit on the circle. -/
def decimalOrbit (x : UnitAddCircle) : Set UnitAddCircle :=
  closure (range fun k : ℕ => ((10 : ℤ)^k) • x)

private theorem mulPow_mem {x y : UnitAddCircle} (hy : y ∈ decimalOrbit x) (k : ℕ) :
    ((10 : ℤ)^k) • y ∈ decimalOrbit x := by
  apply Set.MapsTo.closure _ (continuous_zsmul _) hy
  rintro _ ⟨j, rfl⟩
  exact ⟨k + j, by simp only [pow_add, mul_smul]⟩

/-- If the initial signed multiple lies in the orbit closure, the entire
orbit closure is forward invariant under multiplication by that integer. -/
theorem multiplier_invariant (x : UnitAddCircle) (c : ℤ)
    (hc : c • x ∈ decimalOrbit x) :
    MapsTo (fun y => c • y) (decimalOrbit x) (decimalOrbit x) := by
  apply Set.MapsTo.closure_left _ (continuous_zsmul _) isClosed_closure
  rintro _ ⟨j, rfl⟩
  simpa only [smul_comm c ((10 : ℤ)^j) x] using mulPow_mem hc j

/-- Exact metric version of an arbitrarily accurate fixed-lag hit. -/
theorem fixed_lag_iff_mem (x : UnitAddCircle) (d : ℕ) :
    (∀ ε : ℝ, 0 < ε → ∃ I : ℕ, ‖((10 : ℤ)^I + 10^d - 1) • x‖ < ε) ↔
      (1 - (10 : ℤ)^d) • x ∈ decimalOrbit x := by
  have metric (i : ℕ) :
      dist ((1-(10:ℤ)^d) • x) ((10:ℤ)^i • x) = ‖((10:ℤ)^i+10^d-1) • x‖ := by
    rw [dist_comm, dist_eq_norm, ← sub_smul]
    congr 2
    ring
  rw [decimalOrbit, Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨i, hi⟩ := h ε hε
    exact ⟨_, ⟨i,rfl⟩, (metric i).symm ▸ hi⟩
  · intro h ε hε
    obtain ⟨_, ⟨i,rfl⟩, hi⟩ := h ε hε
    exact ⟨i, (metric i) ▸ hi⟩

/-- All points of the positive two-generator semigroup belong to the
one-generator closure. Joint density is the external Furstenberg input. -/
theorem joint_orbit_mem (x : UnitAddCircle) (c : ℤ)
    (hc : c • x ∈ decimalOrbit x) (j k : ℕ) :
    (((10 : ℤ)^j) * (c^2)^k) • x ∈ decimalOrbit x := by
  rw [mul_smul, ← pow_mul]
  apply mulPow_mem _ j
  have all (e : ℕ) : c^e • x ∈ decimalOrbit x := by
    induction e with
    | zero => simpa using (subset_closure (mem_range_self 0) :
          (10:ℤ)^(0:ℕ) • x ∈ decimalOrbit x)
    | succ e ih =>
      simpa [pow_succ', mul_smul] using multiplier_invariant x c hc ih
  exact all _

theorem full_orbit_of_fixed_lag (x : UnitAddCircle) (d : ℕ)
    (joint : Dense (range fun t : ℕ × ℕ =>
      ((10 : ℤ)^t.1 * ((1-10^d : ℤ)^2)^t.2) • x))
    (approx : ∀ ε : ℝ, 0 < ε → ∃ I : ℕ, ‖((10 : ℤ)^I + 10^d - 1) • x‖ < ε) :
    decimalOrbit x = univ := by
  apply Set.eq_univ_of_forall
  intro y
  have h := closure_minimal (t := decimalOrbit x) (s := range fun t : ℕ × ℕ =>
    ((10 : ℤ)^t.1 * ((1-10^d : ℤ)^2)^t.2) • x)
    (by
      rintro _ ⟨⟨i,j⟩,rfl⟩
      exact joint_orbit_mem x _ ((fixed_lag_iff_mem x d).mp approx) i j) isClosed_closure
  exact h (joint y)

/-- A closed orbit tail and its limit set. -/
def closedTail (x : UnitAddCircle) (b : ℕ) : Set UnitAddCircle :=
  closure {y | ∃ i : ℕ, b ≤ i ∧ (10:ℤ)^i • x = y}

def limitSet (x : UnitAddCircle) : Set UnitAddCircle := ⋂ b, closedTail x b

private theorem tail_antitone (x : UnitAddCircle) : Antitone (closedTail x) := by
  intro i j hij
  apply closure_mono
  rintro _ ⟨k,hk,rfl⟩
  exact ⟨k, hij.trans hk,rfl⟩

/-- Simultaneously arbitrarily late times and arbitrary precision, with
no prescribed relation between the precision and the earlier time. -/
theorem late_hits_iff_sum (x : UnitAddCircle) :
    (∀ b : ℕ, ∀ ε : ℝ, 0 < ε → ∃ i ≥ b, ∃ j ≥ b,
      ‖((10:ℤ)^i + 10^j - 1) • x‖ < ε) ↔
    ∃ y ∈ limitSet x, ∃ z ∈ limitSet x, y + z = x := by
  let raw (b : ℕ) : Set UnitAddCircle := {y | ∃ k : ℕ, b ≤ k ∧ (10:ℤ)^k • x = y}
  let addPair (p : UnitAddCircle × UnitAddCircle) := p.1 + p.2
  have hc : Continuous addPair := continuous_fst.add continuous_snd
  have metric (i j : ℕ) : dist x ((10:ℤ)^i • x + (10:ℤ)^j • x) =
      ‖((10:ℤ)^i + 10^j - 1) • x‖ := by
    rw [dist_comm, dist_eq_norm, sub_smul, add_smul, one_smul]
  constructor
  · intro hit
    let F (b : ℕ) : Set (UnitAddCircle × UnitAddCircle) :=
      (closedTail x b ×ˢ closedTail x b) ∩ {p | addPair p = x}
    have closed (b : ℕ) : IsClosed (F b) :=
      (isClosed_closure.prod isClosed_closure).inter (isClosed_eq hc continuous_const)
    have nonempty (b : ℕ) : (F b).Nonempty := by
      have lim : x ∈ closure (addPair '' (raw b ×ˢ raw b)) := by
        apply Metric.mem_closure_iff.mpr
        intro ε hε
        obtain ⟨i,hi,j,hj,close⟩ := hit b ε hε
        refine ⟨_, ⟨⟨(10:ℤ)^i • x,(10:ℤ)^j • x⟩, ⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩, rfl⟩, ?_⟩
        exact (metric i j).symm ▸ close
      have inc : addPair '' (raw b ×ˢ raw b) ⊆
          addPair '' (closedTail x b ×ˢ closedTail x b) :=
        image_mono (Set.prod_mono subset_closure subset_closure)
      have cs : IsClosed (addPair '' (closedTail x b ×ˢ closedTail x b)) :=
        ((isClosed_closure.prod isClosed_closure).isCompact.image hc).isClosed
      obtain ⟨p,ht,hp⟩ := closure_minimal inc cs lim
      exact ⟨p,ht,hp⟩
    have decr (b : ℕ) : F (b+1) ⊆ F b :=
      inter_subset_inter (Set.prod_mono (tail_antitone x (Nat.le_succ b))
        (tail_antitone x (Nat.le_succ b))) Subset.rfl
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F decr nonempty (closed 0).isCompact closed
    have all := Set.mem_iInter.mp hp
    exact ⟨p.1,mem_iInter.mpr (fun b => (all b).1.1),
      p.2,mem_iInter.mpr (fun b => (all b).1.2),(all 0).2⟩
  · rintro ⟨y,hy,z,hz,sum⟩ b ε hε
    obtain ⟨_,⟨i,hi,rfl⟩, yi⟩ := Metric.mem_closure_iff.mp
      ((mem_iInter.mp hy) b) (ε/2) (half_pos hε)
    obtain ⟨_,⟨j,hj,rfl⟩, zj⟩ := Metric.mem_closure_iff.mp
      ((mem_iInter.mp hz) b) (ε/2) (half_pos hε)
    refine ⟨i,hi,j,hj,?_⟩
    rw [← metric]
    conv_lhs => arg 1; rw [← sum]
    exact (dist_add_add_le _ _ _ _).trans_lt (by linarith)

end DecimalBlocks.SinglePellLagOrbit
