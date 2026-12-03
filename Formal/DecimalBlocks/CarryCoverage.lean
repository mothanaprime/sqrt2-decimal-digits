import DecimalBlocks.SparseCarryReal
import Mathlib.Tactic

namespace DecimalBlocks.SparseCarry

/-- In a run of zero coefficients the positive integer carry increases tenfold
at every step. The coefficient at index j drives the step from j to j+1. -/
theorem carry_after_gap (C c : ℕ → ℕ) (step : ∀ j, 10*C j=C (j+1)+c j)
    (j L : ℕ) (empty : ∀ t<L, c (j+t)=0) : C (j+L)=10^L*C j := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h := step (j+L)
    rw [empty L (by omega),Nat.add_zero] at h
    rw [Nat.add_succ,←h,ih (fun t ht => empty t (by omega)),pow_succ]
    ring

/-- A positive density of nonzero coefficients is necessary when the average
integer carry stays bounded. The inequality includes the end carry explicitly. -/
theorem support_cover_budget (C c : ℕ → ℕ) (step : ∀ j, 10*C j=C (j+1)+c j)
    (pos : ∀ j, 0<C j) (N L : ℕ) :
    9*10^L*N ≤ 9*10^L*L*((Finset.range (N+L)).filter (fun i => 0<c i)).card +
      (∑ i ∈ Finset.range (N+L), c i) + C (N+L) := by
  classical
  let S := (Finset.range (N+L)).filter fun i => 0<c i
  let mark := fun i : ℕ => if 0<c i then 1 else 0
  have one (j : ℕ) : 10^L ≤ 10^L*(∑ t ∈ Finset.range L, mark (j+t))+C (j+L) := by
    by_cases empty : ∀ t<L, c (j+t)=0
    · rw [carry_after_gap C c step j L empty]
      have h := Nat.mul_le_mul_left (10^L) (pos j)
      simp only [Nat.mul_one] at h
      omega
    · push_neg at empty
      obtain ⟨t,ht,hit⟩ := empty
      have atLeast := Finset.single_le_sum (f:=fun i => mark (j+i))
        (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
      have hm : mark (j+t) = 1 := if_pos (Nat.pos_of_ne_zero hit)
      change mark (j+t) ≤ ∑ i ∈ Finset.range L, mark (j+i) at atLeast
      rw [hm] at atLeast
      have h := Nat.mul_le_mul_left (10^L) atLeast
      simp only [Nat.mul_one] at h
      omega
  have slice (t : ℕ) (ht : t<L) : (∑ j ∈ Finset.range N, mark (j+t)) ≤ S.card := by
    simp only [mark,Finset.sum_boole]
    apply Finset.card_le_card_of_injOn (fun j => j+t)
    · intro j hj
      obtain ⟨hr,hc⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),hc⟩
    · intro x _ y _ eq
      exact Nat.add_right_cancel eq
  have count : (∑ j ∈ Finset.range N, ∑ t ∈ Finset.range L, mark (j+t)) ≤ L*S.card := by
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s:=Finset.range L)
      (fun t ht => slice t (Finset.mem_range.mp ht))
  have endbound : (∑ j ∈ Finset.range N, C (j+L)) ≤ ∑ i ∈ Finset.range (N+L), C i := by
    have join := Finset.sum_range_add C L N
    simp only [show L+N=N+L by omega, Nat.add_comm L] at join
    omega
  have telescope (K : ℕ) : (∑ i ∈ Finset.range K, c i) + C K =
      9*(∑ i ∈ Finset.range K, C i)+C 0 := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      have h := step K
      omega
  have total := Finset.sum_le_sum (s:=Finset.range N) (fun j _ => one j)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib,
    ←Finset.mul_sum] at total
  have upper := add_le_add (Nat.mul_le_mul_left (10^L) count) endbound
  have h := Nat.mul_le_mul_left 9 (total.trans upper)
  have tel := telescope (N+L)
  change _ ≤ 9*10^L*L*S.card + _ + _
  simp only [Nat.mul_add] at h
  nlinarith only [h,tel]

private theorem sum_coeff_le (A I : Finset ℕ) (P : ℕ) :
    (∑ n ∈ I, coeff A P n) ≤ A.card^2+P*A.card := by
  classical
  have fibers := Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) I (fun p => p.1+p.2)
  have cap := Finset.card_filter_le (A ×ˢ A) (fun p => p.1+p.2∈I)
  rw [←fibers,Finset.card_product] at cap
  have pairsCap : (∑ n ∈ I, (pairs A n).card) ≤ A.card^2 := by
    simpa [pairs,pow_two] using cap
  have members : (I.filter (fun n => n∈A)).card ≤ A.card :=
    Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)
  simp only [coeff, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero,
    Nat.add_zero, Finset.sum_const,nsmul_eq_mul]
  exact Nat.add_le_add pairsCap (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left P members)

/-- Specialize the window count to the real square-root equation. In the
filtered set a positive coefficient marks a support position or a pair sum. -/
theorem root_support_cover (e : ℕ → Bool) (P t N L : ℕ) (hP : 0<P)
    (root : 2*bitValue e+P = 10^t*Real.sqrt 2)
    (inf : ∀ K : ℕ, ∃ j ≥ K, e j=true) :
    let A := prefixSet e (N+L+2)
    let S := (Finset.range (N+L)).filter (fun i => 0<allCoeff e P (i+3))
    9*10^L*N ≤ 9*10^L*L*S.card + A.card^2+(P+1)*A.card+P+1 := by
  classical
  let K := N+L
  let A := prefixSet e (K+2)
  obtain ⟨C,pos,step,realize⟩ := real_carries e P t hP root inf
  have cover := support_cover_budget C (fun i => allCoeff e P (i+3)) step pos N L
  have cap := carry_upper e P K
  rw [←realize K] at cap
  have capN : C K ≤ A.card+P+1 := by exact_mod_cast cap
  let I := (Finset.range K).image (fun j : ℕ => j+3)
  have shift : (∑ n ∈ I, coeff A P n) = ∑ i ∈ Finset.range K, coeff A P (i+3) :=
    Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)
  have total := sum_coeff_le A I P
  rw [shift] at total
  have agrees : (∑ j ∈ Finset.range K, allCoeff e P (j+3)) = ∑ j ∈ Finset.range K, coeff A P (j+3) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (prefix_agree e P (j+3) (K+2) (by have := Finset.mem_range.mp hj; omega)).symm
  rw [←agrees] at total
  let marks := ((Finset.range K).filter (fun i => 0<allCoeff e P (i+3))).card
  change 9*10^L*N ≤ 9*10^L*L*marks+A.card^2+(P+1)*A.card+P+1
  change 9*10^L*N ≤ 9*10^L*L*marks+(∑ j ∈ Finset.range K, allCoeff e P (j+3))+C K at cover
  simp only [Nat.add_mul,Nat.one_mul]
  omega

end DecimalBlocks.SparseCarry
