import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace DecimalBlocks.SparseCarry

/-- The nonnegative coefficients of the quadratic equation, counted by ordered pairs. -/
def pairs (A : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p => p.1+p.2=n

def coeff (A : Finset ℕ) (P n : ℕ) : ℕ :=
  (pairs A n).card + if n ∈ A then P else 0

def exceptional (A : Finset ℕ) := A ∪ A.image (fun i => i+i)

theorem card_exceptional (A : Finset ℕ) : (exceptional A).card ≤ 2*A.card := by
  have h := Finset.card_union_le A (A.image (fun i => i+i))
  have h' : (A.image (fun i => i+i)).card ≤ A.card := Finset.card_image_le
  unfold exceptional; omega

theorem even_coeff (A : Finset ℕ) (P n : ℕ) (h : n ∉ exceptional A) : coeff A P n % 2 = 0 := by
  classical
  have ha : n ∉ A := fun H => h (Finset.mem_union_left _ H)
  let X := pairs A n
  let lo := X.filter (fun p => p.1<p.2)
  let hi := X.filter (fun p => p.2<p.1)
  have swap {p : ℕ × ℕ} (hp : p ∈ X) : p.swap ∈ X := by
    simpa [X,pairs, and_left_comm, and_comm, add_comm] using hp
  have nofix {p : ℕ × ℕ} (hp : p ∈ X) : p.1 ≠ p.2 := by
    obtain ⟨hm, sum⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl, _⟩ := Finset.mem_product.mp hm
    intro eq
    apply h
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.1,hl,by omega⟩)
  have same : lo.card=hi.card := by
    refine Finset.card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hm,ineq⟩ := Finset.mem_filter.mp hp
      change _ ∈ Finset.filter _ X
      apply Finset.mem_filter.mpr
      exact ⟨swap hm,ineq⟩
    · intro p hp
      obtain ⟨hm,ineq⟩ := Finset.mem_filter.mp hp
      change _ ∈ Finset.filter _ X
      apply Finset.mem_filter.mpr
      exact ⟨swap hm,ineq⟩
    · intro p _; rfl
    · intro p _; rfl
  have union_eq : lo ∪ hi = X := by
    ext p
    simp only [lo,hi,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨a,_⟩|⟨a,_⟩) <;> exact a
    · intro a
      rcases lt_or_gt_of_ne (nofix a) with hlt|hgt
      · exact Or.inl ⟨a,hlt⟩
      · exact Or.inr ⟨a,hgt⟩
  have ds : Disjoint lo hi := Finset.disjoint_left.mpr (by
    intro p h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega)
  have sum := Finset.card_union_of_disjoint ds
  rw [union_eq] at sum
  simp only [coeff,ha,if_false,Nat.add_zero]
  change X.card % 2 = 0
  omega

/-- When the coefficient vanishes, the next carry costs ten times its predecessor. -/
private theorem charge (C D u e f : ℕ) (rec : 10*C=D+u) (ht : 2 ≤ C+e) (hs : 2 ≤ D+f) :
    2+(if u=0 then 18 else 0) ≤ D+f+10*e := by
  split <;> omega

private theorem mark_bound (S : Finset ℕ) (a L : ℕ) :
    (∑ j ∈ Finset.range L, (if j+a ∈ S then 1 else 0)) ≤ S.card := by
  classical
  rw [Finset.sum_boole]
  apply Finset.card_le_card_of_injOn (fun j => j+a)
  · simp
  · intro x _ y _ H; exact Nat.add_right_cancel H

/-- The local integer carry budget, with a penalty for missing pair sums.
The actual carries are supplied by the positive tail of the squared decimal series. -/
theorem budget_triangle (A : Finset ℕ) (P N : ℕ) (C : ℕ → ℕ)
    (positive : ∀ i ≤ N+1, 0<C i)
    (rec : ∀ i ≤ N, 10*C i = C (i+1) + coeff A P (i+4))
    (previous_even : 3 ∉ exceptional A → C 0 % 2 = 0) :
    18*N + 162*((Finset.range N).filter (fun j => coeff A P (j+4)=0)).card ≤
      ((A ×ˢ A).filter (fun p => p.1+p.2 ≤ N+4)).card + (P+198)*A.card + C (N+1) := by
  classical
  let E := exceptional A
  let mark := fun i : ℕ => if i ∈ E then 1 else 0
  have parity (j : ℕ) (hj : j ≤ N) (hne : j+4 ∉ E) : C (j+1)%2=0 := by
    have := rec j hj
    have := even_coeff A P (j+4) hne
    omega
  have base (j : ℕ) (hj : j ≤ N+1) : 2 ≤ C j+mark (j+3) := by
    have cp := positive j hj
    by_cases h : j+3 ∈ E
    · simp [mark,h]; omega
    · simp [mark,h]
      cases j with
      | zero => have := previous_even h; omega
      | succ j => have := parity j (by omega) h; omega
  have point (j : ℕ) (hj : j<N) :
      2+(if coeff A P (j+4)=0 then 18 else 0) ≤ C (j+1)+mark (j+4)+10*mark (j+3) :=
    charge _ _ _ _ _ (rec j (by omega)) (base j (by omega)) (base (j+1) (by omega))
  have total := Finset.sum_le_sum (s:=Finset.range N) (fun j hj => point j (Finset.mem_range.mp hj))
  have marked (a : ℕ) : (∑ j ∈ Finset.range N, mark (j+a)) ≤ 2*A.card :=
    (mark_bound E a N).trans (card_exceptional A)
  have holes : (∑ j ∈ Finset.range N, (if coeff A P (j+4)=0 then 18 else 0)) =
      18*((Finset.range N).filter (fun j => coeff A P (j+4)=0)).card := by
    simp [Finset.sum_ite, Nat.mul_comm]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    holes,←Finset.mul_sum] at total
  simp only [Nat.cast_id] at total
  have ma := marked 3
  have mb := marked 4
  have telescope (L : ℕ) (hL : L ≤ N) :
      (∑ j ∈ Finset.range (L+1), coeff A P (j+4)) + C (L+1) =
      10*C 0+9*(∑ j ∈ Finset.range L, C (j+1)) := by
    induction L with
    | zero => simpa [Nat.add_comm] using (rec 0 (by omega)).symm
    | succ L ih =>
      have h0 := ih (by omega)
      have h1 := rec (L+1) hL
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f:=fun j => C (j+1))]
      omega
  have rep (L : ℕ) (hL : L ≤ N+1) : (∑ j ∈ Finset.range L, (pairs A (j+4)).card) ≤
      ((A ×ˢ A).filter (fun p => p.1+p.2 ≤ N+4)).card := by
    let S := (Finset.range L).image (fun j => j+4)
    have eq := Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) S (fun p => p.1+p.2)
    have hh : ∑ n ∈ S, (pairs A n).card = ∑ j ∈ Finset.range L, (pairs A (j+4)).card :=
      Finset.sum_image (fun _ _ _ _ eq => Nat.add_right_cancel eq)
    rw [←hh]
    change _ ≤ _
    change (∑ n ∈ S, ((A ×ˢ A).filter fun p => p.1+p.2=n).card) ≤ _
    rw [eq]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp,mem⟩ := Finset.mem_filter.mp hp
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp mem
    have := Finset.mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨hp,by omega⟩
  have sumBound : (∑ j ∈ Finset.range (N+1), coeff A P (j+4)) ≤
      ((A ×ˢ A).filter (fun p => p.1+p.2 ≤ N+4)).card+P*A.card := by
    have h2 := mark_bound A 4 (N+1)
    have sm : (∑ j ∈ Finset.range (N+1), (if j+4 ∈ A then P else 0)) =
        P*(∑ j ∈ Finset.range (N+1), (if j+4 ∈ A then 1 else 0)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split <;> simp
    simp only [coeff,Finset.sum_add_distrib, sm]
    exact Nat.add_le_add (rep _ le_rfl) (Nat.mul_le_mul_left P h2)
  have := telescope N le_rfl
  rw [Nat.add_mul]
  omega

/-- Dropping the triangle restriction gives the original carry budget. -/
theorem budget (A : Finset ℕ) (P N : ℕ) (C : ℕ → ℕ)
    (positive : ∀ i ≤ N+1, 0<C i)
    (rec : ∀ i ≤ N, 10*C i = C (i+1) + coeff A P (i+4))
    (previous_even : 3 ∉ exceptional A → C 0 % 2 = 0) :
    18*N + 162*((Finset.range N).filter (fun j => coeff A P (j+4)=0)).card ≤
      A.card^2 + (P+198)*A.card + C (N+1) := by
  apply (budget_triangle A P N C positive rec previous_even).trans
  have h := Finset.card_filter_le (A ×ˢ A) (fun p => p.1+p.2 ≤ N+4)
  rw [Finset.card_product,←pow_two] at h
  gcongr

end DecimalBlocks.SparseCarry
