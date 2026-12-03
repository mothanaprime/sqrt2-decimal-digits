import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Sum

namespace DecimalBlocks.WordBranchUpper

open Finset

/-- Unordered input pairs, represented in increasing index order. -/
def triangle (P : ℕ) : Finset (ℕ × ℕ) :=
  (range P).biUnion fun j => (range (j+1)).image fun i => (i,j)

private theorem triangle_mem {i j P : ℕ} :
    (i,j) ∈ triangle P ↔ i ≤ j ∧ j < P := by
  simp [triangle, Nat.lt_succ_iff, and_comm]

theorem triangle_card (P : ℕ) : (triangle P).card = (P+1).choose 2 := by
  rw [triangle, card_biUnion]
  · have ec (j : ℕ) : ((range (j+1)).image (fun i => (i,j))).card = j+1 := by
      rw [card_image_of_injective]; simp
      intro a b he
      exact congrArg Prod.fst he
    simp_rw [ec]
    induction P with
    | zero => decide
    | succ P ih =>
      rw [sum_range_succ, ih]
      calc _ = (P+1).choose 1 + (P+1).choose 2 := by rw [Nat.choose_one_right, Nat.add_comm]
           _ = _ := (Nat.choose_succ_succ (P+1) 1).symm
  · intro i _ j _ hne
    refine disjoint_left.mpr ?_
    intro x hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,he⟩ := mem_image.mp hj
    exact hne (congrArg Prod.snd he).symm

/-- Every sum has a representation of minimum rank, which cannot be deleted
when each proposed deletion has a replacement of strictly smaller rank. -/
theorem image_card_add_removed {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s bad : Finset α) (f : α → β) (rk : α → ℕ) (hsub : bad ⊆ s)
    (desc : ∀ x ∈ bad, ∃ y ∈ s, f y = f x ∧ rk y < rk x) :
    (s.image f).card + bad.card ≤ s.card := by
  classical
  have sub : s.image f ⊆ (s \ bad).image f := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    let fiber := s.filter (fun y => f y = f x)
    have hx' : x ∈ fiber := mem_filter.mpr ⟨hx,rfl⟩
    obtain ⟨m,hm,hmin⟩ := fiber.exists_min_image rk ⟨x,hx'⟩
    obtain ⟨hms,hmx⟩ := mem_filter.mp hm
    refine mem_image.mpr ⟨m,mem_sdiff.mpr ⟨hms,?_⟩,hmx⟩
    intro hmb
    obtain ⟨y,hy,he,hr⟩ := desc m hmb
    exact (not_lt_of_ge (hmin y (mem_filter.mpr ⟨hy,he.trans hmx⟩))) hr
  calc _ ≤ (s \ bad).card + bad.card :=
          Nat.add_le_add_right ((card_le_card sub).trans card_image_le) _
       _ = _ := card_sdiff_add_card_eq_card hsub

/-- Each pair of equal gaps with lower-end indices i<j deletes a different
outer summand pair (i,j+1), including when the original edges touch. The label
uses actual addition modulo M. -/
theorem gap_pair_deficit (P M : ℕ) (a : ℕ → ℕ) (edges : Finset (ℕ × ℕ))
    (valid : ∀ z ∈ edges, z.1 < z.2 ∧ z.2+1<P ∧
      a z.1 + a (z.2+1) = a (z.1+1) + a z.2) :
    ((triangle P).image (fun z => (a z.1 + a z.2) % M)).card + edges.card
      ≤ (P+1).choose 2 := by
  let outer := fun z : ℕ × ℕ => (z.1,z.2+1)
  let bad := edges.image outer
  have inj : Function.Injective outer := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    change (i,j+1) = (k,l+1) at h
    have h1 : i = k := congrArg (fun x : ℕ × ℕ => x.1) h
    have h2 : j+1 = l+1 := congrArg (fun x : ℕ × ℕ => x.2) h
    exact Prod.ext h1 (Nat.succ.inj h2)
  have hb : bad ⊆ triangle P := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have h := valid z hz
    apply triangle_mem.mpr
    exact ⟨by omega, h.2.1⟩
  let f := fun z : ℕ × ℕ => (a z.1 + a z.2) % M
  have desc (x) (hx : x ∈ bad) :
      ∃ y ∈ triangle P, f y = f x ∧ y.2-y.1 < x.2-x.1 := by
    obtain ⟨⟨i,j⟩,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hlt, bound, heq⟩ := valid _ hz
    change i < j at hlt
    change j+1 < P at bound
    refine ⟨(i+1,j),triangle_mem.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · exact congrArg (fun z => z%M) heq.symm
    · change j-(i+1)<j+1-i
      omega
  have h := image_card_add_removed (triangle P) bad f (fun z => z.2-z.1) hb desc
  simpa [f,bad,card_image_of_injective edges inj,triangle_card] using h

/-- Nine possible one-digit gaps give the denominator 18 in the deficit
estimate, expressed without division or truncated subtraction. -/
theorem nine_gap_bound (q : Fin 9 → ℕ) :
    (∑ d, q d)^2 ≤ 18 * (∑ d, (q d).choose 2) + 9 * (∑ d, q d) := by
  have decomp (k : ℕ) : k^2 = 2*k.choose 2 + k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
      nlinarith
  have cs : (∑ d, q d)^2 ≤ 9 * ∑ d, (q d)^2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 9))) (f := q))
  simp_rw [decomp, sum_add_distrib, ← mul_sum] at cs
  have ht := decomp (∑ d, q d)
  omega

end DecimalBlocks.WordBranchUpper
