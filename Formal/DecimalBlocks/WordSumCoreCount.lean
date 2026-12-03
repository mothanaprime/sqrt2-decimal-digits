import Mathlib.Tactic

namespace DecimalBlocks.WordSumCoreCount

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A displacement with disjoint positive and negative supports determines its
two positive colours up to order. Only eight occurrences are compared. -/
def PositiveRecovery (S : Finset G) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
  ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, ∀ D ∈ S,
    (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) →
    (A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D) →
    a + b - (c + d) = A + B - (C + D) →
    ((a = A ∧ b = B) ∨ (a = B ∧ b = A))

omit [AddCommGroup G] in
private theorem exists_avoid_two {S : Finset G} (h : 2 < S.card) (a b : G) :
    ∃ s ∈ S, a ≠ s ∧ b ≠ s := by
  by_contra! contra
  have sub : S ⊆ {a, b} := by
    intro s hs
    simp only [mem_insert, mem_singleton]
    by_cases ha : a = s
    · exact Or.inl ha.symm
    · exact Or.inr (contra s hs ha).symm
  have bound := Finset.card_le_card sub
  have two := Finset.card_insert_le a ({b} : Finset G)
  simp only [card_singleton] at two
  omega

/-- Fixing one admissible reverse move at each stage leaves L(L+1)
ordered pairs of positive moves. Each endpoint accounts for at most two. -/
theorem core_count (X Y S : Finset G) (L : ℕ) (nonempty : X.Nonempty)
    (left : ∀ x ∈ X, L < (S.filter (fun s => x+s ∈ Y)).card)
    (right : ∀ y ∈ Y, 2 < (S.filter (fun s => y-s ∈ X)).card)
    (recover : PositiveRecovery S) : L*(L+1) ≤ 2*X.card := by
  classical
  obtain ⟨x,hx⟩ := nonempty
  -- The total function is used only on right vertices in Y.
  have move (y a b : G) : ∃ s : G, y ∈ Y → s ∈ S ∧ y-s ∈ X ∧ a ≠ s ∧ b ≠ s := by
    by_cases hy : y ∈ Y
    · obtain ⟨s,hs,ha,hb⟩ := exists_avoid_two (right y hy) a b
      exact ⟨s, fun _ => ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2,ha,hb⟩⟩
    · exact ⟨0,fun h => (hy h).elim⟩
  choose back back_spec using move
  let first := S.filter (fun a => x+a ∈ Y)
  let c (a : G) := back (x+a) a a
  let mid (a : G) := x+a-c a
  let second (a : G) := (S.filter (fun b => mid a+b ∈ Y)).erase (c a)
  let pairs : Finset (Σ _ : G, G) := first.sigma second
  let d (a b : G) := back (mid a+b) a b
  let dest (p : Σ _ : G, G) := mid p.1+p.2-d p.1 p.2
  have first_spec {a : G} (ha : a ∈ first) :
      a ∈ S ∧ c a ∈ S ∧ mid a ∈ X ∧ a ≠ c a := by
    obtain ⟨hc,hm,hac,_⟩ := back_spec (x+a) a a (mem_filter.mp ha).2
    exact ⟨(mem_filter.mp ha).1,hc,hm,hac⟩
  have data {p : Σ _ : G, G} (hp : p ∈ pairs) :
      p.1 ∈ S ∧ p.2 ∈ S ∧ c p.1 ∈ S ∧ d p.1 p.2 ∈ S ∧ dest p ∈ X ∧
      (p.1 ≠ c p.1 ∧ p.1 ≠ d p.1 p.2 ∧ p.2 ≠ c p.1 ∧ p.2 ≠ d p.1 p.2) := by
    obtain ⟨ha,hb⟩ := mem_sigma.mp hp
    obtain ⟨hA,hC,_,hac⟩ := first_spec ha
    obtain ⟨hbc,hb'⟩ := mem_erase.mp hb
    obtain ⟨hB,hy⟩ := mem_filter.mp hb'
    obtain ⟨hD,hx',had,hbd⟩ := back_spec (mid p.1+p.2) p.1 p.2 hy
    exact ⟨hA,hB,hC,hD,hx',hac,had,hbc,hbd⟩
  have lower : L*(L+1) ≤ pairs.card := by
    calc L*(L+1) ≤ L*first.card := Nat.mul_le_mul_left _ (left x hx)
         _ = ∑ _a ∈ first, L := by simp [Nat.mul_comm]
         _ ≤ ∑ a ∈ first, (second a).card := by
            apply sum_le_sum
            intro a ha
            have h := left (mid a) (first_spec ha).2.2.1
            have he := Finset.pred_card_le_card_erase (s := S.filter (fun b => mid a+b ∈ Y)) (a := c a)
            dsimp only [second]
            omega
         _ = pairs.card := by simp [pairs]
  refine lower.trans (Finset.card_le_mul_card_image_of_maps_to
    (f := dest) (s := pairs) (t := X) (fun p hp => (data hp).2.2.2.2.1) 2 ?_)
  intro z _
  set fiber := pairs.filter (fun p => dest p = z)
  by_cases hn : fiber.Nonempty
  · obtain ⟨⟨a,b⟩,hp⟩ := hn
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb,hc,hd,_,hdis⟩ := data hp'
    have sub : fiber ⊆ {(⟨a,b⟩ : Σ _ : G, G), ⟨b,a⟩} := by
      rintro ⟨u,v⟩ huv
      obtain ⟨huv',he'⟩ := mem_filter.mp huv
      obtain ⟨hu,hv,hw,ht,_,hdis'⟩ := data huv'
      have disp : u+v-(c u+d u v) = a+b-(c a+d a b) := by
        have eq := he'.trans he.symm
        change x+u-c u+v-d u v = x+a-c a+b-d a b at eq
        apply add_left_cancel (a := x)
        convert eq using 1 <;> abel
      rcases recover u hu v hv (c u) hw (d u v) ht a ha b hb (c a) hc (d a b) hd
          hdis' hdis disp with h|h <;> obtain ⟨rfl,rfl⟩ := h <;> simp
    exact (Finset.card_le_card sub).trans (by
      simpa only [card_singleton] using
        Finset.card_insert_le (⟨a,b⟩ : Σ _ : G, G) ({⟨b,a⟩} : Finset (Σ _ : G, G)))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

end DecimalBlocks.WordSumCoreCount
