import Mathlib.Tactic

namespace DecimalBlocks.WeakTenfoldFourier

open Finset

/-- Sorted pairs of distinct positions whose sum is s. -/
def pairsAt (A : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun z => z.1 < z.2 ∧ z.1 + z.2 = s

/-- Outermost pairs of a progression of length 2g+2 yield g+1
different unordered representations at precisely its central sum. -/
theorem chain_pairs (A : Finset ℕ) (a p g : ℕ) (hp : 0<p)
    (inside : ∀ i < 2*g+2, a+i*p ∈ A) :
    g+1 ≤ (pairsAt A (2*a+(2*g+1)*p)).card := by
  let f (i : ℕ) : ℕ × ℕ := (a+i*p,a+(2*g+1-i)*p)
  have inj : Function.Injective f := by
    intro i j h
    have fst := congrArg Prod.fst h
    change a+i*p=a+j*p at fst
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel fst)
  have subset : (range (g+1)).image f ⊆ pairsAt A (2*a+(2*g+1)*p) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have ih := mem_range.mp hi
    have ilt : i < 2*g+1-i := by omega
    have total : i+(2*g+1-i)=2*g+1 := by omega
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨inside i (by omega),inside _ (by omega)⟩, ?_, ?_⟩
    · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ilt hp) a
    · change (a+i*p)+(a+(2*g+1-i)*p) = 2*a+(2*g+1)*p
      calc
        _ = 2*a+(i+(2*g+1-i))*p := by ring
        _ = _ := by rw [total]
  simpa [card_image_of_injective _ inj] using card_le_card subset

/-- No predecessor in A, including automatically a position below p. -/
def leftBoundary (A : Finset ℕ) (p : ℕ) : Finset ℕ :=
  A.filter fun x => ¬∃ y ∈ A, y+p=x

private theorem from_boundary (A : Finset ℕ) (p : ℕ) (hp : 0<p)
    (x : ℕ) (hx : x ∈ A) :
    ∃ b ∈ leftBoundary A p, ∃ t : ℕ, x=b+t*p ∧ ∀ i ≤ t, b+i*p ∈ A := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases prev : ∃ y ∈ A, y+p=x
    · obtain ⟨y,hy,hyx⟩ := prev
      obtain ⟨b,hb,t,eq,all⟩ := ih y (by omega) hy
      have last : x=b+(t+1)*p := by rw [←hyx,eq]; ring
      refine ⟨b,hb,t+1,last,fun i hi => ?_⟩
      by_cases hsmall : i≤t
      · exact all i hsmall
      · have : i=t+1 := by omega
        simpa only [this,←last] using hx
    · exact ⟨x,mem_filter.mpr ⟨hx,prev⟩,0,by simp,by
        intro i hi
        simpa [show i=0 by omega] using hx⟩

/-- In the absence of a chain of length k+1, the entire finite set is
covered by k shifts of the step-p left boundary. -/
theorem card_le_boundary (A : Finset ℕ) (p k : ℕ) (hp : 0<p)
    (noChain : ∀ b, ¬(∀ i < k+1, b+i*p ∈ A)) :
    A.card ≤ k*(leftBoundary A p).card := by
  let f (z : ℕ × ℕ) := z.1+z.2*p
  have subset : A ⊆ ((leftBoundary A p ×ˢ range k).image f) := by
    intro x hx
    obtain ⟨b,hb,t,eq,all⟩ := from_boundary A p hp x hx
    have ht : t<k := by
      by_contra! notSmall
      exact noChain b (fun i hi => all i (by omega))
    exact mem_image.mpr ⟨(b,t),mem_product.mpr ⟨hb,mem_range.mpr ht⟩,eq.symm⟩
  calc
    A.card ≤ _ := card_le_card subset
    _ ≤ _ := card_image_le
    _ = k*(leftBoundary A p).card := by simp [Nat.mul_comm]

/-- Capping strict unordered representations forbids long chains at
every positive step. Apply to A restricted to any finite interval. -/
theorem bounded_pairs_boundary (A : Finset ℕ) (p g : ℕ) (hp : 0<p)
    (cap : ∀ s, (pairsAt A s).card ≤ g) :
    A.card ≤ (2*g+1)*(leftBoundary A p).card := by
  apply card_le_boundary A p (2*g+1) hp
  intro b chain
  have h := chain_pairs A b p g hp chain
  have := cap (2*b+(2*g+1)*p)
  omega

/-- Oppositely moving subprogressions, not necessarily belonging to one
long progression, give distinct sorted representations of their fixed sum. -/
theorem shifted_pairs (A : Finset ℕ) (i j p g : ℕ) (hp : 0<p)
    (separate : i+g*p < j-g*p)
    (left : ∀ t ≤ g, i+t*p ∈ A) (right : ∀ t ≤ g, j-t*p ∈ A) :
    g+1 ≤ (pairsAt A (i+j)).card := by
  let f (t : ℕ) : ℕ × ℕ := (i+t*p,j-t*p)
  have inj : Function.Injective f := by
    intro a b he
    have hh := congrArg Prod.fst he
    change i+a*p=i+b*p at hh
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel hh)
  have sub : (range (g+1)).image f ⊆ pairsAt A (i+j) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    have tg : t≤g := by have := mem_range.mp ht; omega
    have tp := Nat.mul_le_mul_right p tg
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨left t tg,right t tg⟩, ?_, ?_⟩
    · change i+t*p < j-t*p
      omega
    · change i+t*p+(j-t*p)=i+j
      omega
  simpa [card_image_of_injective _ inj] using card_le_card sub

/-- Each point beyond the initial 2g+1 entries of its chain is charged
to a distinct high-multiplicity sum. This tolerates arbitrary exceptions. -/
theorem boundary_with_exceptions (A E : Finset ℕ) (p g : ℕ) (hp : 0<p)
    (record : ∀ s, g < (pairsAt A s).card → s ∈ E) :
    A.card ≤ (2*g+1)*(leftBoundary A p).card + E.card := by
  let k := 2*g+1
  let f (z : ℕ × ℕ) := z.1+z.2*p
  let base := (leftBoundary A p ×ˢ range k).image f
  let long := A.filter fun b => ∀ i ∈ range (k+1), b+i*p ∈ A
  have cover : A ⊆ base ∪ long.image (fun b => b+k*p) := by
    intro x hx
    obtain ⟨b,hb,t,eq,all⟩ := from_boundary A p hp x hx
    by_cases short : t<k
    · apply mem_union_left
      exact mem_image.mpr ⟨(b,t),mem_product.mpr ⟨hb,mem_range.mpr short⟩,eq.symm⟩
    · apply mem_union_right
      let d := t-k
      have total : d+k=t := by dsimp [d]; omega
      have a0 : b+d*p∈A := all d (by omega)
      have al (i : ℕ) (hi : i∈range (k+1)) : b+d*p+i*p ∈ A := by
        rw [show b+d*p+i*p=b+(d+i)*p by ring]
        have ih := mem_range.mp hi
        exact all _ (by omega)
      refine mem_image.mpr ⟨b+d*p,mem_filter.mpr ⟨a0,al⟩,?_⟩
      change b+d*p+k*p=x
      rw [eq,←total]; ring
  have large : long.image (fun b => 2*b+k*p) ⊆ E := by
    intro s hs
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    obtain ⟨_,all⟩ := mem_filter.mp hb
    apply record
    apply chain_pairs A b p g hp
    exact fun i hi => all _ (mem_range.mpr hi)
  have inj : Function.Injective (fun b : ℕ => 2*b+k*p) := by
    intro u v h
    change 2*u+k*p=2*v+k*p at h
    omega
  have card_long : long.card ≤ E.card := by
    simpa [card_image_of_injective _ inj] using card_le_card large
  have card_base : base.card ≤ k*(leftBoundary A p).card := by
    calc
      _ ≤ _ := card_image_le
      _ = _ := by simp [Nat.mul_comm]
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add card_base (le_trans card_image_le card_long)

/-- The finite Cauchy--Schwarz step for the magnitudes of a multiplier
and a Fourier polynomial. -/
theorem finite_weighted_square {ι : Type*} (S : Finset ι) (w f : ι → ℝ) :
    (∑ i ∈ S, (w i * f i)^2)^2 ≤
      (∑ i ∈ S, (w i * (f i)^2)^2) * ∑ i ∈ S, (w i)^2 := by
  have same (i : ι) : (w i * f i)^2 = (w i * (f i)^2) * w i := by ring
  simp_rw [same]
  exact sum_mul_sq_le_sq_mul_sq S (fun i => w i*(f i)^2) w

end DecimalBlocks.WeakTenfoldFourier
