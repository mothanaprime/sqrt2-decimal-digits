import DecimalBlocks.PrimeWindowShortLabels
import Mathlib.Data.Finset.Powerset

namespace DecimalBlocks.PrimeWindowSquares

open Finset

variable {α β : Type*} [DecidableEq α]

/-- Right-hand vertices joined to every vertex of a specified left pair. -/
def common (right : Finset β) (nbr : β → Finset α) (pair : Finset α) : Finset β :=
  right.filter fun y => pair ⊆ nbr y

/-- Each rectangle consists of two distinct unordered left vertices and
two distinct unordered right vertices; it is counted just once. -/
def rectangles (left : Finset α) (right : Finset β) (nbr : β → Finset α) :
    Finset (Σ _ : Finset α, Finset β) :=
  (left.powersetCard 2).sigma fun pair => (common right nbr pair).powersetCard 2

theorem rectangles_card (left : Finset α) (right : Finset β) (nbr : β → Finset α) :
    (rectangles left right nbr).card =
      ∑ p ∈ left.powersetCard 2, (common right nbr p).card.choose 2 := by
  simp [rectangles, card_powersetCard]

/-- Count a pair of distinct left neighbors of a common right vertex
in either order; in both sums the left pair is unordered. -/
theorem common_sum (left : Finset α) (right : Finset β) (nbr : β → Finset α)
    (contained : ∀ y ∈ right, nbr y ⊆ left) :
    (∑ p ∈ left.powersetCard 2, (common right nbr p).card) =
      ∑ y ∈ right, (nbr y).card.choose 2 := by
  simp only [common, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [← card_filter, ← card_powersetCard]
  congr 1
  ext p
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.trans (contained y hy), h.2⟩, h.1⟩⟩

omit [DecidableEq α] in
private theorem pair_capacity (left : Finset α) {D : ℕ} (hl : left.card ≤ D) :
    2 * (left.powersetCard 2).card ≤ D^2 := by
  rw [card_powersetCard, Nat.choose_two_right, pow_two]
  have hp : left.card * (left.card-1) ≤ D*D := Nat.mul_le_mul hl (by omega)
  omega

/-- Two successive counts of unordered pairs in finite buckets. -/
private theorem two_stage {B D m t j k c : ℕ} (hB : 0 < B) (hD : 0 < D)
    (hj : j ≤ B*D) (hk : 2*k ≤ B*D^2)
    (first : 2*j ≤ m → m^2 ≤ 4*j*t)
    (second : 2*k ≤ t → t^2 ≤ 4*k*c)
    (dense : 4*B^2*D^3 ≤ m^2) : m^4 ≤ 32*B^3*D^4*c := by
  have mono : D^2 ≤ D^3 := by
    calc
      D^2 = D^2 * 1 := by ring
      _ ≤ D^2 * D := Nat.mul_le_mul_left _ hD
      _ = D^3 := by ring
  have hbase := Nat.mul_le_mul_left (4*B^2) mono
  have hm : 2 * (B*D) ≤ m := by
    by_cases h : m < 2*(B*D)
    · have hs := Nat.mul_self_lt_mul_self h
      nlinarith only [hs, hbase, dense]
    · omega
  have hmt := (first (by omega)).trans
    (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 4 hj))
  have ht : B*D^2 ≤ t := by
    by_cases h : t < B*D^2
    · have hs := Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 4*(B*D))
      nlinarith only [hs, hmt, dense]
    · omega
  have hpair : 4*k ≤ 2*(B*D^2) := by omega
  have htc := (second (hk.trans ht)).trans (Nat.mul_le_mul_right c hpair)
  calc
    m^4 = (m^2)^2 := by ring
    _ ≤ (4*(B*D)*t)^2 := Nat.pow_le_pow_left hmt 2
    _ = (16*B^2*D^2)*t^2 := by ring
    _ ≤ (16*B^2*D^2)*(2*(B*D^2)*c) := Nat.mul_le_mul_left _ htc
    _ = _ := by ring

/-- A bipartite block with at most D vertices on each side and m edges
has at least m⁴/(32 D⁴) distinct rectangles as soon as m² ≥ 4 D³. -/
theorem dense_rectangles (left : Finset α) (right : Finset β) (nbr : β → Finset α)
    {D m : ℕ} (hD : 1 ≤ D) (hl : left.card ≤ D) (hr : right.card ≤ D)
    (contained : ∀ y ∈ right, nbr y ⊆ left)
    (edges : (∑ y ∈ right, (nbr y).card) = m) (dense : 4 * D^3 ≤ m^2) :
    m^4 ≤ 32 * D^4 * (rectangles left right nbr).card := by
  let t := ∑ p ∈ left.powersetCard 2, (common right nbr p).card
  have first (h : 2*right.card ≤ m) : m^2 ≤ 4*right.card*t := by
    have hf := PrimeWindowShortLabels.bucket_pairs right (fun y ↦ (nbr y).card)
      (by simpa [edges] using h)
    simpa [edges, t, common_sum left right nbr contained] using hf
  have second (h : 2*(left.powersetCard 2).card ≤ t) :
      t^2 ≤ 4*(left.powersetCard 2).card*(rectangles left right nbr).card := by
    simpa [rectangles_card] using
      PrimeWindowShortLabels.bucket_pairs (left.powersetCard 2) (fun p ↦ (common right nbr p).card) h
  simpa using two_stage (B := 1) (by decide) hD (by simpa using hr)
    (by simpa using pair_capacity left hl) first second (by simpa using dense)

/-- Flatten the two kinds of buckets across all B blocks; no minimum density
is required of an individual block. The square count keeps the block label. -/
theorem block_rectangles {ι : Type*} (blocks : Finset ι) (left : ι → Finset α)
    (right : ι → Finset β) (nbr : ι → β → Finset α) {D m : ℕ}
    (hD : 0 < D) (hB : 0 < blocks.card)
    (hl : ∀ b ∈ blocks, (left b).card ≤ D) (hr : ∀ b ∈ blocks, (right b).card ≤ D)
    (contained : ∀ b ∈ blocks, ∀ y ∈ right b, nbr b y ⊆ left b)
    (edges : (∑ b ∈ blocks, ∑ y ∈ right b, (nbr b y).card) = m)
    (dense : 4 * blocks.card^2 * D^3 ≤ m^2) :
    m^4 ≤ 32 * blocks.card^3 * D^4 * ∑ b ∈ blocks, (rectangles (left b) (right b) (nbr b)).card := by
  classical
  let J := blocks.sigma right
  let K := blocks.sigma fun b ↦ (left b).powersetCard 2
  let deg (z : Σ _ : ι, β) := (nbr z.1 z.2).card
  let codeg (z : Σ _ : ι, Finset α) := (common (right z.1) (nbr z.1) z.2).card
  let t := ∑ z ∈ K, codeg z
  have hJ : J.card ≤ blocks.card*D := by
    simpa [J, card_sigma] using sum_le_sum hr
  have hK : 2*K.card ≤ blocks.card*D^2 := by
    have hs := sum_le_sum (s := blocks) fun b hb ↦ pair_capacity (left b) (hl b hb)
    simpa [K, card_sigma, mul_sum] using hs
  have hdeg : (∑ z ∈ J, deg z) = m := by simpa [J, deg, sum_sigma] using edges
  have hpaths : (∑ z ∈ J, (deg z).choose 2) = t := by
    simp only [J, K, t, deg, codeg, sum_sigma]
    exact sum_congr rfl fun b hb ↦ (common_sum _ _ _ (contained b hb)).symm
  have hrect : (∑ z ∈ K, (codeg z).choose 2) =
      ∑ b ∈ blocks, (rectangles (left b) (right b) (nbr b)).card := by
    simp [K, codeg, sum_sigma, rectangles_card]
  apply two_stage (t := t) hB hD hJ hK _ _ dense
  · intro hm
    have hf := PrimeWindowShortLabels.bucket_pairs J deg (by rwa [hdeg])
    simpa [hdeg, hpaths] using hf
  · intro ht
    have hs := PrimeWindowShortLabels.bucket_pairs K codeg ht
    simpa only [hrect] using hs

end DecimalBlocks.PrimeWindowSquares
