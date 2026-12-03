import DecimalBlocks.PellCollisionTransfer

namespace DecimalBlocks.ShortLagShallow

open Finset

/-- Two copies of a set of allowed starting residues overlap after every
shift whenever the set fills more than half the period. -/
theorem common_starts {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (e : α ≃ α) :
    2 * s.card ≤ Fintype.card α + (s.filter (fun a => e a ∈ s)).card := by
  classical
  let t := s.map e.symm.toEmbedding
  have overlap : s ∩ t = s.filter (fun a => e a ∈ s) := by
    ext a
    simp only [mem_inter, mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro ha
      obtain ⟨b,hb,eq⟩ := mem_map.mp ha
      change e.symm b = a at eq
      rwa [←eq, Equiv.apply_symm_apply]
    · intro ha
      exact mem_map.mpr ⟨e a,ha,e.symm_apply_apply a⟩
  have identity := card_union_add_card_inter s t
  have cover : (s ∪ t).card ≤ Fintype.card α := card_le_univ _
  have count : t.card = s.card := card_map _
  rw [overlap,count] at identity
  omega

/-- Equal real decimal blocks create a radius 10^(-k) hit at that exact lag. -/
theorem hit_of_same_block (x : ℝ) (i d k : ℕ)
    (same : radixBlock 10 i k x = radixBlock 10 (i+d) k x) :
    ∃ z : ℤ, |(10:ℝ)^i * (10^d-1) * x - z| < 1/(10:ℝ)^k := by
  let a := (10:ℝ)^i*x
  let b := (10:ℝ)^(i+d)*x
  let R := (10:ℝ)^k
  have pos : 0 < R := by dsimp [R]; positivity
  rw [radixBlock_eq_floor_fract,radixBlock_eq_floor_fract] at same
  change ⌊R*Int.fract a⌋ = ⌊R*Int.fract b⌋ at same
  have la := Int.floor_le (R*Int.fract a)
  have ua := Int.lt_floor_add_one (R*Int.fract a)
  have lb := Int.floor_le (R*Int.fract b)
  have ub := Int.lt_floor_add_one (R*Int.fract b)
  rw [same] at la ua
  refine ⟨⌊b⌋-⌊a⌋,?_⟩
  have eq : (10:ℝ)^i*(10^d-1)*x = b-a := by dsimp [a,b]; rw [pow_add]; ring
  rw [eq,Int.cast_sub,show b-a-(↑⌊b⌋-↑⌊a⌋) = Int.fract b-Int.fract a by
    simp only [Int.fract]; ring,abs_lt]
  change -(1/R) < _ ∧ _ < 1/R
  rw [←neg_div,div_lt_iff₀ pos, lt_div_iff₀ pos]
  constructor <;> linarith only [la,ua,lb,ub]

end DecimalBlocks.ShortLagShallow
