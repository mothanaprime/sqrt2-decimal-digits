import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! Local counts for true prime-norm constellations in rational decimal runs. -/

namespace DecimalBlocks.PrimeWindowRunPrimes

open Finset

/-- One block of period shifts gives exactly its number of terms modulo a
prime dividing the repetend. -/
theorem period_sum {R : Type*} [CommSemiring R] (z : R) (h : z = 1) (n : ℕ) :
    ∑ i ∈ range n, z^i = (n : R) := by simp [h]

/-- The two abscissas where an affine line takes distinct prescribed values
are distinct whenever its slope is nonzero. -/
theorem roots_differ {K : Type*} [Field K] {a b u v : K}
    (hab : a ≠ b) (hu : u ≠ 0) : (a-v)/u ≠ (b-v)/u := by
  intro he
  have h := congrArg (fun w : K => w*u) he
  simp only [div_mul_cancel₀ _ hu] at h
  exact hab (by linear_combination h)

/-- Recording both forbidden tag offsets is a bijection, including after
restricting both to any chosen surviving set. -/
theorem local_pair_count {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (a b : K) (hab : a ≠ b) (T : Finset K) :
    ((univ : Finset (K × K)).filter (fun z =>
      z.1 ≠ 0 ∧ (a-z.2)/z.1 ∈ T ∧ (b-z.2)/z.1 ∈ T)).card =
      T.card * T.card - T.card := by
  classical
  rw [← T.offDiag_card]
  apply card_bij (fun z _ => ((a-z.2)/z.1, (b-z.2)/z.1))
  · intro z hz
    obtain ⟨hu,hx,hy⟩ := (mem_filter.mp hz).2
    exact mem_offDiag.mpr ⟨hx, hy, roots_differ hab hu⟩
  · rintro ⟨u,v⟩ hz ⟨u',v'⟩ hz' eq
    have hu : u ≠ 0 := (mem_filter.mp hz).2.1
    have hu' : u' ≠ 0 := (mem_filter.mp hz').2.1
    have x : (a-v)/u = (a-v')/u' := congrArg Prod.fst eq
    have y : (b-v)/u = (b-v')/u' := congrArg Prod.snd eq
    have hx := (div_eq_div_iff hu hu').mp x
    have hy := (div_eq_div_iff hu hu').mp y
    have he : (a-b)*(u'-u) = 0 := by linear_combination hx-hy
    have h := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hab))
    subst u'
    have hv : v = v' := by
      apply (mul_right_cancel₀ hu : ∀ {x y : K}, x*u = y*u → x=y)
      linear_combination -hx
    exact Prod.ext rfl hv
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,hd⟩ := mem_offDiag.mp hxy
    change x ≠ y at hd
    let u := (b-a)/(y-x)
    have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hd.symm)
    let v := a-u*x
    have ux : (a-v)/u = x := by
      apply (div_eq_iff hu).mpr
      dsimp [v]
      ring
    have uy : (b-v)/u = y := by
      apply (div_eq_iff hu).mpr
      dsimp [v,u]
      field_simp [sub_ne_zero.mpr hd.symm]
      ring
    refine ⟨(u,v), mem_filter.mpr ⟨mem_univ _, hu, ux ▸ hx, uy ▸ hy⟩, ?_⟩
    exact Prod.ext ux uy

/-- A nontrivial three-term progression on the three marked branches forces
one of the three ratios excluded by order or quadratic character. -/
theorem three_branch_progression {K : Type*} [Field K] (z : K) :
    (2*(0:K) = 1+z ∨ 2*(1:K) = 0+z ∨ 2*z = 0+1) ↔
      z = -1 ∨ z = 2 ∨ 2*z = 1 := by
  simp only [mul_zero, mul_one, zero_add]
  constructor
  · rintro (h|h|h)
    · left; linear_combination -h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h)
  · rintro (h|h|h)
    · left; linear_combination -h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h)

/-- Two rigid orientations of the actual rectangular pattern modulo seven. -/
theorem rectangles_seven :
    (((range 3) ×ˢ (range 2)).image
      (fun z : ℕ × ℕ => (z.1+3*z.2)%7)).card = 6 ∧
    (((range 2) ×ˢ (range 3)).image
      (fun z : ℕ × ℕ => (z.1+5*z.2)%7)).card = 6 := by decide

/-- When the period is even and prime to three the two endpoint power
orbits are opposite quadratic cosets, whose differences exhaust every
nonzero class modulo seven. -/
theorem squares_seven_sum :
    (({1,2,4} : Finset ℕ) ×ˢ ({1,2,4} : Finset ℕ)).image
      (fun z : ℕ × ℕ => (z.1+z.2)%7) = {1,2,3,4,5,6} := by decide

end DecimalBlocks.PrimeWindowRunPrimes
