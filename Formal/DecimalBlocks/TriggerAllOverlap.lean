import Mathlib.Tactic

namespace DecimalBlocks.TriggerAllOverlap

open Matrix

abbrev State := Fin 9
abbrev Digit := Fin 10
abbrev Cell := Fin 90
abbrev Mat := Matrix State State ℤ

/-- Starting cell of the nine-cell interval forbidden by a lift and a digit. -/
def holeStart (s : State) (w : Digit) : ℕ := (9*w.val+90-10*s.val)%90

/-- Cell r,e represents a lift of the underlying input word. -/
theorem cell_geometry : ∀ (r : State) (e : Digit),
    (10*r.val+e.val)/10 = r.val ∧
    (10*r.val+e.val)%9 = (r.val+e.val)%9 := by native_decide

theorem forbidden_cell : ∀ (s : State) (w : Digit) (i : Cell),
    ((i.val+10*s.val)%90)/9 = w.val ↔ (i.val+90-holeStart s w)%90 < 9 := by
  native_decide

theorem every_hole_once : ∀ (a : Cell),
    ((Finset.univ : Finset (State × Digit)).filter (fun p => holeStart p.1 p.2 = a.val)).card = 1 :=
  by native_decide

/-- The two overlapping holes have an integer union [a,a+9+d).
Rotation by ten cells allows the starting cell a to be reduced modulo ten. -/
def overlap (a d : ℕ) : Mat := fun r c =>
  ((Finset.univ : Finset Digit).filter (fun e =>
    let i := 10*r.val + e.val
    (i < a ∨ a+9+d ≤ i) ∧ i%9 = c.val)).card

def quadraticCoeffs (a d : ℕ) : ℤ × ℤ :=
  if a = 0 ∨ 11-d ≤ a then (9, (d:ℤ)-1)
  else if a = 1 ∨ a = 10-d then (9,d)
  else (10,9+d)

/-- All nontrivial eigenvalues are caught by the displayed quadratic,
since the other possible roots of the annihilating polynomial are 0 and 1. -/
theorem overlap_annihilated : ∀ (a : Digit) (gap : Fin 8),
    let d := gap.val+1
    let M := overlap a.val d
    let b := (quadraticCoeffs a.val d).1
    let c := (quadraticCoeffs a.val d).2
    M*(M-1)*(M*M-b • M+c • (1 : Mat)) = 0 := by native_decide

theorem overlap_column_bounds : ∀ (a : Digit) (gap : Fin 8) (c : State),
    8 ≤ ∑ r, overlap a.val (gap.val+1) r c ∧
      (∑ r, overlap a.val (gap.val+1) r c) ≤ 9 := by native_decide

/-- The two adjacent nonduplicate holes used for the lower bound share
a positive eight-state block with an exit to the absorbing state zero. -/
theorem adjacent_core : ∀ r c : State,
    (r ≠ 0 → c ≠ 0 → 0 < overlap 1 1 r c) ∧
    (r = 0 → overlap 1 1 r c = if c = 0 then 1 else 0) ∧
    (r ≠ 0 → 0 < overlap 1 1 r 0) := by native_decide

/-- Distinguishing cells 1 and 10 leaves one edge starting at 0 and one
starting at 1, both ending at 1. -/
theorem adjacent_single_holes : ∀ r c : State,
    overlap 1 0 r c = overlap 1 1 r c + (if r = 1 ∧ c = 1 then 1 else 0) ∧
    overlap 2 0 r c = overlap 1 1 r c + (if r = 0 ∧ c = 1 then 1 else 0) := by
  native_decide

/-- Any real eigenvalue larger than one of an overlap matrix must be
the root of its quadratic factor.  The column sums supply the separate
Perron lower bound of eight. -/
theorem overlap_eigenvalue (a : Digit) (gap : Fin 8) (lam : ℝ) (hlam : 1 < lam)
    (v : State → ℝ) (hv : v ≠ 0)
    (heig : (overlap a.val (gap.val+1)).map (Int.castRingHom ℝ) *ᵥ v = lam • v) :
    lam^2 - ((quadraticCoeffs a.val (gap.val+1)).1 : ℝ)*lam +
      ((quadraticCoeffs a.val (gap.val+1)).2 : ℝ) = 0 := by
  let f : Mat →+* Matrix State State ℝ := (Int.castRingHom ℝ).mapMatrix
  let M := overlap a.val (gap.val+1)
  let N := f M
  let b := (quadraticCoeffs a.val (gap.val+1)).1
  let c := (quadraticCoeffs a.val (gap.val+1)).2
  have hint : M*(M-1)*(M*M-b • M+c • (1 : Mat)) = 0 := overlap_annihilated a gap
  have hpoly : N*(N-1)*(N*N-b • N+c • (1 : Matrix State State ℝ)) = 0 := by
    have h := congrArg f hint
    simpa only [map_mul, map_sub, map_one, map_add, map_zsmul, map_zero] using h
  change N *ᵥ v = lam • v at heig
  let t := lam^2-(b:ℝ)*lam+(c:ℝ)
  have hquad : (N*N-b • N+c • (1 : Matrix State State ℝ)) *ᵥ v = t • v := by
    rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, smul_mulVec_assoc, smul_mulVec_assoc,
      one_mulVec, heig, mulVec_smul, heig]
    ext i
    simp [t, smul_eq_mul, zsmul_eq_mul]
    ring
  have hlin : (N-1) *ᵥ v = (lam-1) • v := by
    rw [sub_mulVec, one_mulVec, heig, sub_smul, one_smul]
  have h := congrArg (fun A : Matrix State State ℝ => A *ᵥ v) hpoly
  dsimp only at h
  rw [← mulVec_mulVec, hquad, mulVec_smul, ← mulVec_mulVec, hlin, mulVec_smul,
    heig, zero_mulVec] at h
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  have hentry := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hentry
  rcases mul_eq_zero.mp hentry with ht | hn
  · exact ht
  · exact False.elim (((mul_ne_zero (by linarith : lam-1 ≠ 0)
        (mul_ne_zero (by linarith : lam ≠ 0) hi))) hn)

/-- The uniform Perron interval follows by summing a nonnegative eigenvector
against the column sums. -/
theorem positive_eigenvalue_bounds (a : Digit) (gap : Fin 8) (lam : ℝ)
    (v : State → ℝ) (hv : v ≠ 0) (hn : ∀ j, 0 ≤ v j)
    (heig : (overlap a.val (gap.val+1)).map (Int.castRingHom ℝ) *ᵥ v = lam • v) :
    8 ≤ lam ∧ lam ≤ 9 := by
  let M := overlap a.val (gap.val+1)
  let N := M.map (Int.castRingHom ℝ)
  change N *ᵥ v = lam • v at heig
  have col (j : State) : (8 : ℝ) ≤ ∑ i, N i j ∧ (∑ i, N i j) ≤ 9 := by
    obtain ⟨h₁,h₂⟩ := overlap_column_bounds a gap j
    change 8 ≤ ∑ i, ((M i j : ℤ) : ℝ) ∧ (∑ i, ((M i j : ℤ) : ℝ)) ≤ 9
    constructor <;> exact_mod_cast (by first | exact h₁ | exact h₂)
  have vs : 0 < ∑ j, v j := by
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    exact Finset.sum_pos' (fun i _ => hn i)
      ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hn j) (Ne.symm hj)⟩
  have total : lam * ∑ j, v j = ∑ j, (∑ i, N i j)*v j := by
    calc lam * ∑ j, v j = ∑ i, (N *ᵥ v) i := by
           rw [heig, Finset.mul_sum]; rfl
         _ = ∑ i, ∑ j, N i j * v j := rfl
         _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
  constructor
  · apply le_of_mul_le_mul_right _ vs
    rw [total, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (col j).1 (hn j))
  · apply le_of_mul_le_mul_right _ vs
    rw [total, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (col j).2 (hn j))

/-- Exact positive Perron-eigenvalue certificate at the worst nonduplicate
pair.  The existence of a nonnegative Perron vector is the standard finite
Perron–Frobenius theorem used in the note. -/
theorem extremal_root (lam : ℝ) (v : State → ℝ) (hv : v ≠ 0)
    (hn : ∀ j, 0 ≤ v j)
    (heig : (overlap 1 1).map (Int.castRingHom ℝ) *ᵥ v = lam • v) :
    lam = (9+Real.sqrt 77)/2 := by
  have hl := (positive_eigenvalue_bounds 1 0 lam v hv hn heig).1
  have h := overlap_eigenvalue 1 0 lam (by linarith) v hv heig
  norm_num [quadraticCoeffs] at h
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 77)
  have product : (2*lam-9-Real.sqrt 77)*(2*lam-9+Real.sqrt 77) = 0 := by nlinarith
  rcases mul_eq_zero.mp product with h' | h'
  · linarith
  · linarith [Real.sqrt_nonneg (77 : ℝ)]

/-- Adjacent cells straddling two descriptions of the same survivor core
have eigenvalue nine. -/
theorem duplicate_root (lam : ℝ) (v : State → ℝ) (hv : v ≠ 0)
    (hn : ∀ j, 0 ≤ v j)
    (heig : (overlap 0 1).map (Int.castRingHom ℝ) *ᵥ v = lam • v) :
    lam = 9 := by
  have hl := (positive_eigenvalue_bounds 0 0 lam v hv hn heig).1
  have h := overlap_eigenvalue 0 0 lam (by linarith) v hv heig
  norm_num [quadraticCoeffs] at h
  rcases mul_eq_zero.mp (show lam*(lam-9)=0 by nlinarith) with ht | ht <;> linarith

end DecimalBlocks.TriggerAllOverlap
