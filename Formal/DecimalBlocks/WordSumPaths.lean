import DecimalBlocks.WordLibrarySparseTransfer

namespace DecimalBlocks.WordSumPaths

open Finset WordLibrarySums

private def hits {ι : Type*} [DecidableEq ι] (a b r : ι) : ℕ :=
  (if r = a then 1 else 0) + (if r = b then 1 else 0)

private theorem hits_le {ι : Type*} [DecidableEq ι] (a b r : ι) : hits a b r ≤ 2 := by
  simp only [hits]; split_ifs <;> decide

private def mix {ι : Type*} [DecidableEq ι] (a b c d r : ι) : Fin 10 :=
  ⟨hits a b r + hits c d r, by have := hits_le a b r; have := hits_le c d r; omega⟩

private theorem sum_hits {m : ℕ} (W : Fin m → ℤ) (a b : Fin m) :
    (∑ i, (hits a b i : ℤ) * W i) = W a + W b := by
  simp [hits, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem sum_mix {m : ℕ} (W : Fin m → ℤ) (a b c d : Fin m) :
    (∑ i, ((mix a b c d i).val : ℤ) * W i) = W a + W b + (W c + W d) := by
  simp [mix, add_mul, Finset.sum_add_distrib, sum_hits]

private theorem disjoint_hits {ι : Type*} [DecidableEq ι] {a b c d : ι}
    (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) (i : ι) :
    hits a b i = 0 ∨ hits c d i = 0 := by
  by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp_all [hits]

private theorem pair_eq {ι : Type*} [DecidableEq ι] {a b c d : ι}
    (h : ∀ i, hits a b i = hits c d i) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha := h a
  have hb := h b
  have hc := h c
  have hd := h d
  clear h
  by_cases h1 : a = c <;> by_cases h2 : b = d <;>
    by_cases h3 : a = d <;> by_cases h4 : b = c <;>
    by_cases h5 : a = b <;> by_cases h6 : c = d <;>
    simp_all [hits]

/-- Equality of two modular sums, each with exactly four occurrences, determines
the multiplicity of each window. This condition allows more than n windows. -/
def FourUnique {m : ℕ} (x : ℝ) (n : ℕ) (J : Fin m → ℕ) : Prop :=
  ∀ a b c d A B C D : Fin m,
    residue x n J (mix a b c d) = residue x n J (mix A B C D) →
    mix a b c d = mix A B C D

theorem four_of_box {m n : ℕ} {x : ℝ} {J : Fin m → ℕ}
    (hi : Function.Injective (residue x n J)) : FourUnique x n J :=
  fun _ _ _ _ _ _ _ _ heq => hi heq

/-- Links the sparse approximation of at most eight powers to the exact finite
condition used by the path count. -/
theorem four_of_separated {m n : ℕ} {x : ℝ}
    (sep : WordLibrarySparseTransfer.Separated x n m (4+4)) :
    FourUnique x n (fun i : Fin m => i.val) := by
  intro a b c d A B C D e
  unfold residue at e
  rw [sum_mix, sum_mix] at e
  have coll : (∑ i, cell x n ((![a,b,c,d] : Fin 4 → Fin m) i).val) ≡
      (∑ i, cell x n ((![A,B,C,D] : Fin 4 → Fin m) i).val) [ZMOD (10:ℤ)^n] := by
    simpa [Fin.sum_univ_four,Int.ModEq,add_assoc] using e
  have eq := WordLibrarySparseTransfer.four_sum_unique sep _ _ coll
  funext i
  apply Fin.ext
  have hi := eq i
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hi
  change hits a b i + hits c d i = hits A B i + hits C D i
  unfold hits
  push_cast at hi ⊢
  exact_mod_cast (by simpa [Fin.sum_univ_four, add_assoc, eq_comm] using hi :
    ((if i=a then 1 else 0 : ℤ)+(if i=b then 1 else 0))+((if i=c then 1 else 0)+(if i=d then 1 else 0)) =
    ((if i=A then 1 else 0)+(if i=B then 1 else 0))+((if i=C then 1 else 0)+(if i=D then 1 else 0)))

theorem cells_injective_of_four {m n : ℕ} (x : ℝ) (J : Fin m → ℕ)
    (hi : FourUnique x n J) (i j : Fin m)
    (e : cell x n (J i) ≡ cell x n (J j) [ZMOD (10:ℤ)^n]) : i = j := by
  have hsum : residue x n J (mix i i i i) = residue x n J (mix j j j j) := by
    unfold residue
    rw [sum_mix, sum_mix]
    exact (e.add e).add (e.add e)
  have eq := congrArg Fin.val (congrFun (hi i i i i j j j j hsum) i)
  by_contra h
  simp [mix,hits,h] at eq

/-- Two four-edge paths with disjoint positive/negative colours and a common
endpoint have identical positive and negative colour pairs up to swapping.
The hypothesis is the actual modular decimal-box injectivity. -/
theorem endpoint_swaps_of_four {m n : ℕ} (x : ℝ) (J : Fin m → ℕ)
    (hinj : FourUnique x n J)
    (a b c d A B C D : Fin m)
    (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (H : A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D)
    (e : (cell x n (J a) + cell x n (J b) - (cell x n (J c) + cell x n (J d))) ≡
      (cell x n (J A) + cell x n (J B) - (cell x n (J C) + cell x n (J D)))
      [ZMOD (10:ℤ)^n]) :
    ((a = A ∧ b = B) ∨ (a = B ∧ b = A)) ∧
    ((c = C ∧ d = D) ∨ (c = D ∧ d = C)) := by
  have cross : residue x n J (mix a b C D) = residue x n J (mix A B c d) := by
    unfold residue
    rw [sum_mix, sum_mix]
    apply Int.modEq_iff_dvd.mpr
    convert Int.modEq_iff_dvd.mp e using 1
    ring
  have profiles := hinj a b C D A B c d cross
  have matchCounts (i : Fin m) : hits a b i = hits A B i ∧ hits c d i = hits C D i := by
    have hi := congrArg Fin.val (congrFun profiles i)
    change hits a b i + hits C D i = hits A B i + hits c d i at hi
    rcases disjoint_hits h i with u|u <;> rcases disjoint_hits H i with v|v <;> omega
  exact ⟨pair_eq (fun i => (matchCounts i).1), pair_eq (fun i => (matchCounts i).2)⟩

theorem endpoint_swaps {m n : ℕ} (x : ℝ) (J : Fin m → ℕ)
    (hinj : Function.Injective (residue x n J))
    (a b c d A B C D : Fin m)
    (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (H : A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D)
    (e : (cell x n (J a) + cell x n (J b) - (cell x n (J c) + cell x n (J d))) ≡
      (cell x n (J A) + cell x n (J B) - (cell x n (J C) + cell x n (J D)))
      [ZMOD (10:ℤ)^n]) :
    ((a = A ∧ b = B) ∨ (a = B ∧ b = A)) ∧
    ((c = C ∧ d = D) ∨ (c = D ∧ d = C)) :=
  endpoint_swaps_of_four x J (four_of_box hinj) a b c d A B C D h H e

/-- Specialization with no independence assumption; the nonzero quadratic norm
certifies the independence of the first m actual words. -/
theorem sqrt_two_endpoint_swaps {m n : ℕ} (fits : 36*m*10^m < 10^n)
    (a b c d A B C D : Fin m)
    (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (H : A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D)
    (e : (cell (Real.sqrt 2) n a.val + cell (Real.sqrt 2) n b.val -
        (cell (Real.sqrt 2) n c.val + cell (Real.sqrt 2) n d.val)) ≡
      (cell (Real.sqrt 2) n A.val + cell (Real.sqrt 2) n B.val -
        (cell (Real.sqrt 2) n C.val + cell (Real.sqrt 2) n D.val))
      [ZMOD (10:ℤ)^n]) :
    ((a = A ∧ b = B) ∨ (a = B ∧ b = A)) ∧
    ((c = C ∧ d = D) ∨ (c = D ∧ d = C)) :=
  endpoint_swaps _ (fun i => i.val) (sqrt_two_prefix_injective m n fits)
    a b c d A B C D h H e

section Core

variable {α β : Type*} [DecidableEq α] [DecidableEq β] (R : α → β → Prop)
variable [DecidableRel R]

def neighbours (Y : Finset β) (a : α) : Finset β := Y.filter (R a)

def revNeighbours (X : Finset α) (b : β) : Finset α := X.filter (fun a => R a b)

def edgeCount (X : Finset α) (Y : Finset β) : ℕ :=
  ∑ a ∈ X, (neighbours R Y a).card

omit [DecidableEq α] [DecidableEq β] in
theorem edgeCount_columns (X : Finset α) (Y : Finset β) :
    edgeCount R X Y = ∑ b ∈ Y, (revNeighbours R X b).card := by
  simp only [edgeCount, neighbours, revNeighbours, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

/-- Delete low-degree vertices until all remaining left degrees exceed L and
all right degrees exceed U. The conclusion includes a surviving left vertex. -/
theorem prune_core (L U : ℕ) (A : Finset α) (B : Finset β)
    (dense : L*A.card + U*B.card < edgeCount R A B) :
    ∃ X ⊆ A, ∃ Y ⊆ B, X.Nonempty ∧
      (∀ a ∈ X, L < (neighbours R Y a).card) ∧
      (∀ b ∈ Y, U < (revNeighbours R X b).card) := by
  classical
  generalize hh : A.card + B.card = k
  induction k using Nat.strong_induction_on generalizing A B with
  | h k ih =>
    by_cases lowLeft : ∃ a ∈ A, (neighbours R B a).card ≤ L
    · obtain ⟨a,ha,hle⟩ := lowLeft
      have hA := Finset.card_erase_add_one ha
      have he : edgeCount R (A.erase a) B + (neighbours R B a).card =
          edgeCount R A B := Finset.sum_erase_add _ _ ha
      rw [← hA, Nat.mul_add, Nat.mul_one, ← he] at dense
      obtain ⟨X,hX,Y,hY,hc⟩ := ih ((A.erase a).card+B.card) (by omega)
        (A.erase a) B (by omega) rfl
      exact ⟨X, hX.trans (Finset.erase_subset _ _), Y, hY,hc⟩
    by_cases lowRight : ∃ b ∈ B, (revNeighbours R A b).card ≤ U
    · obtain ⟨b,hb,hle⟩ := lowRight
      have hB := Finset.card_erase_add_one hb
      have he : edgeCount R A (B.erase b) + (revNeighbours R A b).card =
          edgeCount R A B := by
        rw [edgeCount_columns,edgeCount_columns]
        exact Finset.sum_erase_add _ _ hb
      rw [← hB, Nat.mul_add, Nat.mul_one, ← he] at dense
      obtain ⟨X,hX,Y,hY,hc⟩ := ih (A.card+(B.erase b).card) (by omega)
        A (B.erase b) (by omega) rfl
      exact ⟨X,hX,Y,hY.trans (Finset.erase_subset _ _),hc⟩
    refine ⟨A,Subset.rfl,B,Subset.rfl,?_,?_,?_⟩
    · by_contra hA
      rw [Finset.not_nonempty_iff_eq_empty.mp hA] at dense
      simp [edgeCount] at dense
    · intro a ha; by_contra! h; exact lowLeft ⟨a,ha,h⟩
    · intro b hb; by_contra! h; exact lowRight ⟨b,hb,h⟩

end Core

end DecimalBlocks.WordSumPaths
