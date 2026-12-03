import DecimalBlocks.WordSumPaths
import DecimalBlocks.WordSumCoreCount
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

namespace DecimalBlocks.WordSumCore

open Finset WordSumPaths WordLibrarySums
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def adjacent (S : Finset G) (x y : G) : Prop := y - x ∈ S

instance (S : Finset G) : DecidableRel (adjacent S) := fun _ _ => inferInstanceAs (Decidable (_ ∈ S))

theorem left_degree (S Y : Finset G) (x : G) :
    (neighbours (adjacent S) Y x).card = (S.filter (fun s => x+s∈Y)).card := by
  classical
  apply Finset.card_bij (fun y _ => y-x)
  · intro y hy
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hc, by simpa [add_comm, sub_add_cancel] using hm⟩
  · intro y _ z _ heq
    exact sub_left_inj.mp heq
  · intro s hs
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hs
    exact ⟨x+s, Finset.mem_filter.mpr ⟨hc,by simpa [adjacent,add_comm] using hm⟩,
      by abel⟩

theorem right_degree (S X : Finset G) (y : G) :
    (revNeighbours (adjacent S) X y).card = (S.filter (fun s => y-s∈X)).card := by
  classical
  apply Finset.card_bij (fun x _ => y-x)
  · intro x hx
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hc, by simpa using hm⟩
  · intro x _ z _ heq
    exact sub_right_inj.mp heq
  · intro s hs
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hs
    exact ⟨y-s, Finset.mem_filter.mpr ⟨hc,by simpa [adjacent] using hm⟩,by simp⟩

theorem all_edges (S A : Finset G) :
    edgeCount (adjacent S) A (A+S) = S.card*A.card := by
  classical
  unfold edgeCount
  have h (x : G) (hx : x ∈ A) :
      (neighbours (adjacent S) (A+S) x).card = S.card := by
    rw [left_degree, Finset.filter_true_of_mem]
    intro s hs
    exact Finset.add_mem_add hx hs
  rw [Finset.sum_congr rfl h]
  simp [mul_comm]

/-- Values of the first m actual decimal windows as residues, keeping leading zeros. -/
noncomputable def word {m : ℕ} (x : ℝ) (n : ℕ) (J : Fin m → ℕ) (i : Fin m) :
    ZMod (10^n) := cell x n (J i)

noncomputable def windows {m : ℕ} (x : ℝ) (n : ℕ) (J : Fin m → ℕ) : Finset (ZMod (10^n)) :=
  Finset.univ.image (word x n J)

theorem windows_card {m n : ℕ} (x : ℝ) (J : Fin m → ℕ)
    (hi : FourUnique x n J) : (windows x n J).card = m := by
  classical
  have hw : Function.Injective (word x n J) := by
    intro i j h
    apply cells_injective_of_four x J hi
    simpa using (ZMod.intCast_eq_intCast_iff _ _ (10^n)).mp h
  simp [windows,Finset.card_image_of_injective _ hw]

theorem windows_recover {m n : ℕ} (x : ℝ) (J : Fin m → ℕ)
    (hinj : FourUnique x n J) :
    ∀ a ∈ windows x n J, ∀ b ∈ windows x n J, ∀ c ∈ windows x n J, ∀ d ∈ windows x n J,
    ∀ A ∈ windows x n J, ∀ B ∈ windows x n J, ∀ C ∈ windows x n J, ∀ D ∈ windows x n J,
    (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) → (A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D) →
    a+b-(c+d) = A+B-(C+D) → ((a=A ∧ b=B) ∨ (a=B ∧ b=A)) := by
  classical
  intro _ ha _ hb _ hc _ hd _ hA _ hB _ hC _ hD
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hD
  intro h H e
  have h' : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by aesop
  have H' : A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D := by aesop
  have e' : (cell x n (J a) + cell x n (J b) - (cell x n (J c) + cell x n (J d))) ≡
      (cell x n (J A) + cell x n (J B) - (cell x n (J C) + cell x n (J D)))
        [ZMOD (10:ℤ)^n] := by
    have hdelta := (ZMod.intCast_eq_intCast_iff
      (cell x n (J a) + cell x n (J b) - (cell x n (J c) + cell x n (J d)))
      (cell x n (J A) + cell x n (J B) - (cell x n (J C) + cell x n (J D)))
      (10^n)).mp (by simpa [word] using e)
    simpa using hdelta
  rcases (endpoint_swaps_of_four x J hinj a b c d A B C D h' H' e').1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

/-- Counts edges into an arbitrary selected set of right vertices. -/
theorem partial_edge_bound (A Y S : Finset G) (L : ℕ)
    (recover : WordSumCoreCount.PositiveRecovery S) (large : 2*A.card < L*(L+1)) :
    edgeCount (adjacent S) A Y ≤ L*A.card + 2*Y.card := by
  by_contra! h
  obtain ⟨X,hXA,Z,_,hne,hl,hr⟩ := prune_core (adjacent S) L 2 A Y h
  simp_rw [left_degree] at hl
  simp_rw [right_degree] at hr
  have step := WordSumCoreCount.core_count X Z S L hne hl hr recover
  have hX := Finset.card_le_card hXA
  omega

/-- The finite four-walk inequality for arbitrary finite summands. -/
theorem sumset_bound (A S : Finset G) (L : ℕ) (recover : WordSumCoreCount.PositiveRecovery S)
    (large : 2*A.card < L*(L+1)) : S.card*A.card ≤ 2*(A+S).card + L*A.card := by
  have e := partial_edge_bound A (A+S) S L recover large
  rwa [all_edges,add_comm (L*A.card)] at e

/-- In particular A can be the full decimal word library, or any finite
portion already containing all indicated windows. -/
theorem decimal_sumset_bound {m n : ℕ} (x : ℝ) (J : Fin m → ℕ)
    (A : Finset (ZMod (10^n))) (contain : windows x n J ⊆ A)
    (four : FourUnique x n J) (L : ℕ) (large : 2*A.card < L*(L+1)) :
    m*A.card ≤ 2*(A+A).card + L*A.card := by
  have e := sumset_bound A (windows x n J) L (windows_recover x J four) large
  rw [windows_card x J four] at e
  have le := Finset.card_le_card (Finset.add_subset_add (Subset.rfl : A ⊆ A) contain)
  omega

theorem sqrt_two_sumset_bound {m n : ℕ} (fits : 36*m*10^m < 10^n)
    (A : Finset (ZMod (10^n))) (contain : windows (Real.sqrt 2) n (fun i : Fin m => i.val) ⊆ A)
    (L : ℕ) (large : 2*A.card < L*(L+1)) : m*A.card ≤ 2*(A+A).card + L*A.card :=
  decimal_sumset_bound _ _ A contain (four_of_box (sqrt_two_prefix_injective m n fits)) L large

theorem sparse_sumset_bound {m n : ℕ} {x : ℝ}
    (sep : WordLibrarySparseTransfer.Separated x n m (4+4))
    (A : Finset (ZMod (10^n))) (contain : windows x n (fun i : Fin m => i.val) ⊆ A)
    (L : ℕ) (large : 2*A.card < L*(L+1)) : m*A.card ≤ 2*(A+A).card + L*A.card :=
  decimal_sumset_bound _ _ A contain (four_of_separated sep) L large

/-- All residues actually read by sliding an n-digit window along x. -/
noncomputable def fullLibrary (x : ℝ) (n : ℕ) : Finset (ZMod (10^n)) := by
  classical
  exact univ.filter fun a => ∃ j : ℕ, (cell x n j : ZMod (10^n)) = a

theorem windows_subset_full {m n : ℕ} (x : ℝ) (J : Fin m → ℕ) :
    windows x n J ⊆ fullLibrary x n := by
  classical
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,J i,rfl⟩

theorem sqrt_two_full_bound {m n : ℕ} (fits : 36*m*10^m < 10^n)
    (L : ℕ) (large : 2*(fullLibrary (Real.sqrt 2) n).card < L*(L+1)) :
    m*(fullLibrary (Real.sqrt 2) n).card ≤
      2*(fullLibrary (Real.sqrt 2) n + fullLibrary (Real.sqrt 2) n).card +
        L*(fullLibrary (Real.sqrt 2) n).card :=
  sqrt_two_sumset_bound fits _ (windows_subset_full _ _) L large

theorem sparse_full_bound {m n : ℕ} {x : ℝ}
    (sep : WordLibrarySparseTransfer.Separated x n m (4+4))
    (L : ℕ) (large : 2*(fullLibrary x n).card < L*(L+1)) :
    m*(fullLibrary x n).card ≤
      2*(fullLibrary x n + fullLibrary x n).card + L*(fullLibrary x n).card :=
  sparse_sumset_bound sep _ (windows_subset_full _ _) L large

end DecimalBlocks.WordSumCore
