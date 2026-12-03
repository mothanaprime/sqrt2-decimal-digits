import DecimalBlocks.AperiodicReal
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Sqrt

namespace DecimalBlocks

/-- Values attained at arbitrarily late indices in a finite alphabet. -/
noncomputable def recurrentValues {A : Type*} [Fintype A] (f : ℕ → A) : Finset A := by
  classical
  exact Finset.univ.filter fun a => ∀ N, ∃ n ≥ N, f n = a

private theorem mem_recurrent {A : Type*} [Fintype A] {f : ℕ → A} {a : A} :
    a ∈ recurrentValues f ↔ ∀ N, ∃ n ≥ N, f n = a := by
  classical
  simp [recurrentValues]

private theorem recurrent_cutoff {A : Type*} [Fintype A] (f : ℕ → A) :
    ∃ N, ∀ n ≥ N, f n ∈ recurrentValues f := by
  classical
  have cut (a : A) : ∃ t, ∀ n ≥ t, f n = a → a ∈ recurrentValues f := by
    by_cases h : a ∈ recurrentValues f
    · exact ⟨0, fun _ _ _ => h⟩
    · have h' := mt mem_recurrent.mpr h
      push_neg at h'
      obtain ⟨t, ht⟩ := h'
      exact ⟨t, fun n hn eq => False.elim (ht n hn eq)⟩
  choose cutPoint hcut using cut
  refine ⟨Finset.univ.sup cutPoint, fun n hn => ?_⟩
  exact hcut (f n) n (le_trans (Finset.le_sup (f := cutPoint) (Finset.mem_univ _)) hn) rfl

abbrev DigitStream := ℕ → Fin 10
def wordAt (s : DigitStream) (k n : ℕ) (j : Fin k) : Fin 10 := s (n+j.val)
noncomputable def recurrentWords (s : DigitStream) (k : ℕ) := recurrentValues (wordAt s k)
private def dropLast {k : ℕ} (u : Fin (k+1) → Fin 10) (j : Fin k) := u j.castSucc

private theorem eq_image (s : DigitStream) (k : ℕ) :
    (recurrentWords s (k+1)).image dropLast = recurrentWords s k := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    apply mem_recurrent.mpr
    intro N
    obtain ⟨n,hn,he⟩ := mem_recurrent.mp hu N
    exact ⟨n,hn,congrArg dropLast he⟩
  · intro ha
    obtain ⟨K,hK⟩ := recurrent_cutoff (wordAt s (k+1))
    obtain ⟨n,hn,he⟩ := mem_recurrent.mp ha K
    exact Finset.mem_image.mpr ⟨_,hK n hn,he⟩

/-- Recurrent word counts grow strictly for streams with no eventual period. -/
theorem recurrentWords_strict (s : DigitStream)
    (aper : ¬∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, s (n+p) = s n) (k : ℕ) :
    (recurrentWords s k).card < (recurrentWords s (k+1)).card := by
  classical
  by_contra! bad
  have eqcard : ((recurrentWords s (k+1)).image dropLast).card =
      (recurrentWords s (k+1)).card := le_antisymm Finset.card_image_le (by
        rw [eq_image]; exact bad)
  have inject := Finset.injOn_of_card_image_eq eqcard
  obtain ⟨K,hK⟩ := recurrent_cutoff (wordAt s (k+1))
  obtain ⟨T,hT⟩ := recurrent_cutoff (wordAt s k)
  let u := max K T
  obtain ⟨v,hv,he⟩ := mem_recurrent.mp (hT u (le_max_right ..)) (u+1)
  let p := v-u
  have huv : u+p=v := Nat.add_sub_of_le (by omega)
  have equal (j : ℕ) : wordAt s k (u+j+p) = wordAt s k (u+j) := by
    induction j with
    | zero => simpa [huv] using he
    | succ j ih =>
      have full : wordAt s (k+1) (u+j+p) = wordAt s (k+1) (u+j) :=
        inject (hK _ (by dsimp [u]; omega)) (hK _ (by dsimp [u]; omega)) ih
      funext i
      simpa [wordAt, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using congrFun full i.succ
  apply aper
  refine ⟨u,p,by dsimp [p]; omega,?_⟩
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have full : wordAt s (k+1) (u+j+p) = wordAt s (k+1) (u+j) :=
    inject (hK _ (by dsimp [u]; omega)) (hK _ (by dsimp [u]; omega)) (equal j)
  simpa [wordAt] using congrFun full 0

/-- The first digit is indexed by zero. A word is a function on Fin k, including leading zeroes. -/
noncomputable def realDigitStream (x : ℝ) : DigitStream :=
  fun n => ⟨decimalDigit x n, Nat.mod_lt _ (by decide : 0 < 10)⟩

theorem recurrentWords_lower (x : ℝ) (hx : 0 ≤ x) (irr : Irrational x) (k : ℕ) :
    k+1 ≤ (recurrentWords (realDigitStream x) k).card := by
  have aper : ¬∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, realDigitStream x (n+p) = realDigitStream x n := by
    rintro ⟨N,p,hp,h⟩
    exact not_irrational_of_eventuallyPeriodic_decimalDigit hx
      ⟨N,p,hp,fun n hn => congrArg Fin.val (h n hn)⟩ irr
  induction k with
  | zero =>
    obtain ⟨K,h⟩ := recurrent_cutoff (wordAt (realDigitStream x) 0)
    exact Finset.card_pos.mpr ⟨_,h K le_rfl⟩
  | succ k ih => have := recurrentWords_strict _ aper k; omega

theorem sqrt_two_recurrentWords (k : ℕ) :
    k+1 ≤ (recurrentWords (realDigitStream (Real.sqrt 2)) k).card :=
  recurrentWords_lower _ (Real.sqrt_nonneg _) irrational_sqrt_two k

end DecimalBlocks
