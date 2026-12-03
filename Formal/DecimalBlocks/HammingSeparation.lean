import DecimalBlocks.RecurrentWords

namespace DecimalBlocks.HammingSeparation

open Finset

variable {α : Type*}

/-- For any fixed C, two different starts up to C*n eventually give
different words of length n. This is the input supplied by the
first-repetition theorem for an algebraic irrational expansion. -/
def NoEarlyRepeat (s : ℕ → α) : Prop :=
  ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ i j : ℕ, i < j → j ≤ C*n →
    ∃ t < n, s (i+t) ≠ s (j+t)

/-- Hamming distance of the two length-n windows beginning at i and j. -/
noncomputable def hamming (s : ℕ → α) (n i j : ℕ) : ℕ := by
  classical
  exact ((range n).filter fun t => s (i+t) ≠ s (j+t)).card

/-- The first K+1 disjoint blocks each contribute a different mismatch. -/
private theorem count_disjoint {s : ℕ → α} {n i j K h : ℕ} (hpos : 0 < h)
    (fits : (K+1)*h ≤ n)
    (different : ∀ a : Fin (K+1), ∃ t < h,
      s (i+a.val*h+t) ≠ s (j+a.val*h+t)) : K < hamming s n i j := by
  classical
  choose t short mismatch using different
  let f (a : Fin (K+1)) := a.val*h+t a
  have count : (univ : Finset (Fin (K+1))).card ≤
      ((range n).filter fun k => s (i+k) ≠ s (j+k)).card := by
    apply card_le_card_of_injOn f
    · intro a _
      have upper := Nat.mul_le_mul_right h (show a.val+1 ≤ K+1 from a.isLt)
      rw [Nat.succ_mul] at upper
      exact mem_filter.mpr ⟨mem_range.mpr (show f a<n by dsimp [f]; have := short a; omega),
        by simpa [f,Nat.add_assoc] using mismatch a⟩
    · intro a _ b _ eq
      have recover (u : Fin (K+1)) : f u / h = u.val := by
        dsimp [f]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (short u), zero_add]
      exact Fin.ext (by rw [←recover a,←recover b,eq])
  simpa [hamming] using count

/-- If all length-h windows in the prefix of length j+n are distinct, then
the two length-n windows at i and j differ in at least floor(n/h) places. -/
theorem hamming_of_distinct_short_windows {s : ℕ → α} {n h i j : ℕ}
    (hpos : 0<h) (ij : i<j)
    (sep : ∀ a b : ℕ, a<b → b+h≤j+n → ∃ t<h, s (a+t)≠s (b+t)) :
    n/h ≤ hamming s n i j := by
  have fits := Nat.div_mul_le_self n h
  cases eq : n/h with
  | zero => omega
  | succ K =>
    rw [eq] at fits
    apply count_disjoint hpos fits
    intro a
    have endpos := (Nat.mul_le_mul_right h (show a.val+1 ≤ K+1 from a.isLt)).trans fits
    rw [Nat.succ_mul] at endpos
    exact sep (i+a.val*h) (j+a.val*h) (by omega) (by omega)

/-- For each fixed start bound and fixed error budget, any two different
windows in that range eventually differ by more than the budget. -/
theorem hamming_separation {s : ℕ → α} (input : NoEarlyRepeat s) (C K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i j : ℕ, i<j → j≤C*n → K < hamming s n i j := by
  let D := (C+1)*(2*(K+1))
  obtain ⟨M,sep⟩ := input D
  refine ⟨max M 1*(K+1),?_⟩
  intro n big i j ij endpos
  let h := n/(K+1)
  have hbig : max M 1 ≤ h := (Nat.le_div_iff_mul_le (by omega : 0<K+1)).mpr big
  have hpos : 0 < h := by omega
  have fits : (K+1)*h ≤ n := Nat.mul_div_le _ _
  have nw : n ≤ (2*(K+1))*h := by
    have modlt := Nat.mod_lt n (by omega : 0<K+1)
    have rec := Nat.div_add_mod n (K+1)
    change (K+1)*h+n%(K+1)=n at rec
    have hp := Nat.mul_le_mul_left (K+1) hpos
    rw [Nat.mul_one] at hp
    rw [Nat.mul_assoc]
    omega
  apply count_disjoint hpos fits
  intro a
  have offset : a.val*h ≤ n := (Nat.mul_le_mul_right h a.isLt.le).trans fits
  have last : j+a.val*h ≤ D*h := by
    have bound := Nat.mul_le_mul_left (C+1) nw
    rw [←Nat.mul_assoc] at bound
    change j+a.val*h ≤ ((C+1)*(2*(K+1)))*h
    apply le_trans _ bound
    rw [Nat.succ_mul]
    omega
  exact sep h (by omega) (i+a.val*h) (j+a.val*h) (by omega) last

end DecimalBlocks.HammingSeparation
