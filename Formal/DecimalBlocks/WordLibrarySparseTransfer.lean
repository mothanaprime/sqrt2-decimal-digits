import DecimalBlocks.WordLibrarySums
import DecimalBlocks.WordValue

namespace DecimalBlocks.WordLibrarySparseTransfer

open Finset WordLibrarySums

/-- Multiplicities of a signed list of positions, after coinciding positions
are combined. -/
def coeff {r m : ℕ} (J : Fin r → Fin m) (d : Fin r → ℤ) (j : Fin m) : ℤ :=
  ∑ i, if J i = j then d i else 0

theorem regroup {r m : ℕ} (J : Fin r → Fin m) (d : Fin r → ℤ) :
    ∑ i, d i * (10 : ℤ)^(J i).val = ∑ j, coeff J d j * (10 : ℤ)^j.val := by
  simp only [coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

/-- A balanced positional expansion with digits of absolute value strictly
less than the radix can vanish only formally. -/
theorem balanced10_zero {m : ℕ} (c : Fin m → ℤ) (bound : ∀ j, |c j| ≤ 9)
    (hz : ∑ j, c j * (10 : ℤ)^j.val = 0) : ∀ j, c j = 0 := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
    have split : c 0 + 10 * ∑ j : Fin m, c j.succ * (10 : ℤ)^j.val = 0 := by
      rw [Fin.sum_univ_succ] at hz
      simpa [pow_succ, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using hz
    have low := abs_le.mp (bound 0)
    have first : c 0 = 0 := by omega
    have tail : ∑ j : Fin m, c j.succ * (10 : ℤ)^j.val = 0 := by omega
    have rest : ∀ j : Fin m, c j.succ = 0 := ih (fun j => c j.succ)
      (fun j => bound j.succ) tail
    exact Fin.cases first rest

/-- Finite sparse-separation hypothesis. The bound uses the number of
uncollected terms r, independently of the prefix length m. -/
def Separated (x : ℝ) (n m r : ℕ) : Prop :=
  ∀ (J : Fin r → Fin m) (d : Fin r → ℤ), (∀ i, |d i| ≤ 9) →
    (∑ i, d i * (10 : ℤ)^(J i).val) ≠ 0 →
    ∀ z : ℤ, (9*r : ℝ)/10^n < |((∑ i, d i * (10 : ℤ)^(J i).val : ℤ) : ℝ)*x-z|

/-- Any bounded-multiplicity relation between actual prefix windows, with
fixed support length, is formal once the sparse frequencies are separated. -/
theorem window_relation_formal {x : ℝ} {n m r : ℕ} (sep : Separated x n m r)
    (J : Fin r → Fin m) (d : Fin r → ℤ)
    (small : ∀ i, |d i| ≤ 9) (nocarry : ∀ j, |coeff J d j| ≤ 9)
    (collision : (10 : ℤ)^n ∣ ∑ i, d i * cell x n (J i).val) :
    ∀ j, coeff J d j = 0 := by
  obtain ⟨z, hz⟩ := sparse_approx x n (fun i => (J i).val) d small collision
  have zero : (∑ i, d i * (10 : ℤ)^(J i).val) = 0 := by
    by_contra h
    exact (not_lt_of_ge hz) (sep J d small h z)
  exact balanced10_zero (coeff J d) nocarry ((regroup J d).symm.trans zero)

/-- The concrete four-term Sidon statement, expressed as equality of the four
index multiplicities at every position. No distinctness assumption is needed. -/
theorem four_sum_unique {x : ℝ} {n m : ℕ} (sep : Separated x n m (4+4))
    (I J : Fin 4 → Fin m)
    (collision : (∑ i, cell x n (I i).val) ≡ (∑ i, cell x n (J i).val)
        [ZMOD (10 : ℤ)^n]) :
    ∀ j, (∑ i, (if I i = j then 1 else 0 : ℤ)) =
         (∑ i, (if J i = j then 1 else 0 : ℤ)) := by
  let starts := Fin.append I J
  let signs := Fin.append (fun _ : Fin 4 => (1 : ℤ)) (fun _ : Fin 4 => (-1 : ℤ))
  have idx (i : Fin 4) : i.addNat 4 = Fin.natAdd 4 i := Fin.ext (Nat.add_comm i.val 4)
  have signs_small : ∀ i, |signs i| ≤ 9 := by
    apply Fin.addCases
    · intro i; simp only [signs, idx, Fin.append_left, Fin.append_right]; norm_num
    · intro i; simp only [signs, idx, Fin.append_left, Fin.append_right]; norm_num
  have expand (j : Fin m) : coeff starts signs j =
      (∑ i, (if I i = j then 1 else 0 : ℤ)) -
      (∑ i, (if J i = j then 1 else 0 : ℤ)) := by
    rw [coeff, Fin.sum_univ_add]
    have minus (i : Fin 4) : (if J i = j then -1 else 0 : ℤ) =
        -(if J i = j then 1 else 0) := by split <;> norm_num
    simp only [starts, signs, idx, Fin.append_left, Fin.append_right, minus,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have up (K : Fin 4 → Fin m) (j : Fin m) :
      (∑ i, (if K i = j then 1 else 0 : ℤ)) ≤ 4 := by
    calc
      _ ≤ ∑ _ : Fin 4, (1:ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        split <;> norm_num
      _ = _ := by simp
  have lo (K : Fin 4 → Fin m) (j : Fin m) :
      0 ≤ (∑ i, (if K i = j then 1 else 0 : ℤ)) := by positivity
  have no_carry (j : Fin m) : |coeff starts signs j| ≤ 9 := by
    rw [expand, abs_le]
    have := up I j
    have := up J j
    have := lo I j
    have := lo J j
    omega
  have div : (10 : ℤ)^n ∣ ∑ i, signs i * cell x n (starts i).val := by
    rw [Fin.sum_univ_add]
    simp only [starts, signs, idx, Fin.append_left, Fin.append_right, one_mul, neg_one_mul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg]
    exact Int.modEq_iff_dvd.mp collision.symm
  intro j
  exact sub_eq_zero.mp ((expand j).symm.trans (window_relation_formal sep starts signs
    signs_small no_carry div j))

/-- All actual blocks of the stream, at arbitrary starting positions. -/
noncomputable def allWords (s : DigitStream) (n : ℕ) : Finset (Fin n → Fin 10) := by
  classical
  exact univ.filter (fun w => ∃ i, wordAt s n i = w)

/-- Residues realized by pairs of windows with start distance at most H. -/
noncomputable def shortLagSums (s : DigitStream) (n H : ℕ) : Finset ℕ := by
  classical
  exact (range (10^n)).filter (fun v => ∃ (i : ℕ) (d : Fin (H+1)),
    (wordValue (wordAt s n i) + wordValue (wordAt s n (i+d.val))) % (10^n) = v)

/-- A single block of length n+H together with its lag determines the sum.
The start itself can be arbitrarily late. -/
theorem shortLagSums_card (s : DigitStream) (n H : ℕ) :
    (shortLagSums s n H).card ≤ (H+1) * (allWords s (n+H)).card := by
  classical
  let val (z : Fin (H+1) × (Fin (n+H) → Fin 10)) : ℕ :=
    (wordValue (fun j : Fin n => z.2 ⟨j.val, by omega⟩) +
     wordValue (fun j : Fin n => z.2 ⟨z.1.val+j.val, by have := z.1.isLt; omega⟩)) % (10^n)
  let samples := (univ : Finset (Fin (H+1))).product (allWords s (n+H))
  have incl : shortLagSums s n H ⊆ samples.image val := by
    intro v hv
    obtain ⟨i, d, hd⟩ := (Finset.mem_filter.mp hv).2
    apply Finset.mem_image.mpr
    refine ⟨(d, wordAt s (n+H) i), Finset.mem_product.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨mem_univ _, ⟨i, rfl⟩⟩
    · change ((wordValue (fun j : Fin n => s (i+j.val))) +
          wordValue (fun j : Fin n => s (i+d.val+j.val))) % (10^n) = v at hd
      simpa only [val, wordAt, Nat.add_assoc] using hd
  calc
    _ ≤ (samples.image val).card := card_le_card incl
    _ ≤ samples.card := card_image_le
    _ = _ := by simp [samples]

/-- An upper bound on the number of inputs landing in each target set gives
a bound on all inputs whose sums have at least three representations. -/
theorem inputs_with_three_representations {G : Type*} [DecidableEq G]
    (S : Finset G) (r : G → ℕ) (e : ℕ)
    (estimate : ∀ T ⊆ S, ∑ s ∈ T, r s ≤ e + 2*T.card) :
    ∑ s ∈ S.filter (fun s => 3 ≤ r s), r s ≤ 3*e := by
  let T := S.filter (fun s => 3 ≤ r s)
  have upper := estimate T (Finset.filter_subset _ _)
  have lower : T.card * 3 ≤ ∑ s ∈ T, r s := by
    calc
      _ = ∑ _ ∈ T, 3 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun s hs => (Finset.mem_filter.mp hs).2)
  change ∑ s ∈ T, r s ≤ 3*e
  omega

end DecimalBlocks.WordLibrarySparseTransfer
