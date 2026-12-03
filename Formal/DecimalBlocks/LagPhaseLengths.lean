import Mathlib.Tactic

/-! Extrema of block lengths with a common modulus. A free block may receive
any number of extra copies of the modulus. All other blocks stay fixed. -/

namespace DecimalBlocks.LagPhaseLengths

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each entry of `z` counts extra copies of the modulus in that block. -/
def Supported (free : Finset ι) (z : ι → ℕ) : Prop :=
  ∀ i, i ∉ free → z i = 0

def lengthOn (s : Finset ι) (a : ι → ℕ) (m : ℕ) (z : ι → ℕ) : ℕ :=
  ∑ i ∈ s, (a i + m * z i)

omit [Fintype ι] [DecidableEq ι] in
theorem lengthOn_eq (s : Finset ι) (a z : ι → ℕ) (m : ℕ) :
    lengthOn s a m z = (∑ i ∈ s, a i) + m * ∑ i ∈ s, z i := by
  simp [lengthOn, Finset.sum_add_distrib, Finset.mul_sum]

private def atOne (i : ι) (k : ℕ) : ι → ℕ := fun j => if i = j then k else 0

omit [Fintype ι] in
private theorem sum_atOne (s : Finset ι) (i : ι) (k : ℕ) :
    ∑ j ∈ s, atOne i k j = if i ∈ s then k else 0 := by
  simp [atOne]

omit [Fintype ι] in
private theorem supported_atOne {free : Finset ι} {i : ι} (hi : i ∈ free) (k : ℕ) :
    Supported free (atOne i k) := by
  intro j hj
  have hne : i ≠ j := fun h => hj (h ▸ hi)
  simp [atOne, hne]

/-- Feasible totals, including the exceptional case with no free block. -/
theorem feasible_total_iff (free : Finset ι) (a : ι → ℕ) (m d : ℕ) :
    (∃ z, Supported free z ∧ lengthOn univ a m z = d) ↔
    ∃ t : ℕ, d = (∑ i, a i) + m*t ∧ (t = 0 ∨ free.Nonempty) := by
  constructor
  · rintro ⟨z, hz, hd⟩
    refine ⟨∑ i, z i, ?_, ?_⟩
    · simpa [lengthOn_eq] using hd.symm
    · by_cases hf : free.Nonempty
      · exact Or.inr hf
      · left
        exact Finset.sum_eq_zero (fun i _ => hz i (fun hi => hf ⟨i,hi⟩))
  · rintro ⟨t, rfl, ht | ⟨i,hi⟩⟩
    · subst t
      exact ⟨fun _ => 0, (fun _ _ => rfl), by simp [lengthOn_eq]⟩
    · exact ⟨atOne i t, supported_atOne hi t, by simp [lengthOn_eq, sum_atOne]⟩

omit [DecidableEq ι] in
private theorem subset_mass_le (s : Finset ι) (z : ι → ℕ) :
    ∑ i ∈ s, z i ≤ ∑ i, z i :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ s)

/-- A free index in the measured set attains the upper bound by taking all
the slack. Without such an index the base length is the only possible value. -/
theorem greatest_length (s free : Finset ι) (a : ι → ℕ) (m t : ℕ)
    (available : t = 0 ∨ free.Nonempty) :
    IsGreatest {x | ∃ z, Supported free z ∧ (∑ i, z i) = t ∧ lengthOn s a m z = x}
      ((∑ i ∈ s, a i) + m * (if (s ∩ free).Nonempty then t else 0)) := by
  classical
  by_cases has : (s ∩ free).Nonempty
  · simp only [if_pos has]
    obtain ⟨i,hi⟩ := has
    obtain ⟨his,hif⟩ := Finset.mem_inter.mp hi
    refine ⟨⟨atOne i t, supported_atOne hif t, by simp [sum_atOne], ?_⟩, ?_⟩
    · simp [lengthOn_eq, sum_atOne, his]
    · rintro x ⟨z, _, hsum, rfl⟩
      rw [lengthOn_eq, ← hsum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (subset_mass_le s z)) _
  · simp only [if_neg has, Nat.mul_zero, Nat.add_zero]
    have fixed (z : ι → ℕ) (hz : Supported free z) : lengthOn s a m z = ∑ i ∈ s, a i := by
      have hzero : ∑ i ∈ s, z i = 0 := Finset.sum_eq_zero
        (fun i hi => hz i (fun hif => has ⟨i, Finset.mem_inter.mpr ⟨hi,hif⟩⟩))
      simp [lengthOn_eq, hzero]
    constructor
    · rcases available with rfl | ⟨i,hi⟩
      · exact ⟨fun _ => 0, (fun _ _ => rfl), by simp, by simp [lengthOn]⟩
      · exact ⟨atOne i t, supported_atOne hi t, by simp [sum_atOne],
          fixed _ (supported_atOne hi t)⟩
    · rintro _ ⟨z, hz, _, rfl⟩
      exact (fixed _ hz).le

/-- If both sides contain a free block, every possible split of the slack
is attained. Thus the feasible lengths on `s` fill an arithmetic progression. -/
theorem split_slack {s free : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∉ s)
    (hif : i ∈ free) (hjf : j ∈ free) (a : ι → ℕ) (m k l : ℕ) :
    ∃ z, Supported free z ∧ (∑ b, z b) = k+l ∧
      lengthOn s a m z = (∑ b ∈ s, a b) + m*k := by
  refine ⟨fun b => atOne i k b + atOne j l b, ?_, ?_, ?_⟩
  · intro b hb
    simp [supported_atOne hif k b hb, supported_atOne hjf l b hb]
  · simp [Finset.sum_add_distrib, sum_atOne]
  · simp [lengthOn_eq, Finset.sum_add_distrib, sum_atOne, hi, hj]

/-- At a fixed feasible total the greatest length is constant if all measured
blocks are fixed. Otherwise it is the total less the base length of the rest. -/
theorem greatest_at_total (s free : Finset ι) (a : ι → ℕ) {m d t : ℕ}
    (hm : 0 < m) (hd : d = (∑ i, a i) + m*t) (available : t = 0 ∨ free.Nonempty) :
    IsGreatest {x | ∃ z, Supported free z ∧ lengthOn univ a m z = d ∧ lengthOn s a m z = x}
      (if (s ∩ free).Nonempty then d - ((∑ i, a i) - ∑ i ∈ s, a i) else ∑ i ∈ s, a i) := by
  classical
  have budget (z : ι → ℕ) : lengthOn univ a m z = d ↔ (∑ i, z i) = t := by
    rw [hd, lengthOn_eq]
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)
    · intro h
      rw [h]
  simp_rw [budget]
  have hbase := subset_mass_le s a
  convert greatest_length s free a m t available using 1
  split_ifs <;> omega

/-- All blocks up to and including a given ordered index. -/
def initial [LinearOrder ι] (j : ι) : Finset ι := univ.filter (fun b => b ≤ j)

/-- One configuration attains every prefix maximum simultaneously by putting
the entire budget at the first free index. -/
theorem simultaneous_prefix_maxima [LinearOrder ι] (free : Finset ι) (hf : free.Nonempty)
    (a : ι → ℕ) (m t : ℕ) :
    ∃ z, Supported free z ∧ (∑ b, z b) = t ∧ ∀ j,
      IsGreatest {x | ∃ w, Supported free w ∧ (∑ b, w b) = t ∧ lengthOn (initial j) a m w = x}
        (lengthOn (initial j) a m z) := by
  classical
  let i := free.min' hf
  have hif : i ∈ free := free.min'_mem hf
  refine ⟨atOne i t, supported_atOne hif t, by simp [sum_atOne], ?_⟩
  intro j
  have test : ((initial j ∩ free).Nonempty) ↔ i ∈ initial j := by
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨hbj, hbf⟩ := Finset.mem_inter.mp hb
      have hb' : b ≤ j := (Finset.mem_filter.mp hbj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (free.min'_le b hbf).trans hb'⟩
    · intro hij
      exact ⟨i, Finset.mem_inter.mpr ⟨hij, hif⟩⟩
  have attained : lengthOn (initial j) a m (atOne i t) =
      (∑ b ∈ initial j, a b) + m * (if (initial j ∩ free).Nonempty then t else 0) := by
    rw [lengthOn_eq, sum_atOne]
    simp only [test]
  rw [attained]
  exact greatest_length (initial j) free a m t (Or.inr hf)

/-- Among finitely many patterns in a surviving residue class, the least
suffix cost eventually beats all the competing constant prefix lengths. -/
theorem greatest_among_patterns (constants gaps : Finset ℕ) (hg : gaps.Nonempty)
    (d : ℕ) (large : ∀ c ∈ constants, c + gaps.min' hg ≤ d) :
    IsGreatest {n | n ∈ constants ∨ ∃ g ∈ gaps, d - g = n} (d - gaps.min' hg) := by
  constructor
  · exact Or.inr ⟨gaps.min' hg, gaps.min'_mem hg, rfl⟩
  · rintro n (hc | ⟨g, hg', rfl⟩)
    · have := large n hc
      omega
    · exact Nat.sub_le_sub_left (gaps.min'_le g hg') d

end DecimalBlocks.LagPhaseLengths
