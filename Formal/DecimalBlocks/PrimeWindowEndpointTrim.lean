import DecimalBlocks.PrimeWindowBlockPeriodHeight
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowEndpointTrim

/-- One approximation at the last physical endpoint controls an earlier
endpoint by the full intervening decimal scale. -/
theorem retained_accuracy {x z : ℝ} {E F D H : ℕ}
    (room : E+D+H ≤ F) (last : |(10:ℝ)^F*(x-z)| ≤ (10:ℝ)^D) :
    |(10:ℝ)^E*(x-z)| ≤ 1/(10:ℝ)^H := by
  have mono : (10:ℝ)^(D+(E+H)) ≤ 10^F :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have pD : 0 < (10:ℝ)^D := by positivity
  have pH : 0 < (10:ℝ)^H := by positivity
  have prod : (10:ℝ)^D*(|(10:ℝ)^E*(x-z)| * (10:ℝ)^H) ≤ (10:ℝ)^D*1 := by
    calc
      _ = (10:ℝ)^(D+(E+H))* |x-z| := by
        simp only [pow_add, abs_mul, abs_of_pos (pow_pos (by norm_num : (0:ℝ)<10) E)]
        ring
      _ ≤ (10:ℝ)^F* |x-z| := mul_le_mul_of_nonneg_right mono (abs_nonneg _)
      _ = |(10:ℝ)^F*(x-z)| := by rw [abs_mul, abs_of_pos (pow_pos (by norm_num : (0:ℝ)<10) F)]
      _ ≤ _ := by simpa using last
  exact (le_div_iff₀ pH).mpr (le_of_mul_le_mul_left prod pD)

/-- Deleted starts at lag `d` occupy only the last `T` possible endpoints.
Truncated subtraction also covers a short initial block with `F < d+T`. -/
theorem removed_start_interval {i d F T : ℕ} (end_le : i+d ≤ F)
    (removed : F < i+d+T) : F-(d+T) ≤ i ∧ i ≤ F-d ∧ F-d ≤ (F-(d+T))+T := by
  omega

/-- Index by distance backward from the shared last endpoint, so the packing
works for a separate lag even if its last actual row is earlier than `F`. -/
theorem removed_count (starts : Finset ℕ) {d F T k : ℕ} (hk : 0<k)
    (end_le : ∀ i ∈ starts, i+d≤F)
    (spacing : ∀ i ∈ starts, ∀ j ∈ starts, i<j → i+k≤j) :
    (starts.filter (fun i => F < i+d+T)).card ≤ 1+T/k := by
  let deleted := starts.filter (fun i => F < i+d+T)
  let cell (i : ℕ) := (F-(i+d))/k
  have land : ∀ i ∈ deleted, cell i ∈ Finset.range (1+T/k) := by
    intro i hi
    have rem := (Finset.mem_filter.mp hi).2
    have h : F-(i+d) ≤ T := by omega
    have bound : (F-(i+d))/k ≤ T/k := Nat.div_le_div_right h
    exact Finset.mem_range.mpr (by dsimp [cell]; omega)
  have inject : (deleted : Set ℕ).InjOn cell := by
    intro i hi j hj h
    obtain ⟨is,_⟩ := Finset.mem_filter.mp hi
    obtain ⟨js,_⟩ := Finset.mem_filter.mp hj
    have ie := end_le i is
    have je := end_le j js
    dsimp [cell] at h
    rcases lt_trichotomy i j with lt | eq | gt
    · have hs := spacing i is j js lt
      have near := PrimeWindowBlockPeriodHeight.same_time_cell hk h.symm
      omega
    · exact eq
    · have hs := spacing j js i is gt
      have near := PrimeWindowBlockPeriodHeight.same_time_cell hk h
      omega
  simpa [deleted] using Finset.card_le_card_of_injOn cell land inject

/-- The center and terminal endpoint are shared by all labels in the block.
Only the deleted rows are charged per label, while all others gain `H` digits. -/
theorem trim_block (labels : Finset ℕ) (starts : ℕ → Finset ℕ)
    {q k F D H : ℕ} {x z : ℝ} (hk : 0<k)
    (last : |(10:ℝ)^F*(x-z)| ≤ (10:ℝ)^D)
    (end_le : ∀ t ∈ labels, ∀ i ∈ starts t, i+q*t ≤ F)
    (spacing : ∀ t ∈ labels, ∀ i ∈ starts t, ∀ j ∈ starts t, i<j → i+k≤j) :
    (∀ t ∈ labels, ∀ i ∈ starts t, i+q*t+D+H ≤ F →
      |(10:ℝ)^(i+q*t)*(x-z)| ≤ 1/(10:ℝ)^H) ∧
    (∑ t ∈ labels, ((starts t).filter (fun i => F < i+q*t+(D+H))).card)
      ≤ labels.card*(1+(D+H)/k) := by
  constructor
  · intro t _ i _ room
    exact retained_accuracy room last
  · calc
      _ ≤ ∑ _t ∈ labels, (1+(D+H)/k) := by
        exact Finset.sum_le_sum fun t ht => removed_count (starts t) hk (end_le t ht) (spacing t ht)
      _ = _ := by simp

end DecimalBlocks.PrimeWindowEndpointTrim
