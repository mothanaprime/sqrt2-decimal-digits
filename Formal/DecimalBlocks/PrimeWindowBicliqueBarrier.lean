import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowBicliqueBarrier

open Finset

/-- All four edges use precisely the same potential on a shared physical vertex. -/
theorem rectangular_cycle {A : Type*} [AddCommGroup A] (x y u v : A) :
    (u-x)-(v-x)-(u-y)+(v-y)=0 := by abel

/-- Congruent vertex denominators give exact divisibility of every edge,
while the difference of the two numerator classes passes to the edge. -/
theorem edge_residues {m x y u v a b : ℤ} (hx : m ∣ x-a) (hy : m ∣ y-b)
    (huv : m ∣ u-v) : m ∣ y-x-(b-a) ∧ m ∣ u-v := by
  refine ⟨?_,huv⟩
  convert dvd_sub hy hx using 1
  ring

/-- The mixed second difference isolates exactly this edge's coefficient.
All one-vertex contributions, even non-polynomial ones, cancel. -/
theorem mixed_coefficient (c x y h k d : ℝ) (left right : ℝ → ℝ) :
    (c*((y+k-(x+h))^2-d)+left (x+h)+right (y+k))
      -(c*((y+k-x)^2-d)+left x+right (y+k))
      -(c*((y-(x+h))^2-d)+left (x+h)+right y)
      +(c*((y-x)^2-d)+left x+right y) = -2*c*h*k := by ring

/-- Weighted finite Jensen supplies the lower probability of an entire
biclique from the single common left pool. -/
theorem biclique_probability {ι : Type*} (space : Finset ι) (weight D : ι → ℝ)
    (s : ℕ) (p : ℝ) (hp : 0 ≤ p) (hw : ∀ i ∈ space, 0 ≤ weight i)
    (sum_one : ∑ i ∈ space, weight i = 1) (hD : ∀ i ∈ space, 0 ≤ D i)
    (one_left : p^s ≤ ∑ i ∈ space, weight i * D i) :
    p^(s*s) ≤ ∑ i ∈ space, weight i * (D i)^s := by
  have j := (convexOn_pow (𝕜 := ℝ) s).map_sum_le hw sum_one hD
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hp _) one_left s).trans (by simpa using j)

/-- A bad event of smaller total mass cannot exhaust the positive prime event. -/
theorem survive_union {ι : Type*} [DecidableEq ι] (good bad : Finset ι)
    (separate : bad.card < good.card) : (good \ bad).Nonempty := by
  apply Finset.sdiff_nonempty.mpr
  intro h
  exact (not_lt_of_ge (Finset.card_le_card h)) separate

end DecimalBlocks.PrimeWindowBicliqueBarrier
