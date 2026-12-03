import DecimalBlocks.WordSumCore
import Mathlib.Tactic

namespace DecimalBlocks.FixedHWordAdvance

open Finset

/-- At radius three cells, the possible window offsets about one circle
center are precisely among the seven integers from -3 to 3. -/
theorem seven_offsets {u v : ℝ} (z : ℤ) (hit : |u-v-z| ≤ 3) :
    ∃ d ∈ Icc (-3 : ℤ) 3, ⌊u⌋ = ⌊v⌋+z+d := by
  let d := ⌊u⌋-⌊v⌋-z
  have left : (-4:ℝ) < (d:ℝ) := by
    simp only [d,Int.cast_sub]
    have := (abs_le.mp hit).1
    linarith [Int.floor_le v, Int.lt_floor_add_one u]
  have right : (d:ℝ) < 4 := by
    simp only [d,Int.cast_sub]
    have := (abs_le.mp hit).2
    linarith [Int.floor_le u, Int.lt_floor_add_one v]
  have left' : (-4:ℤ)<d := by exact_mod_cast left
  have right' : d<(4:ℤ) := by exact_mod_cast right
  exact ⟨d,mem_Icc.mpr ⟨by omega,by omega⟩,by dsimp [d]; omega⟩

/-- Any collection of sampled words is bounded by seven times the number
of actual hitting centers, if the samples can each be covered at radius 3/Q.
This holds for any subset of orbit times, including any prescribed tail. -/
theorem count_from_cover (Q : ℕ) (W : Finset (ZMod Q)) (L : Finset ℕ)
    (center : ℕ → ℝ)
    (covered : ∀ w ∈ W, ∃ y : ℝ, (⌊(Q:ℝ)*y⌋ : ZMod Q) = w ∧
      ∃ b ∈ L, ∃ k : ℤ, |(Q:ℝ)*y-(Q:ℝ)*center b-(Q:ℝ)*k| ≤ 3) :
    W.card ≤ 7 * L.card := by
  classical
  let offsets := Icc (-3:ℤ) 3
  let value (s : ℕ × ℤ) : ZMod Q := ((⌊(Q:ℝ)*center s.1⌋ + s.2 : ℤ) : ZMod Q)
  have sub : W ⊆ (L ×ˢ offsets).image value := by
    intro w hw
    obtain ⟨y,hy,b,hb,k,hk⟩ := covered w hw
    obtain ⟨d,hd,eq⟩ := seven_offsets ((Q:ℤ)*k) (by push_cast; exact hk)
    refine mem_image.mpr ⟨(b,d),mem_product.mpr ⟨hb,hd⟩,?_⟩
    rw [← hy, eq]
    dsimp [value]
    simp
  have co : offsets.card = 7 := by decide
  calc
    W.card ≤ ((L ×ˢ offsets).image value).card := card_le_card sub
    _ ≤ (L ×ˢ offsets).card := card_image_le
    _ = 7*L.card := by rw [card_product,co,Nat.mul_comm]

/-- A consecutive run of omitted grid cells is monotone even when the
rational grid wraps around: one of the two possible steps cannot occur
between two multiples of ten.  Here a run has n+1 omissions. -/
theorem missing_run (q r Q : ℤ) (n : ℕ) (b : ℕ → ℤ)
    (nq : ¬ (10:ℤ) ∣ q)
    (lo : 2*q ≤ 5*r) (hi : 2*q ≤ 5*(q-r))
    (bounds : ∀ i ≤ n, Q-q ≤ b i ∧ b i < q ∧ (10:ℤ) ∣ b i)
    (step : ∀ i < n, b (i+1)-b i = r ∨ b (i+1)-b i = r-q) :
    2*q*(n:ℤ) < 5*(2*q-Q) := by
  have diff (i) (h : i<n) : (10:ℤ) ∣ b (i+1)-b i :=
    dvd_sub (bounds (i+1) (by omega)).2.2 (bounds i (by omega)).2.2
  by_cases hr : (10:ℤ) ∣ r
  · have main (k) (h : k≤n) : b k = b 0 + (k:ℤ)*r := by
      induction k with
      | zero => simp
      | succ k ih =>
        obtain eq | eq := step k (by omega)
        · rw [Int.natCast_succ, add_mul,one_mul,← add_assoc, ← ih (by omega)]
          linarith
        · have hd : (10:ℤ) ∣ r-q := eq ▸ diff k (by omega)
          exact False.elim (nq (by simpa using dvd_sub hr hd))
    have scaled := mul_le_mul_of_nonneg_right lo (show (0:ℤ) ≤ n by positivity)
    nlinarith [main n le_rfl, (bounds 0 (by omega)).1, (bounds n le_rfl).2.1]
  · have main (k) (h : k≤n) : b k = b 0 + (k:ℤ)*(r-q) := by
      induction k with
      | zero => simp
      | succ k ih =>
        obtain eq | eq := step k (by omega)
        · exact False.elim (hr (eq ▸ diff k (by omega)))
        · rw [Int.natCast_succ, add_mul,one_mul,← add_assoc, ← ih (by omega)]
          linarith
    have scaled := mul_le_mul_of_nonneg_right hi (show (0:ℤ) ≤ n by positivity)
    nlinarith [main n le_rfl, (bounds n le_rfl).1, (bounds 0 (by omega)).2.1]

/-- A run of t consecutive omissions has t-1 steps of length at least
2q/5 inside a segment of length 2q-Q. This certifies all four constants
in the Pell net, including the shortage of representatives when Q < 2q. -/
theorem net_radius {u : ℝ} (t : ℕ) (large : 1 ≤ u) (small : u ≤ 121/50)
    (run : t > 0 → ((t:ℝ)-1)*(2/5) < 2-u) :
    u*((t+1:ℝ)/2 + (9/50)*min 2 u) < 3 := by
  have tm : (t:ℝ) ≤ 3 := by
    by_contra! h
    have ht : 3 < t := by exact_mod_cast h
    have ht' : (4:ℝ) ≤ t := by exact_mod_cast (show 4 ≤ t by omega)
    linarith [run (by omega)]
  have tn : t ≤ 3 := by exact_mod_cast tm
  have two := min_le_left (2:ℝ) u
  have pos : 0 ≤ u := by linarith
  interval_cases t
  · norm_num
    nlinarith [mul_le_mul_of_nonneg_left two pos]
  · have rr := run (by decide)
    norm_num at rr ⊢
    nlinarith [mul_le_mul_of_nonneg_left two pos]
  · have rr := run (by decide)
    norm_num at rr ⊢
    nlinarith [mul_le_mul_of_nonneg_left two pos]
  · have rr := run (by decide)
    norm_num at rr ⊢
    nlinarith [mul_le_mul_of_nonneg_left two pos]

end DecimalBlocks.FixedHWordAdvance
