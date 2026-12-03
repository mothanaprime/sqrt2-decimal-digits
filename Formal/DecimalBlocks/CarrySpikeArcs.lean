import Mathlib

namespace DecimalBlocks.CarrySpikeArcs

/-- Lift all positions into the same short arc. Nearby pair sums then
have exactly the same integral winding number. -/
theorem winding (x w L i j k l a b c d lo : ℝ) (u v : ℤ)
    (hx : 0 ≤ x) (h : 2*w + x*L < 1)
    (hi : a ∈ Set.Icc lo (lo+w)) (hj : b ∈ Set.Icc lo (lo+w))
    (hk : c ∈ Set.Icc lo (lo+w)) (hl : d ∈ Set.Icc lo (lo+w))
    (hs : |i+j-(k+l)| ≤ L)
    (hu : (u:ℝ) = x*(i+j)-a-b) (hv : (v:ℝ) = x*(k+l)-c-d) : u = v := by
  obtain ⟨ai,bi⟩ := hi
  obtain ⟨aj,bj⟩ := hj
  obtain ⟨ak,bk⟩ := hk
  obtain ⟨al,bl⟩ := hl
  have h' := mul_le_mul_of_nonneg_left hs hx
  rw [← abs_of_nonneg hx, ← abs_mul, abs_le, abs_of_nonneg hx] at h'
  obtain ⟨hm,hp⟩ := h'
  have p : (u:ℝ) < v+1 := by linarith
  have q : (v:ℝ) < u+1 := by linarith
  have : u < v+1 := by exact_mod_cast p
  have : v < u+1 := by exact_mod_cast q
  omega

/-- Twisting consecutive nonzero coefficients does not change a partial
sum except by its last phase, when phase changes occur only at zero cuts. -/
theorem twist (a u : ℕ → ℂ) (n : ℕ)
    (cut : ∀ i < n, u i = u (i+1) ∨ ∑ j ∈ Finset.range (i+1), a j = 0) :
    (∑ j ∈ Finset.range (n+1), a j * u j) =
      (∑ j ∈ Finset.range (n+1), a j) * u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := a),
        ih (fun i hi => cut i (by omega)), add_mul]
    rcases cut n (by omega) with h|h <;> rw [h]
    simp

/-- The half-index transfer. Both copies of the narrow arc lie in
the same doubled interval, even when it straddles zero. -/
theorem doubleArc (l w r : ℝ) (hl : l ≤ 0) (hr : 0 ≤ l+w)
    (h : r ∈ Set.Icc l (l+w)) :
    r ∈ Set.Icc (2*l) (2*l+2*w) ∧ 2*r ∈ Set.Icc (2*l) (2*l+2*w) := by
  obtain ⟨a,b⟩ := h
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- An integral norm prevents simultaneous smallness of the two factors. -/
theorem normBarrier (p q : ℤ) (r H ε : ℝ) (hr : r^2 = 2)
    (hne : p^2 - 2*q^2 ≠ 0) (hp : |(p:ℝ)+r*q| ≤ H)
    (hm : |(p:ℝ)-r*q| ≤ ε) : 1 ≤ H*ε := by
  have a : (1:ℤ) ≤ |p^2-2*q^2| := by
    have := abs_pos.mpr hne
    omega
  have b : (1:ℝ) ≤ |(p:ℝ)^2-2*(q:ℝ)^2| := by exact_mod_cast a
  have e : (p:ℝ)^2-2*(q:ℝ)^2 = (p+r*q)*(p-r*q) := by rw [← hr]; ring
  rw [e, abs_mul] at b
  exact b.trans (mul_le_mul hp hm (abs_nonneg _) ((abs_nonneg _).trans hp))

end DecimalBlocks.CarrySpikeArcs
