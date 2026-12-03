import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowCrossScalePrimes

/-- The two error estimates may use independent rational weights on a shared value. -/
theorem eliminate_shared_neighbor (x y z a b c d B R : ℝ)
    (hb : |b| ≤ B) (hd : |d| ≤ B)
    (hx : |a*x-b*z| ≤ R) (hy : |c*y-d*z| ≤ R) :
    |(a*d)*x-(c*b)*y| ≤ 2*B*R := by
  have h : (a*d)*x-(c*b)*y = d*(a*x-b*z)-b*(c*y-d*z) := by ring
  rw [h]
  calc
    _ ≤ |d*(a*x-b*z)| + |b*(c*y-d*z)| := abs_sub _ _
    _ ≤ B*R + B*R := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hd hx (abs_nonneg _) (le_trans (abs_nonneg _) hd))
        (mul_le_mul hb hy (abs_nonneg _) (le_trans (abs_nonneg _) hb))
    _ = _ := by ring

/-- If every contributing late row has an early neighbor and the chosen neighbors
cannot be shared, at most twice the number of early rows contribute. -/
theorem charge_early {ι : Type*} [DecidableEq ι] (observed early : Finset ι)
    (neighbor : ι → ι) (lands : ∀ x ∈ observed \ early, neighbor x ∈ early)
    (uniq : ∀ x ∈ observed \ early, ∀ y ∈ observed \ early,
      neighbor x = neighbor y → x = y) : observed.card ≤ 2 * early.card := by
  classical
  have hi : ((observed \ early).image neighbor).card = (observed \ early).card :=
    Finset.card_image_of_injOn (fun x hx y hy h => uniq x hx y hy h)
  have hs : (observed \ early).image neighbor ⊆ early := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact lands x hx
  have hle := Finset.card_le_card hs
  have fc : observed ⊆ (observed \ early) ∪ early := by
    intro x hx
    by_cases he : x ∈ early
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,he⟩)
  have hc := (Finset.card_le_card fc).trans (Finset.card_union_le _ _)
  omega

/-- Integer trace separation for a norm-one power and a rational power.
The product is nonzero whenever the integer rational power exceeds one. -/
theorem trace_obstruction (t s : ℤ) (ht : 1 < t) : t^2 - s*t + 1 ≠ 0 := by
  intro h
  have hd : t ∣ (1:ℤ) := ⟨s-t, by linear_combination h⟩
  have bound := Int.le_of_dvd (by decide : (0:ℤ) < 1) hd
  omega

/-- Norm identity for the translated pair used to recognize equal signed norms. -/
theorem translated_difference (p q p' q' T : ℝ) :
    ((T*p'-p)^2-2*(T*q'-q)^2)-((p'-T*p)^2-2*(q'-T*q)^2) =
      (T^2-1)*((p'^2-2*q'^2)-(p^2-2*q^2)) := by ring

/-- Clear the denominator of the rational rescaling before subtracting the norms.
Both signed coefficients are unrestricted. -/
theorem weighted_translation (p q p' q' a b A B : ℝ) :
    ((b*A*p'-a*B*p)^2-2*(b*A*q'-a*B*q)^2) -
        a*b*((B*p'-A*p)^2-2*(B*q'-A*q)^2) =
      (b*A^2-a*B^2)*(b*(p'^2-2*q'^2)-a*(p^2-2*q^2)) := by ring

/-- Archimedean and conjugate identities also cover the zero main coefficient. -/
theorem translated_embeddings (z z' e e' a b A B : ℝ) :
    B*(b*A*z'-a*B*z) = (b*A^2-a*B^2)*z + b*A*(B*z'-A*z) ∧
    B^2*(b*z'*e'-a*z*e) = b*(B*z'*(B*e'-A*e)+A*e*(B*z'-A*z)) +
      (b*A^2-a*B^2)*z*e := by constructor <;> ring

/-- Absorbing the entire shorter decimal denominator leaves precisely the
longer row's source term, with both nearest-integer errors retained. -/
theorem mixed_anchor (A B Q T X α e e' : ℝ) (anchor : A*Q=B*T) :
    B*(2*α*(T-X)+e')-A*(2*α*Q+e) = -2*α*B*X+B*e'-A*e := by
  linear_combination -2*α*anchor

/-- Cancel the absolute value of the nonzero integer main coefficient before
estimating the small conjugate. R is the lower size of the real embedding. -/
theorem conjugate_budget (S R B W e N D : ℝ) (hS : 1 ≤ S) (hB : 0 ≤ B)
    (he : 0 ≤ e) (hN : 0 ≤ N) (hlarge : S*R ≤ B*W)
    (hnorm : W*e ≤ N+S*D) : R*e ≤ B*(N+D) := by
  have s_pos : 0 < S := by linarith
  apply le_of_mul_le_mul_left _ s_pos
  calc
    S*(R*e) = (S*R)*e := by ring
    _ ≤ (B*W)*e := mul_le_mul_of_nonneg_right hlarge he
    _ = B*(W*e) := by ring
    _ ≤ B*(N+S*D) := mul_le_mul_of_nonneg_left hnorm hB
    _ ≤ B*(S*N+S*D) := by
      apply mul_le_mul_of_nonneg_left _ hB
      linarith only [mul_le_mul_of_nonneg_right hS hN]
    _ = S*(B*(N+D)) := by ring

end DecimalBlocks.PrimeWindowCrossScalePrimes
