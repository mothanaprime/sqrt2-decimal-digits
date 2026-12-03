import DecimalBlocks.PrimeWindowPeeledInterpolation
import DecimalBlocks.PrimeWindowPeriodPacking

namespace DecimalBlocks.PrimeWindowSourceInterpolation

open Finset Polynomial DecimalBlocks.PrimeWindowPeeledInterpolation

theorem source_denominator_dvd {b : ℤ} {s B : ℕ} (hs : 1 ≤ s) (hB : s ≤ B)
    (hb : b ∣ (10 : ℤ)^s-1) : b ∣ clearingProduct B := by
  apply hb.trans
  exact Finset.dvd_prod_of_mem (fun d : ℕ => (10 : ℤ)^d-1) (Finset.mem_Icc.mpr ⟨hs,hB⟩)

/-- The source denominator, missing factor nine and node denominators all fit in
one standard product. -/
theorem source_node_budget {B D K : ℕ} (fit : B+1+D ≤ K) :
    (9 : ℤ)*clearingProduct B*clearingProduct D ∣ clearingProduct K := by
  have one : clearingProduct 1 = 9 := by norm_num [clearingProduct]
  have hs : (9 : ℤ)*clearingProduct B ∣ clearingProduct (B+1) := by
    simpa [one,mul_comm] using split_product_dvd B 1
  have h := (mul_dvd_mul_right hs (clearingProduct D)).trans (split_product_dvd (B+1) D)
  exact h.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right fit))

/-- A genuinely congruent numerator gives an integer for the original source
and original lag after the common intercept denominator is cleared. -/
theorem original_source_witness {b C g p a z : ℤ} (hb : 0 < b) (hg : 0 < g)
    (divEq : b*p-a=g*z) (x w ε : ℝ)
    (near : |(p : ℝ)-(9*(g : ℝ))*w*x-(a : ℝ)/b| ≤ ε) :
    |9*((b*C : ℤ) : ℝ)*w*x-((C*z : ℤ) : ℝ)| ≤ |((b*C : ℤ) : ℝ)/(g : ℝ)| *ε := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hb)
  have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
  have hcast : (b : ℝ)*p-a = (g : ℝ)*z := by exact_mod_cast divEq
  have hi : 9*((b*C : ℤ) : ℝ)*w*x-((C*z : ℤ) : ℝ) =
      -(((b*C : ℤ) : ℝ)/(g : ℝ))*((p : ℝ)-(9*(g : ℝ))*w*x-(a : ℝ)/b) := by
    push_cast
    field_simp [hbr,hgr]
    linear_combination ((b : ℝ)*C) * hcast
  rw [hi,abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_left near (abs_nonneg _)

/-- Original-source returns and node interpolation can be combined without
paying more than the size of the final multiplier in front of the error. -/
theorem interpolate_original_source (s : Finset ℕ) {D : ℕ} (hs : ∀ a ∈ s, a ≤ D)
    (p : ℝ[X]) (hp : p.degree < s.card) (h0 : p.eval 0=1)
    (M A : ℤ) (fit : A*clearingProduct D ∣ M) (n : ℕ → ℤ) (x ε : ℝ)
    (near : ∀ a ∈ s, |((A : ℝ)*x)*p.eval ((10 : ℝ)^a)-n a| ≤ |(A : ℝ)| *ε) :
    ∃ z : ℤ, |(M : ℝ)*x-z| ≤ |(M : ℝ)| *
        (∑ a ∈ s, |(Lagrange.basis s (fun b => (10 : ℝ)^b) a).eval 0|) * ε := by
  obtain ⟨c,hc⟩ := fit
  obtain ⟨w,hw⟩ := cleared_polynomial_return s hs p hp n ((A : ℝ)*x) (|(A : ℝ)| *ε) near
  rw [h0,mul_one] at hw
  refine ⟨c*w, ?_⟩
  have hr : (M : ℝ) = (A : ℝ)*(clearingProduct D : ℝ)*c := by exact_mod_cast hc
  have eqn : (M : ℝ)*x-((c*w : ℤ) : ℝ) =
      (c : ℝ)*(((A : ℝ)*x)*(clearingProduct D : ℝ)-(w : ℝ)) := by
    push_cast
    rw [hr]
    ring
  rw [eqn,abs_mul,hr,abs_mul,abs_mul]
  convert mul_le_mul_of_nonneg_left hw (abs_nonneg (c : ℝ)) using 1
  simp_rw [abs_mul]
  rw [← Finset.mul_sum]
  ring

/-- Sum of incidences in cells with fewer than the degree plus one nodes. -/
theorem sparse_label_cells (rows : ℕ → ℕ → ℕ → ℕ) (starts bins r : ℕ) :
    (∑ i ∈ range starts, ∑ b ∈ range bins, ∑ t ∈ range r,
       if rows i b t < t then rows i b t else 0) ≤ starts*bins*(∑ t ∈ range r, t) := by
  calc
    _ ≤ ∑ _i ∈ range starts, ∑ _b ∈ range bins, ∑ t ∈ range r, t := by
      gcongr with i hi b hb t ht
      split_ifs with h
      · omega
      · omega
    _ = _ := by simp [Nat.mul_assoc]

/-- A local affine branch whose denominator is missed charges more than B to
each consecutive gap in its ordered list of original starts. -/
theorem missed_source_span (n : ℕ → ℕ) (m B s : ℕ) (b : ℤ)
    (positive : 1 ≤ s) (missed : ¬b ∣ clearingProduct B)
    (annihilates : b ∣ (10 : ℤ)^s-1)
    (increasing : ∀ j < m, n j < n (j+1))
    (steps : ∀ j < m, s ∣ n (j+1)-n j) :
    m*(B+1) ≤ n m-n 0 := by
  have h : B < s := lt_of_not_ge (fun h => missed (source_denominator_dvd positive h annihilates))
  have packed := DecimalBlocks.PrimeWindowPeriodPacking.divisible_gaps_bound n m s (range m)
    increasing (by rfl) (fun j hj => steps j (mem_range.mp hj))
  simpa using (Nat.mul_le_mul_left m h).trans (by simpa using packed : m*s ≤ n m-n 0)

/-- Every retained row uses one of the exceptional source times and has one
of at most P(r-1) distinct labels there. -/
theorem retained_source_capacity (starts : Finset ℕ) (rows : ℕ → ℕ)
    (P labels : ℕ) (cap : ∀ i ∈ starts, rows i ≤ P*labels) :
    ∑ i ∈ starts, rows i ≤ starts.card*(P*labels) := by
  simpa using Finset.sum_le_sum cap

end DecimalBlocks.PrimeWindowSourceInterpolation
