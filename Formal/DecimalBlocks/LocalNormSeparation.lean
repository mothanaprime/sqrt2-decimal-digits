import DecimalBlocks.RidoutWindows
import DecimalBlocks.PrimeStrideNormOverlap

namespace DecimalBlocks.LocalNormSeparation

/-- Ridout's unreduced-denominator hypothesis applied to an integer linear form. -/
theorem ridout_linear {x : ℝ} {t C : ℕ} (rid : RidoutDenominators x t C)
    (I v : ℕ) (hv : 0 < v) (P : ℤ) :
    1 ≤ (10:ℝ)^(C+I) * (v:ℝ)^(t+1) * |(P:ℝ) - x * 10^I * v|^t := by
  have hp : 0 < (10:ℝ)^I * v := by positivity
  have ident : (P:ℝ) - x * 10^I * v =
      -((10:ℝ)^I * v * (x - P / (10^I * v))) := by field_simp; ring
  rw [ident, abs_neg, abs_mul, abs_of_pos hp, mul_pow, mul_pow, ← pow_mul]
  have eq₁ : C+(t+1)*I = (C+I)+I*t := by ring
  have eq₂ : 2*t+1 = (t+1)+t := by omega
  have h := rid I v hv P
  rw [eq₁, eq₂, pow_add (10:ℝ) (C+I) (I*t), pow_add (v:ℝ) (t+1) t] at h
  linarith only [h]

/-- Vanishing of both integer coefficients in the linear form forces equal slopes. -/
theorem equal_slopes (a b u v p z : ℝ) (ha : a ≠ 0) (hu : u ≠ 0)
    (h₁ : a*u^2+b*v^2=0) (h₂ : a*u*p+b*v*z=0) : v*p=u*z := by
  have he : a*u*(v*p-u*z)=0 := by linear_combination v*h₂-z*h₁
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero ha hu))

/-- Weighted sum of the two Pell norms and the exact quadratic error. -/
theorem linearization (s B a b u v p z : ℝ) (hs : s^2=2) :
    a*(p^2-2*(B*u)^2)+b*(z^2-2*(B*v)^2) =
      2*s*B*((a*u*p+b*v*z)-s*B*(a*u^2+b*v^2)) +
        a*(p-s*B*u)^2+b*(z-s*B*v)^2 := by
  linear_combination B^2*(a*u^2+b*v^2)*hs

/-- The normalized norm gap retains the Ridout linear form up to the squared hit error. -/
theorem gap_budget (s B a b u v p z E : ℝ) (hs : s^2=2) (hs₀ : 0≤s) (hB : 0≤B)
    (hp : |p-s*B*u|≤E) (hz : |z-s*B*v|≤E) :
    2*s*B*|(a*u*p+b*v*z)-s*B*(a*u^2+b*v^2)| ≤
      |a*(p^2-2*(B*u)^2)+b*(z^2-2*(B*v)^2)| + (|a|+|b|)*E^2 := by
  have ap := pow_le_pow_left₀ (abs_nonneg _) hp 2
  have az := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at ap az
  have lin := linearization s B a b u v p z hs
  let F := a*(p^2-2*(B*u)^2)+b*(z^2-2*(B*v)^2)
  let X := a*(p-s*B*u)^2
  let Y := b*(z-s*B*v)^2
  have he : 2*s*B*((a*u*p+b*v*z)-s*B*(a*u^2+b*v^2)) = F-X-Y := by
    dsimp [F,X,Y]; linarith only [lin]
  rw [← abs_of_nonneg (show 0 ≤ 2*s*B by positivity), ← abs_mul, he]
  have hx : |X|≤|a| * E^2 := by
    dsimp [X]; rw [abs_mul, abs_of_nonneg (sq_nonneg (p-s*B*u))]; exact mul_le_mul_of_nonneg_left ap (abs_nonneg a)
  have hy : |Y|≤|b| * E^2 := by
    dsimp [Y]; rw [abs_mul, abs_of_nonneg (sq_nonneg (z-s*B*v))]; exact mul_le_mul_of_nonneg_left az (abs_nonneg b)
  change |F-X-Y| ≤ |F| + (|a|+|b|)*E^2
  linarith only [abs_sub (F-X) Y, abs_sub F X, hx, hy]

/-- After exact cancellation (as with the weights F₂/g and -F₁/g), this
finite inequality combines Ridout with the square error for the two real hits. -/
theorem cancellation_height {t C : ℕ} (rid : RidoutDenominators (Real.sqrt 2) t C)
    (I U : ℕ) (hU : 0<U) (V : ℤ) (S W : ℝ) (hS : 0≤S)
    (hgap : S * |(V:ℝ) - Real.sqrt 2 * 10^I * U| ≤ W) :
    S^t ≤ (10:ℝ)^(C+I) * (U:ℝ)^(t+1) * W^t := by
  have h := ridout_linear rid I U hU V
  calc S^t = 1*S^t := (one_mul _).symm
       _ ≤ ((10:ℝ)^(C+I) * (U:ℝ)^(t+1) *
           |(V:ℝ) - Real.sqrt 2 * 10^I * U|^t)*S^t :=
             mul_le_mul_of_nonneg_right h (pow_nonneg hS _)
       _ = (10:ℝ)^(C+I) * (U:ℝ)^(t+1) *
           (S*|(V:ℝ) - Real.sqrt 2 * 10^I * U|)^t := by rw [mul_pow]; ring
       _ ≤ _ := by gcongr

/-- Absorb the off-diagonal term in the weighted slot estimate when a local
prime pool is small compared to the ratio of time to block length. -/
theorem prime_pool_bound {n w A B h : ℝ} (hn : 0≤n) (hA : 0≤A) (hB : 0≤B)
    (energy : (n*w)^2 ≤ A*(n*B+n^2*h)) (late : 2*A*h≤w^2) :
    n*w^2 ≤ 2*A*B := by
  rcases hn.eq_or_lt with hz | hn
  · rw [← hz, zero_mul]; positivity
  have hc : n*w^2 ≤ A*(B+n*h) := by
    apply le_of_mul_le_mul_left (a := n) _ hn
    nlinarith only [energy]
  have hs := mul_le_mul_of_nonneg_left late hn.le
  nlinarith only [hc, hs]

/-- In a maximal matching above a prime cutoff, the neighbors of unmatched
rows are already matched primes or primes below the cutoff. -/
theorem unmatched_neighbors {R P : Type*} [DecidableEq R] [DecidableEq P]
    (rows : Finset R) (small : Finset P) (pairs : Finset (R × P))
    (neighbors : R → Finset P)
    (maximal : ∀ x ∈ rows, ∀ y ∈ neighbors x, y ∉ small →
      x ∈ pairs.image Prod.fst ∨ y ∈ pairs.image Prod.snd) :
    ((rows \ pairs.image Prod.fst).biUnion neighbors).card ≤ small.card + pairs.card := by
  classical
  have incl : (rows \ pairs.image Prod.fst).biUnion neighbors ⊆
      small ∪ pairs.image Prod.snd := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hr, free⟩ := Finset.mem_sdiff.mp hx
    by_cases hs : y ∈ small
    · exact Finset.mem_union_left _ hs
    · exact Finset.mem_union_right _ ((maximal x hr y hy hs).resolve_left free)
  exact (Finset.card_le_card incl).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

/-- The two local square-root branches cannot split an odd prime power between
them when the numerator is a unit. Here z is a square root of 2 at that level. -/
theorem dominant_branch {ℓ p Q z : ℤ} {v : ℕ} (hp : Prime ℓ)
    (unit : ¬ ℓ ∣ 2*p) (norm : ℓ^v ∣ p^2-2*Q^2) (root : ℓ^v ∣ z^2-2) :
    ℓ^v ∣ p-z*Q ∨ ℓ^v ∣ p+z*Q := by
  have product : ℓ^v ∣ (p-z*Q)*(p+z*Q) := by
    have eq : (p-z*Q)*(p+z*Q) = (p^2-2*Q^2) - (z^2-2)*Q^2 := by ring
    rw [eq]; exact dvd_sub norm (dvd_mul_of_dvd_left root _)
  by_cases h : ℓ ∣ p-z*Q
  · have h' : ¬ ℓ ∣ p+z*Q := by
      intro bad
      apply unit
      convert dvd_add h bad using 1; ring
    exact Or.inl (hp.pow_dvd_of_dvd_mul_right v h' product)
  · exact Or.inr (hp.pow_dvd_of_dvd_mul_left v h product)

/-- At most two primitive Pell rows have a common prime power above all
normalized cross determinants. Here Q_i=B*u_i with a common power B=10^I. -/
theorem two_large_rows {R : Type*} [DecidableEq R] (rows : Finset R)
    (p u : R → ℤ) (B ℓ : ℤ) (v : ℕ) (prime : Prime ℓ) (pos : 0 < ℓ)
    (red : ∀ i ∈ rows, IsCoprime (p i) (B*u i))
    (unit : ∀ i ∈ rows, ¬ ℓ ∣ 2*p i)
    (norm : ∀ i ∈ rows, ℓ^v ∣ (p i)^2-2*(B*u i)^2)
    (sep : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j → p i*u j-p j*u i ≠ 0)
    (size : ∀ i ∈ rows, ∀ j ∈ rows, |p i*u j-p j*u i| < ℓ^v) :
    rows.card ≤ 2 := by
  classical
  by_cases empty : rows = ∅
  · simp [empty]
  obtain ⟨i₀, member⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨z, _, root⟩ := PrimeStrideNormOverlap.norm_root_exists
    (red i₀ member) (norm i₀ member)
  let branch (s : ℤ) := rows.filter fun i => ℓ^v ∣ p i-s*(B*u i)
  have one (s : ℤ) : (branch s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, a, ha⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, b, hb⟩ := Finset.mem_filter.mp hj
    have dv : ℓ^v ∣ p i*u j-p j*u i := by
      refine ⟨a*u j-b*u i, ?_⟩
      linear_combination u j*ha-u i*hb
    by_contra different
    have ab := Int.natAbs_le_of_dvd_ne_zero dv (sep i hi j hj different)
    have low : |ℓ^v| ≤ |p i*u j-p j*u i| := by
      simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr ab)
    rw [abs_of_pos (pow_pos pos _)] at low
    exact (not_le.mpr (size i hi j hj)) low
  have cover : rows ⊆ branch z ∪ branch (-z) := by
    intro i hi
    rcases dominant_branch prime (unit i hi) (norm i hi) root with left | right
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, left⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, by simpa using right⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (by have := one z; have := one (-z); omega))

/-- The next iterate missing gives a lower height for the absolute norm.
The supplied size condition is sqrt(Q) ≥ 10 N. -/
theorem isolated_norm_height {p Q N : ℝ} (hQ : 0 < Q)
    (hp : 0≤p) (size : 10*N ≤ Real.sqrt Q)
    (isol : 1 ≤ 10*N*|p-Real.sqrt 2*Q|) :
    Real.sqrt Q ≤ |p^2-2*Q^2| := by
  have s : 1 ≤ Real.sqrt (2:ℝ) := by norm_num
  have hsq := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have fact : p^2-2*Q^2 = (p-Real.sqrt 2*Q)*(p+Real.sqrt 2*Q) := by
    linear_combination Q^2*hsq
  rw [fact, abs_mul, abs_of_nonneg (show 0≤p+Real.sqrt 2*Q by positivity)]
  have lower : Q ≤ p+Real.sqrt 2*Q := by
    nlinarith only [hp, mul_nonneg (sub_nonneg.mpr s) hQ.le]
  have sqQ := Real.sq_sqrt hQ.le
  have ha := mul_le_mul_of_nonneg_right size (abs_nonneg (p-Real.sqrt 2*Q))
  have hb := mul_le_mul_of_nonneg_right (isol.trans ha) (Real.sqrt_nonneg Q)
  calc Real.sqrt Q = 1 * Real.sqrt Q := (one_mul _).symm
       _ ≤ Real.sqrt Q * |p-Real.sqrt 2*Q| * Real.sqrt Q := hb
       _ = |p-Real.sqrt 2*Q| * (Real.sqrt Q)^2 := by ring
       _ = |p-Real.sqrt 2*Q| * Q := by rw [sqQ]
       _ ≤ _ := mul_le_mul_of_nonneg_left lower (abs_nonneg _)

/-- The fixed-prime count supplied by a subspace cover sums over a pool
chosen after observing the rows. Overlaps do not increase the bound. -/
theorem dominant_pool_count {R P : Type*} [DecidableEq R]
    (rows : Finset R) (pool : Finset P) (fiber : P → Finset R) (C : ℕ)
    (cover : rows ⊆ pool.biUnion fiber) (uniform : ∀ p ∈ pool, (fiber p).card ≤ C) :
    rows.card ≤ pool.card*C := by
  calc rows.card ≤ (pool.biUnion fiber).card := Finset.card_le_card cover
       _ ≤ ∑ p ∈ pool, (fiber p).card := Finset.card_biUnion_le
       _ ≤ ∑ _p ∈ pool, C := Finset.sum_le_sum uniform
       _ = _ := by simp

/-- A prime above the cutoff has at most two high rows. The remaining rows
use only the truncated slot budget K. This combines the finite weighted
incidence estimate with the union bound for the high rows. -/
theorem block_prime_pool {R P A : Type*} [DecidableEq R] [DecidableEq A]
    (rows high : Finset R) (pool : Finset P) (fiber : P → Finset R)
    (atoms : Finset A) (layer : R → Finset A) (mass : A → ℝ)
    {K w B h : ℝ} (cover : high ⊆ pool.biUnion fiber)
    (two : ∀ p ∈ pool, (fiber p).card ≤ 2) (w₀ : 0≤w) (h₀ : 0≤h)
    (K₀ : 0≤K) (B₀ : 0≤B) (late : 4*K*h≤w^2)
    (positive : ∀ a ∈ atoms, 0≤mass a) (budget : ∑ a ∈ atoms, mass a ≤ 2*K)
    (heavy : ∀ i ∈ rows \ high, w ≤ ∑ a ∈ atoms, if a ∈ layer i then mass a else 0)
    (height : ∀ i ∈ rows \ high, (∑ a ∈ atoms, if a ∈ layer i then mass a else 0) ≤ B)
    (overlap : ∀ i ∈ rows \ high, ∀ j ∈ rows \ high, i ≠ j →
      (∑ a ∈ atoms, if a ∈ layer i ∧ a ∈ layer j then mass a else 0) ≤ h) :
    (rows.card:ℝ)*w^2 ≤ (2*pool.card:ℝ)*w^2 + 4*K*B := by
  have en := PrimeStrideNormOverlap.norm_lcm_inverse (rows \ high) atoms layer mass
    w₀ h₀ positive budget heavy height overlap
  have small := prime_pool_bound (n:=((rows \ high).card:ℝ)) (by positivity)
    (show 0≤2*K by positivity) B₀ en (by linarith only [late])
  have big := dominant_pool_count high pool fiber 2 cover two
  have total : rows.card ≤ high.card + (rows \ high).card := by
    apply (Finset.card_le_card (show rows ⊆ high ∪ (rows \ high) from by
      intro i hi
      by_cases hh : i ∈ high
      · exact Finset.mem_union_left _ hh
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hh⟩))).trans
    exact Finset.card_union_le _ _
  have cb : (rows.card:ℝ) ≤ (pool.card:ℝ)*2 + (rows \ high).card := by
    exact_mod_cast total.trans (Nat.add_le_add_right big _)
  nlinarith only [small, mul_le_mul_of_nonneg_right cb (sq_nonneg w)]

/-- One stride works simultaneously for all blocks, even if their prime
pools were chosen separately. The per-block bound counts all candidate lags. -/
theorem select_stride {Q B : Type*} (qs : Finset Q) (blocks : Finset B)
    (early : Q → ℝ) (late : B → Q → ℝ) {E C T : ℝ}
    (existsQ : qs.Nonempty) (initial : ∀ q ∈ qs, early q ≤ E)
    (blockBound : ∀ b ∈ blocks, ∑ q ∈ qs, late b q ≤ C)
    (room : (blocks.card:ℝ)*C ≤ (qs.card:ℝ)*T) :
    ∃ q ∈ qs, early q + ∑ b ∈ blocks, late b q ≤ E+T := by
  classical
  have total : ∑ q ∈ qs, (∑ b ∈ blocks, late b q) ≤ ∑ _q ∈ qs, T := by
    calc _ = ∑ b ∈ blocks, ∑ q ∈ qs, late b q := Finset.sum_comm
         _ ≤ ∑ _b ∈ blocks, C := Finset.sum_le_sum blockBound
         _ ≤ _ := by simpa using room
  obtain ⟨q,hq,small⟩ := Finset.exists_le_of_sum_le existsQ total
  exact ⟨q, hq, add_le_add (initial q hq) small⟩

/-- Recover the unordered pair of polynomials in the finite-field example
once the pointwise identities lift to identities for sum and product. -/
theorem pair_of_sum_product {K : Type*} [CommRing K] [IsDomain K] {f g u v : K}
    (sameSum : f+g=u+v) (sameProduct : f*g=u*v) :
    (f=u ∧ g=v) ∨ (f=v ∧ g=u) := by
  have eq : (f-u)*(f-v)=0 := by linear_combination f*sameSum-sameProduct
  rcases mul_eq_zero.mp eq with h | h
  · have hu := sub_eq_zero.mp h
    exact Or.inl ⟨hu, by linear_combination sameSum-hu⟩
  · have hv := sub_eq_zero.mp h
    exact Or.inr ⟨hv, by linear_combination sameSum-hv⟩

/-- The primitive form transported by a unimodular substitution has discriminant 8. -/
theorem transport_discriminant (a b c d : ℤ) (h : a*d-b*c=1) :
    (-2*d*b+4*a*c)^2 - 4*(d^2-2*c^2)*(b^2-2*a^2)=8 := by
  calc _ = 8*(a*d-b*c)^2 := by ring
       _ = 8 := by rw [h]; norm_num

end DecimalBlocks.LocalNormSeparation
