import DecimalBlocks.PellEntropyRate
import DecimalBlocks.ReturnEntropy
import DecimalBlocks.PellSevenEndpoint

namespace DecimalBlocks.PellReturnEndpoint

open Finset QuadraticEntropy ReturnEntropy SingleOrbitLanguage

/-- At arbitrary N and k, avoiding the open 1/45-hole after T forces at
least N²/(T+A_k) ordered signed Pell near-collisions. -/
theorem avoidance_collision_bound (p q : ℤ) (hp : 0≤p) (hq : 0<q)
    (pell : p^2+1=2*q^2) (T N k : ℕ) (scale : (10:ℝ)^(N+k) ≤ (q:ℝ)^2)
    (miss : ∀ n ≥ T, ∀ z : ℤ, 1/45 ≤ |(10:ℝ)^n*(Real.sqrt 2-7/9)-z|) :
    N^2 ≤ (T+(pathCounts k).1) * (closePairs p q N k).card := by
  let x := Real.sqrt 2 - 7/9
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have nn := Real.sqrt_nonneg (2:ℝ)
  have h0 : 0≤x := by dsimp [x]; nlinarith
  have h1 : x<1 := by dsimp [x]; nlinarith
  have words := (observed_le_count h0 h1 N k)
  simp only [AffineEntropy.count,Int.fract_eq_self.mpr ⟨h0,h1⟩] at words
  have cap := words.trans (eventually_safe_word_count x h0 T k (safe_of_no_return x T miss))
  exact (pell_word_bound p q hp hq pell N k scale).trans (Nat.mul_le_mul_right _ cap)

/-- A strict finite violation already gives a return after any specified cutoff. -/
theorem return_of_collision_deficit (p q : ℤ) (hp : 0≤p) (hq : 0<q)
    (pell : p^2+1=2*q^2) (T N k : ℕ) (scale : (10:ℝ)^(N+k) ≤ (q:ℝ)^2)
    (deficit : (T+(pathCounts k).1)*(closePairs p q N k).card < N^2) :
    ∃ n ≥ T, ∃ z : ℤ, |(10:ℝ)^n*(Real.sqrt 2-7/9)-z| < 1/45 := by
  by_contra! miss
  exact (not_lt_of_ge (avoidance_collision_bound p q hp hq pell T N k scale miss)) deficit

/-- A strict constant saving at the exact exponent forces arbitrarily late
integer hits. The observation lengths N and admissible Pell approximants may
be chosen independently on each scale. -/
theorem returns_of_endpoint_saving (c : ℝ) (hc : 0≤c)
    (gap : c * ((5+Real.sqrt 21)/(2*Real.sqrt 21)) < 1)
    (scales : ∀ K : ℕ, ∃ k ≥ K, ∃ N : ℕ, 0<N ∧ ∃ p q : ℤ, 0≤p ∧ 0<q ∧
      p^2+1=2*q^2 ∧ (10:ℝ)^(N+k) ≤ (q:ℝ)^2 ∧
      ((closePairs p q N k).card:ℝ)*(5+Real.sqrt 21)^k ≤ c*(N:ℝ)^2)
    (T : ℕ) : ∃ n ≥ T, ∃ z : ℤ, |(10:ℝ)^n*(Real.sqrt 2-7/9)-z| < 1/45 := by
  let r := Real.sqrt 21
  let L := 5+r
  let A := L/(2*r)
  have rp : 0<r := Real.sqrt_pos.mpr (by norm_num)
  have square : r^2=21 := Real.sq_sqrt (by norm_num)
  have L1 : 1<L := by dsimp [L]; linarith
  have pos : 0<1-c*A := by change c*A<1 at gap; linarith
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (c*T/(1-c*A)) L1
  obtain ⟨k,hk,N,hN,p,q,hp,hq,pell,scale,save⟩ := scales K
  have large : c*(T:ℝ)<(1-c*A)*L^k := by
    have h := (div_lt_iff₀ pos).mp (hK.trans_le (pow_le_pow_right₀ L1.le hk))
    linarith only [h]
  have upper : ((pathCounts k).1:ℝ) ≤ A*L^k := by
    rw [pathCounts_closed]
    change (L^(k+1)-(5-r)^(k+1))/(2*r) ≤ A*L^k
    apply (div_le_iff₀ (by positivity)).mpr
    have ap : A*(2*r)=L := div_mul_cancel₀ _ (by positivity)
    rw [pow_succ]
    have nonneg := pow_nonneg (show 0≤5-r by nlinarith only [square]) (k+1)
    nlinarith only [nonneg,congrArg (fun t : ℝ => t*L^k) ap]
  by_contra! miss
  let C := (closePairs p q N k).card
  have fin : (N:ℝ)^2 ≤ (T+(pathCounts k).1:ℝ)*C := by
    exact_mod_cast avoidance_collision_bound p q hp hq pell T N k scale miss
  change (C:ℝ)*L^k ≤ c*(N:ℝ)^2 at save
  have h : L^k*(N:ℝ)^2 ≤ (c*((T:ℝ)+A*L^k))*(N:ℝ)^2 := calc
    _ ≤ (T+(pathCounts k).1:ℝ)*((C:ℝ)*L^k) := by
        simpa [mul_assoc,mul_left_comm,mul_comm] using
          mul_le_mul_of_nonneg_right fin (pow_nonneg (zero_le_one.trans L1.le) k)
    _ ≤ (T+(pathCounts k).1:ℝ)*(c*(N:ℝ)^2) :=
        mul_le_mul_of_nonneg_left save (by positivity)
    _ ≤ _ := by
        have b := mul_le_mul_of_nonneg_right (add_le_add_left upper (T:ℝ))
          (mul_nonneg hc (sq_nonneg (N:ℝ)))
        linarith only [b]
  have e := le_of_mul_le_mul_right h (show 0<(N:ℝ)^2 by positivity)
  linarith only [large,e]

/-- Number of open 1/45 returns in the first M orbit positions. -/
noncomputable def hitCount (x : ℝ) (M : ℕ) : ℕ := by
  classical
  exact ((range M).filter fun n => ∃ z : ℤ, |(10:ℝ)^n*x-z| < 1/45).card

/-- Restrict the Pell collision estimate to the starts of k consecutive safe
positions. Each hit spoils at most k such starts. The subtraction is in ℕ. -/
theorem collision_hit_count (p q : ℤ) (hp : 0≤p) (hq : 0<q)
    (pell : p^2+1=2*q^2) (N k : ℕ) (scale : (10:ℝ)^(N+k) ≤ (q:ℝ)^2) :
    (N-k*hitCount (Real.sqrt 2-7/9) (N+k))^2 ≤
      (pathCounts k).1*(closePairs p q N k).card := by
  classical
  let x := Real.sqrt 2-7/9
  let bad (i : ℕ) := ∃ z : ℤ, |(10:ℝ)^i*x-z| < 1/45
  let S := (range N).filter (fun i => ∀ j : Fin k, ¬bad (i+j.val))
  have starts : N-k*hitCount x (N+k) ≤ S.card := clean_starts_bound bad N k
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have nn := Real.sqrt_nonneg (2:ℝ)
  have h0 : 0≤x := by dsimp [x]; nlinarith
  have safe : ∀ n ∈ S, ∀ j < k,
      1/45 ≤ decimalTail x (n+j) ∧ decimalTail x (n+j) ≤ 44/45 := by
    intro n hn j hj
    have no := (mem_filter.mp hn).2 (⟨j,hj⟩ : Fin k)
    exact safe_of_no_hit _ _ (fun z => le_of_not_gt fun h => no ⟨z,h⟩)
  have upper := safe_sample_count x h0 k S safe
  have estimate := sample_pell_words (7/9) seven_ninths_phase h0 p q hp hq pell N k scale S (filter_subset ..)
  exact (Nat.pow_le_pow_left starts 2).trans
    (estimate.trans (Nat.mul_le_mul_right _ upper))

end DecimalBlocks.PellReturnEndpoint
