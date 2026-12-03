import DecimalBlocks.DoubleDigitWords

namespace DecimalBlocks.TwoMarkers

open Finset Filter
open scoped Topology

/-- Doubling creates a seven exactly when a 3 or an 8 is followed by a digit
of at least 5. This holds for the standard expansion of any nonnegative real. -/
theorem doubled_seven_iff (x : ℝ) (n : ℕ) :
    decimalDigit (2*x) n = 7 ↔
      (decimalDigit x n = 3 ∨ decimalDigit x n = 8) ∧ 5 ≤ decimalDigit x (n+1) := by
  have eq : decimalPrefix (2*x) (n+1) = decimalPrefix x (n+1+1)/5 := by
    unfold decimalPrefix
    rw [← Nat.floor_div_natCast]
    congr 1
    push_cast
    rw [pow_succ (10 : ℝ) (n+1)]
    ring
  have rel := decimalPrefix_succ_div x (n+1)
  unfold decimalDigit
  rw [eq]
  omega

/-- Multipliers m in the interval with both m*x and 2*m*x eventually
missing seven, counted against the finite two-multiplier language. -/
theorem doubled_exceptional_windows (x : ℝ) (hx : 0≤x) (irr : Irrational x)
    (a r : ℕ) (S : Finset ℕ) (short : ∀ i∈S, i<10^r)
    (avoid : ∀ i∈S, ∀ᶠ n : ℕ in atTop,
      decimalDigit (((a+i:ℕ):ℝ)*x) n ≠ 7 ∧
      decimalDigit (2*(((a+i:ℕ):ℝ)*x)) n ≠ 7) :
    S.card ≤ 11*(safeWords r).card := by
  apply exceptional_word_windows x hx irr a r (safeWords r) S short
  intro i hi
  obtain ⟨N,cut⟩ := eventually_atTop.mp (avoid i hi)
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn => mem_safeWords.mpr ⟨?_,?_⟩⟩
  · intro j heq
    exact (cut (n+j.val) (by omega)).1 (congrArg Fin.val heq)
  · intro j hj hd
    have nd : decimalDigit (((a+i:ℕ):ℝ)*x) (n+j)=3 ∨ decimalDigit (((a+i:ℕ):ℝ)*x) (n+j)=8 :=
      hd.imp (congrArg Fin.val) (congrArg Fin.val)
    change decimalDigit (((a+i:ℕ):ℝ)*x) (n+(j+1)) < 5
    by_contra! hb
    apply (cut (n+j) (by omega)).2
    exact (doubled_seven_iff _ _).mpr ⟨nd,by simpa [Nat.add_assoc] using hb⟩

/-- Membership of {y} in the accumulation set of the decimal tails of x. -/
def IsDecimalLimit (x y : ℝ) : Prop :=
  ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧
    Tendsto (fun j => decimalTail x (t j)) atTop (𝓝 (Int.fract y))

private theorem digit_of_shifted_multiple (x : ℝ) (hx : 0≤x) (s n m : ℕ) :
    decimalDigit ((m:ℝ)*decimalTail x s) n = decimalDigit ((m:ℝ)*x) (s+n) := by
  have pos : 0 ≤ (m:ℝ)*decimalTail x s := mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
  rw [decimalDigit_eq_tail_floor pos,
      decimalDigit_eq_tail_floor (mul_nonneg (Nat.cast_nonneg m) hx)]
  congr 2
  unfold decimalTail
  have shift : (10:ℝ)^(s+n)*(m*x) =
      (10:ℝ)^n*(m*Int.fract ((10:ℝ)^s*x))+
      (((10:ℤ)^n*(m:ℤ)*⌊(10:ℝ)^s*x⌋ : ℤ):ℝ) := by
    simp only [Int.fract,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,pow_add]
    ring
  rw [shift,Int.fract_add_intCast]

/-- Every irrational accumulation point inherits complete avoidance from a
fixed multiplier that only eventually avoids 7 along the original orbit. -/
theorem limit_avoids {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (irr : Irrational y)
    (hlim : IsDecimalLimit x y) (m : ℕ)
    (avoid : ∀ᶠ n : ℕ in atTop, decimalDigit ((m:ℝ)*x) n ≠ 7) (n : ℕ) :
    decimalDigit ((m:ℝ)*y) n ≠ 7 := by
  by_cases hm : m=0
  · simp [hm,decimalDigit,decimalPrefix]
  obtain ⟨p,pinf,conv⟩ := hlim
  let z := Int.fract y
  have zirr : Irrational z := by
    simpa [z,decimalTail] using decimalTail_irrational irr 0
  have mirr : Irrational ((m:ℝ)*z) := zirr.natCast_mul hm
  let c := (10:ℝ)^(n+1)*((m:ℝ)*z)
  have cirr : Irrational c := by
    simpa [c] using mirr.natCast_mul (m:=10^(n+1)) (by positivity)
  have cn : 0≤c := mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))
  have lower : (⌊c⌋₊:ℝ)<c := lt_of_le_of_ne (Nat.floor_le cn) (Ne.symm (cirr.ne_nat _))
  have upper := Nat.lt_floor_add_one c
  have scaled : Tendsto (fun j => (10:ℝ)^(n+1)*((m:ℝ)*decimalTail x (p j))) atTop (𝓝 c) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul conv)
  obtain ⟨N,hN⟩ := eventually_atTop.mp avoid
  have late : ∀ᶠ j : ℕ in atTop, N ≤ p j := pinf.eventually_ge_atTop N
  obtain ⟨j,lo,up,large⟩ := ((scaled.eventually_const_lt lower).and
    ((scaled.eventually_lt_const upper).and late)).exists
  have pos : 0 ≤ (10:ℝ)^(n+1)*((m:ℝ)*decimalTail x (p j)) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (Int.fract_nonneg _))
  have f := (Nat.floor_eq_iff pos).mpr ⟨lo.le,up⟩
  have digits : decimalDigit ((m:ℝ)*decimalTail x (p j)) n = decimalDigit ((m:ℝ)*z) n :=
    congrArg (fun k : ℕ => k%10) f
  rw [digit_of_shifted_multiple x hx] at digits
  have zero : decimalDigit ((m:ℝ)*z) n = decimalDigit ((m:ℝ)*y) n := by
    simpa [decimalTail,z] using digit_of_shifted_multiple y hy 0 n m
  exact fun eq => hN (p j+n) (by omega) (digits.trans (zero.trans eq))

/-- A simultaneous irrational witness in the tail limit set, with its
double, gives the two-multiplier bound for *all* exceptional multipliers of x. -/
theorem exceptional_of_doubled_limit {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (irr : Irrational y) (one : IsDecimalLimit x y) (two : IsDecimalLimit x (2*y))
    (a r : ℕ) (S : Finset ℕ) (short : ∀ i∈S, i<10^r)
    (avoid : ∀ i∈S, ∀ᶠ n : ℕ in atTop, decimalDigit (((a+i:ℕ):ℝ)*x) n ≠ 7) :
    S.card ≤ 11*(safeWords r).card := by
  apply doubled_exceptional_windows y hy irr a r S short
  intro i hi
  apply Eventually.of_forall
  intro n
  refine ⟨limit_avoids hx hy irr one _ (avoid i hi) n,?_⟩
  have ir2 : Irrational (2*y) := by simpa using irr.natCast_mul (m:=2) (by decide)
  have twice := limit_avoids hx (by positivity : 0≤2*y) ir2 two _ (avoid i hi) n
  simpa only [mul_left_comm (2:ℝ)] using twice

/-- Convert either window estimate above to a uniform epsilon bound. -/
theorem count_windows_little_o (ε : ℝ) (hε : 0<ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ c : ℕ, c ≤ 11*(safeWords r).card → (c:ℝ)<ε*9^r := by
  have lim : Tendsto (fun r : ℕ => 11*(((safeWords r).card:ℝ)/9^r))
        atTop (𝓝 0) := by simpa using safeWords_ratio_zero.const_mul (11:ℝ)
  obtain ⟨R,bound⟩ := eventually_atTop.mp (lim.eventually_lt_const hε)
  refine ⟨R,fun r hr c hc => ?_⟩
  have hc' : (c:ℝ) ≤ 11*((safeWords r).card:ℝ) := by exact_mod_cast hc
  have h := bound r hr
  rw [← mul_div_assoc] at h
  exact lt_of_le_of_lt hc' ((div_lt_iff₀ (by positivity)).mp h)

/-- Uniform little-o for the simultaneous exceptional set. -/
theorem doubled_exceptional_little_o (ε : ℝ) (hε : 0<ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (x : ℝ), 0≤x → Irrational x → ∀ (a : ℕ) (S : Finset ℕ),
      (∀ i∈S, i<10^r) →
      (∀ i∈S, ∀ᶠ n : ℕ in atTop, decimalDigit (((a+i:ℕ):ℝ)*x) n ≠ 7 ∧
        decimalDigit (2*(((a+i:ℕ):ℝ)*x)) n ≠ 7) → (S.card:ℝ)<ε*9^r := by
  obtain ⟨R,bound⟩ := count_windows_little_o ε hε
  exact ⟨R,fun r hr x hx irr a S hs ha =>
    bound r hr _ (doubled_exceptional_windows x hx irr a r S hs ha)⟩

/-- Uniform little-o for all exceptions under the doubled limit-point hypothesis. -/
theorem doubled_limit_little_o (ε : ℝ) (hε : 0<ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (x y : ℝ), 0≤x → 0≤y → Irrational y →
      IsDecimalLimit x y → IsDecimalLimit x (2*y) → ∀ (a : ℕ) (S : Finset ℕ),
      (∀ i∈S, i<10^r) →
      (∀ i∈S, ∀ᶠ n : ℕ in atTop, decimalDigit (((a+i:ℕ):ℝ)*x) n ≠ 7) →
      (S.card:ℝ)<ε*9^r := by
  obtain ⟨R,bound⟩ := count_windows_little_o ε hε
  exact ⟨R,fun r hr x y hx hy irr one two a S hs ha =>
    bound r hr _ (exceptional_of_doubled_limit hx hy irr one two a r S hs ha)⟩

end DecimalBlocks.TwoMarkers
