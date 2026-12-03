import DecimalBlocks.PrimeWindowRampSieve

namespace DecimalBlocks.PrimeWindowRampFactors

private def rep (u : ℕ) : ℕ := 10^u-1

private theorem rep_dvd {u v : ℕ} (divides : u ∣ v) : rep u ∣ rep v := by
  obtain ⟨w,rfl⟩ := divides
  exact nat_pow_one_sub_dvd_pow_mul_sub_one 10 u w

private theorem rep_cast (b u : ℕ) : (rep u : ZMod b) = (10 : ZMod b)^u-1 := by
  unfold rep
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 1 ≤ 10))]
  push_cast
  rfl

/-- Lifting a product of two repunits to a single power costs their actual
gcd, which is another repunit on the gcd of the two *indices*. -/
theorem product_period {b u v : ℕ} (hit : b ∣ (10^u-1)*(10^v-1)) :
    orderOf (10 : ZMod b) ∣ u.lcm v * (10^(u.gcd v)-1) := by
  change b ∣ rep u * rep v at hit
  change orderOf (10 : ZMod b) ∣ u.lcm v * rep (u.gcd v)
  have gcdRep : (rep u).gcd (rep v) = rep (u.gcd v) :=
    Nat.pow_sub_one_gcd_pow_sub_one 10 u v
  have lc : (rep u).lcm (rep v) ∣ rep (u.lcm v) := Nat.lcm_dvd
    (rep_dvd (Nat.dvd_lcm_left u v)) (rep_dvd (Nat.dvd_lcm_right u v))
  have both : b ∣ rep (u.gcd v)*rep (u.lcm v) := by
    rw [← Nat.gcd_mul_lcm (rep u) (rep v),gcdRep] at hit
    exact hit.trans (Nat.mul_dvd_mul_left _ lc)
  have gdl : rep (u.gcd v) ∣ rep (u.lcm v) :=
    rep_dvd ((Nat.gcd_dvd_left u v).trans (Nat.dvd_lcm_left u v))
  have square : b ∣ (rep (u.lcm v))^2 := by
    rw [pow_two]
    exact both.trans (Nat.mul_dvd_mul gdl dvd_rfl)
  have flat := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr square
  have lin := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr both
  push_cast at flat lin
  rw [rep_cast] at flat
  rw [rep_cast b (u.lcm v)] at lin
  have step := PrimeWindowHalfDen.affine_orbit ((10:ZMod b)^(u.lcm v)) 1
    (by simpa using flat) (rep (u.gcd v))
  apply orderOf_dvd_of_pow_eq_one
  rw [pow_mul]
  simpa [lin] using step

/-- The cofactor of a in a|c*x that is not already provided by c must
divide x, including common prime powers with unequal valuations. -/
theorem quotient_dvd {a c x : ℕ} (apos : 0 < a) (raw : a ∣ c*x) :
    a / a.gcd c ∣ x := by
  let g := a.gcd c
  have gp : 0 < g := Nat.gcd_pos_of_pos_left c apos
  have ca : g*(a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
  have cc : g*(c/g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
  have h : g*(a/g) ∣ g*((c/g)*x) := by
    rw [ca,← mul_assoc,cc]
    exact raw
  exact (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left gp h)

/-- The full ordinary period forces its large-prime part to occur in the
repunit at gcd(t,h), simultaneously for the label and the intercept period. -/
theorem large_part_shared_order {b q t h m : ℕ}
    (hit : b ∣ (10^(q*t)-1)*(10^h-1))
    (part : m ∣ orderOf (10 : ZMod b)) (qh : q.Coprime h)
    (cop : m.Coprime (q*(t.lcm h))) :
    orderOf (10 : ZMod m) ∣ t.gcd h := by
  have scaled : (q*t).lcm h ∣ q*(t.lcm h) := Nat.lcm_dvd
    (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_left t h))
    ((Nat.dvd_lcm_right t h).trans (dvd_mul_left _ _))
  have raw := part.trans (product_period hit)
  rw [Nat.Coprime.gcd_mul_left_cancel t qh] at raw
  have cut : m ∣ rep (t.gcd h) := cop.dvd_of_dvd_mul_left
    (raw.trans (Nat.mul_dvd_mul scaled dvd_rfl))
  have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr cut
  rw [rep_cast] at hz
  exact orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp hz)

/-- The signed norm of a genuine prime row cannot vanish at a smaller
rational prime, including negative signed Pell norms. -/
theorem prime_norm_avoids_root {l : ℕ} (hl : l.Prime) {P Q : ℤ}
    (hp : (P^2-2*Q^2).natAbs.Prime) (smaller : l < (P^2-2*Q^2).natAbs)
    {y : ZMod l} (root : y^2=2) :
    (P : ZMod l) ≠ y*(Q : ZMod l) := by
  intro bad
  have zero : ((P^2-2*Q^2 : ℤ) : ZMod l) = 0 := by
    push_cast
    rw [bad,mul_pow,root,sub_self]
  have divides := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero)
  rcases hp.eq_one_or_self_of_dvd l divides with one | equal
  · exact hl.ne_one one
  · omega

/-- Once the exponential coordinate is fixed, a nonzero drift eliminates
one specific index in the residue field for each chosen square root. -/
theorem affine_forbidden_index {l : ℕ} [Fact l.Prime] {slope : ZMod l}
    (nz : slope ≠ 0) (offset y Q : ZMod l) :
    ∃! n : ZMod l, offset + slope*n = y*Q := by
  refine ⟨(y*Q-offset)/slope, ?_, ?_⟩
  · field_simp
  · intro n eq
    apply (eq_div_iff nz).mpr
    linear_combination eq

/-- A nonzero rational slope in the ramp normalization is integral after
adding the exponential coordinate back, for every extrapolated index. -/
theorem all_indices_integral {a b u c : ℤ} (hb : b ≠ 0) (flat : b ∣ u^2)
    (q d n : ℕ) :
    ∃ m : ℤ, (m:ℚ) = (a:ℚ)/b*((1+(u:ℚ))^(q*d*n)-1) +
      (q:ℚ)*n*(c-(d:ℚ)*u*((a:ℚ)/b)) := by
  obtain ⟨k,hk⟩ := flat.trans (PrimeWindowRampSieve.binomial_remainder u (q*d*n))
  refine ⟨a*k + (q:ℤ)*n*c, ?_⟩
  have hk' : (1+(u:ℚ))^(q*d*n)-1-(q:ℚ)*d*n*u=(b:ℚ)*k := by exact_mod_cast hk
  have bn : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  linear_combination -(a:ℚ)*hk'

private theorem scaled_gcd {a C D x y : ℕ} (first : a ∣ C*x) (second : a ∣ D*y) :
    a ∣ (C*D)*x.gcd y := by
  rw [← Nat.gcd_mul_left]
  apply Nat.dvd_gcd
  · obtain ⟨k,hk⟩ := first
    exact ⟨D*k, by linear_combination D*hk⟩
  · obtain ⟨k,hk⟩ := second
    exact ⟨C*k, by linear_combination C*hk⟩

/-- Two independent scaled repunit divisibilities on the same source
force their gcd index to retain all but the product of the two scales.
Intersecting once more with the source period is exact. -/
theorem pair_common_factor {den C D s t u : ℕ}
    (step : den ∣ 10^s-1) (first : den ∣ C*(10^t-1)) (second : den ∣ D*(10^u-1)) :
    den ∣ (C*D)*(10^(s.gcd (t.gcd u))-1) := by
  have pair := scaled_gcd first second
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at pair
  have both := scaled_gcd (C := 1) (by simpa using step) pair
  simpa [Nat.pow_sub_one_gcd_pow_sub_one] using both

/-- Complete the two roots without duplicating a class in the fiber Q=0.
This is the algebraic part of the two-root upper sieve. -/
theorem completed_targets_distinct {l : ℕ} [Fact l.Prime]
    (two : (2 : ZMod l) ≠ 0) {y : ZMod l} (split : y^2 = 2) (Q : ZMod l) :
    y*Q ≠ (if Q = 0 then 1 else -(y*Q)) := by
  by_cases zero : Q = 0
  · simp [zero]
  · rw [if_neg zero]
    intro eq
    have twice : (2 : ZMod l)*(y*Q) = 0 := by linear_combination eq
    have prod := (mul_eq_zero.mp twice).resolve_left two
    have yz := (mul_eq_zero.mp prod).resolve_right zero
    exact two (by simpa [yz] using split.symm)

end DecimalBlocks.PrimeWindowRampFactors
