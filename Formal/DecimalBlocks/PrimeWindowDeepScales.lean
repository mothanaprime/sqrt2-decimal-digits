import DecimalBlocks.PrimeWindowEndpointLabels

namespace DecimalBlocks.PrimeWindowDeepScales

/-- At lag 1+s*v the repunit has the two-term expression giving the
exact signed nearest-integer error in the periodic word. -/
theorem lag_repunit (s v : ℕ) :
    (10:ℤ)^(1+s*v)-1 =
      9+10*(10^s-1)*(∑ j ∈ Finset.range v, ((10:ℤ)^s)^j) := by
  rw [pow_add, pow_one, pow_mul]
  linear_combination -10 * geom_sum_mul ((10:ℤ)^s) v

theorem cleared_error (L U G : ℤ) :
    (U*L+1)*(9+10*U*G)-U*(L*(9+10*U*G)+10*G) = 9 := by ring

/-- The same fixed Pell form has different leading size when the sampling
point varies. The first term vanishes precisely at a root of x^2 = 2. -/
theorem fixed_norm_at_sample (x Q e : ℝ) :
    (x*Q+e)^2-2*Q^2 = (x^2-2)*Q^2+2*x*Q*e+e^2 := by ring

/-- The geometric sum at 10^s is v modulo 3. -/
theorem geometric_sum_mod_three (s v : ℕ) :
    (((∑ j ∈ Finset.range v, ((10:ℕ)^s)^j : ℕ) : ZMod 3)) = (v : ZMod 3) := by
  simp [show (10:ZMod 3) = 1 by decide]

/-- Exact coprimality with the original, unreduced denominator. -/
theorem primitive_periodic_row (L U G i : ℕ) (lastDigit : L % 10 = 1)
    (avoidThree : ¬3 ∣ G) :
    Nat.Coprime (L*(9+10*U*G)+10*G) (10^i*(9+10*U*G)) := by
  let d := 9+10*U*G
  let p := L*d+10*G
  have pmod : p%10=9 := by simp [p,d,Nat.add_mod,Nat.mul_mod,lastDigit]
  have pten : p.Coprime 10 := by
    change Nat.gcd p 10 = 1
    rw [Nat.gcd_comm p 10, Nat.gcd_rec 10 p, pmod]
    decide
  have gthree : G.Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr avoidThree).symm
  have g9 : G.Coprime 9 := by
    simpa using gthree.pow_right 2
  have good : (10*G).Coprime 9 := Nat.coprime_mul_iff_left.mpr ⟨by decide, g9⟩
  have pd : p.Coprime d := by
    dsimp [p]
    rw [Nat.coprime_mul_right_add_left]
    dsimp [d]
    rw [show 10*U*G=(10*G)*U by ring, Nat.coprime_add_mul_left_right]
    exact good
  exact Nat.coprime_mul_iff_right.mpr ⟨pten.pow_right i, pd⟩

/-- Separating the new Fourier frequency from the restricted old
frequencies and the test frequency, without assumptions about their signs. -/
theorem new_frequency_gap (X t old : ℝ) (h : ℤ) (hn : h ≠ 0)
    (hx : 0 ≤ X) (test : |t| ≤ X/4) (past : |old| ≤ X/4) :
    X/2 ≤ |t+old+(h:ℝ)*X| := by
  have hi : 1 ≤ (|h| : ℤ) := by
    have := abs_pos.mpr hn
    omega
  have hr : (1:ℝ) ≤ |(h:ℝ)| := by exact_mod_cast hi
  have term : X ≤ |(h:ℝ)*X| := by
    rw [abs_mul, abs_of_nonneg hx]
    simpa using mul_le_mul_of_nonneg_right hr hx
  have parts : |t+old| ≤ X/2 := by linarith [abs_add_le t old]
  have tri := abs_sub (t+old+(h:ℝ)*X) (t+old)
  rw [show t+old+(h:ℝ)*X-(t+old) = (h:ℝ)*X by ring] at tri
  linarith only [term,parts,tri]

/-- Substitution by a continued-fraction matrix scales the discriminant
of the norm form of sqrt 2 - 1 by the determinant squared. -/
theorem discriminant_eight (a b c d : ℤ) :
    (2*a*b+2*(a*d+b*c)-2*c*d)^2 -
      4*(a^2+2*a*c-c^2)*(b^2+2*b*d-d^2) = 8*(a*d-b*c)^2 := by ring

/-- The local sieve uses at most two trace residues even when both
roots exist. This bound also covers a repeated root. -/
theorem two_bad_trace_classes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a b c : F) (ha : a ≠ 0) :
    (Finset.univ.filter (fun L : F => (a*L+b)^2=c)).card ≤ 2 := by
  classical
  by_cases ex : ∃ L : F, (a*L+b)^2=c
  · obtain ⟨z,hz⟩ := ex
    have incl : Finset.univ.filter (fun L : F => (a*L+b)^2=c) ⊆
        {z, (-(a*z+b)-b)/a} := by
      intro L hL
      have hh := (Finset.mem_filter.mp hL).2.trans hz.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl (mul_left_cancel₀ ha (add_right_cancel h))
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        apply Or.inr
        apply (eq_div_iff ha).mpr
        linear_combination h
    exact (Finset.card_le_card incl).trans (Finset.card_insert_le .. |>.trans (by simp))
  · have empty : Finset.univ.filter (fun L : F => (a*L+b)^2=c) = ∅ := by
      ext x
      have hx : ¬ (a*x+b)^2=c := fun h => ex ⟨x,h⟩
      simp [hx]
    simp [empty]

end DecimalBlocks.PrimeWindowDeepScales
