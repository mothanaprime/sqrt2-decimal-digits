import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowPacketCoverage

/-- A noninvertible freely chosen denominator still has at most gcd(M,V)
preimages of any proposed packet target in a complete residue system. -/
theorem denominator_fiber (M V a : ℕ) (hm : 0 < M) :
    ((Finset.range M).filter fun x => V*x ≡ a [MOD M]).card ≤ M.gcd V := by
  let g := M.gcd V
  let d := M/g
  have factor : d*g = M := Nat.div_mul_cancel (Nat.gcd_dvd_left M V)
  have hd : 0<d := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, zero_mul] at factor
    exact (Nat.ne_of_gt hm) factor.symm)
  change _ ≤ g
  rw [← Finset.card_range g]
  apply Finset.card_le_card_of_injOn (fun x : ℕ => x/d)
  · intro x hx
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.mul_comm, factor]
    exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  · intro x hx y hy eq
    have ex := (Finset.mem_filter.mp hx).2
    have ey := (Finset.mem_filter.mp hy).2
    have same : x % d = y % d := (ex.trans ey.symm).cancel_left_div_gcd hm
    change x/d = y/d at eq
    calc
      x = x%d + d*(x/d) := (Nat.mod_add_div x d).symm
      _ = y%d + d*(y/d) := by rw [same,eq]
      _ = y := Nat.mod_add_div y d

/-- The universal upper bound is a radix expansion with all phases fixed
in advance. It applies to the least allowed modulus. -/
theorem radix_packets (B m x : ℕ) (hb : 0<B) (hx : x<B^m) :
    ∃ f : Fin m → ℕ, (∀ i, f i < B) ∧ x = ∑ i, f i * B^i.val := by
  induction m generalizing x with
  | zero =>
    refine ⟨Fin.elim0, (fun i => i.elim0), ?_⟩
    simpa using (show x=0 by simpa using hx)
  | succ m ih =>
    have quot : x/B < B^m := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [pow_succ] using hx)
    obtain ⟨f,hf,ex⟩ := ih (x/B) quot
    refine ⟨Fin.cons (x%B) f, ?_, ?_⟩
    · intro i
      refine Fin.cases (Nat.mod_lt x hb) (fun j => hf j) i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ, pow_succ]
      simp_rw [← Nat.mul_assoc]
      rw [← Finset.sum_mul, ← ex, Nat.mul_comm (x/B) B, Nat.mod_add_div]

/-- Multiplication by a positive norm-one unit maps a balanced test
rectangle exactly into a thin strip without changing the norm. -/
theorem balanced_strip (u v S X N : ℝ) (hs : 0<S)
    (h₁ : X/S<u) (h₂ : u<2*X/S) (h₃ : S/(3*N)<v) (h₄ : v<S/(2*N)) :
    X<S*u ∧ S*u<2*X ∧ 1/(3*N)<v/S ∧ v/S<1/(2*N) ∧ (S*u)*(v/S)=u*v := by
  refine ⟨by simpa [mul_comm] using (div_lt_iff₀ hs).mp h₁,
    by simpa [mul_comm] using (lt_div_iff₀ hs).mp h₂, ?_, ?_, ?_⟩
  · exact (lt_div_iff₀ hs).mpr (by simpa [div_eq_mul_inv, mul_comm] using h₃)
  · exact (div_lt_iff₀ hs).mpr (by simpa [div_eq_mul_inv, mul_comm] using h₄)
  · field_simp
    ring

/-- The prescribed congruence for the denominator is exactly a common
integer multiple with multiplier equal to one modulo L. -/
theorem denominator_lift (Q L t : ℤ) :
    Q+Q*L*t = Q*(1+L*t) ∧ (1+L*t) ≡ 1 [ZMOD L] := by
  constructor
  · ring
  · exact Int.modEq_iff_dvd.mpr ⟨-t, by ring⟩

/-- The preceding decimal step misses every integer when the numerator is
prime to ten and the conjugate lies in the prescribed thin strip. -/
theorem previous_step (P z : ℤ) (N e : ℝ) (hn : 12≤N)
    (hp : ¬ (10:ℤ) ∣ P) (ep : 0<e) (eu : e<1/(2*N)) :
    1/N < |((P:ℝ)-e)/10-(z:ℝ)| := by
  by_contra! small
  have tiny : 1/N ≤ 1/12 := one_div_le_one_div_of_le (by norm_num) hn
  have etiny : e < 1/12 := eu.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have near := abs_le.mp (small.trans tiny)
  have ne : P ≠ 10*z := by
    intro h
    exact hp ⟨z,h⟩
  rcases lt_or_gt_of_ne ne with neg | pos
  · have gap : P ≤ 10*z-1 := by omega
    have gapR : (P:ℝ) ≤ 10*(z:ℝ)-1 := by exact_mod_cast gap
    linarith
  · have gap : 10*z+1 ≤ P := by omega
    have gapR : 10*(z:ℝ)+1 ≤ (P:ℝ) := by exact_mod_cast gap
    linarith

end DecimalBlocks.PrimeWindowPacketCoverage
