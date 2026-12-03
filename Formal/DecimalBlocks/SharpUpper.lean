import DecimalBlocks.LinearOrbit

namespace DecimalBlocks

/-- Removing a factor ten advances the same word's occurrence by one place. -/
theorem radixBlock_mul_ten_shift (x : ℝ) (n k : ℕ) :
    radixBlock 10 n k (10*x) = radixBlock 10 (n+1) k x := by
  rw [radixBlock_eq_floor_fract,radixBlock_eq_floor_fract]
  have h : (10:ℝ)^n*(10*x)=10^(n+1)*x := by rw [pow_succ]; ring
  simpa using congrArg (fun z : ℝ => ⌊(10:ℝ)^k*Int.fract z⌋) h

/-- If a uniform bound is a positive multiple of ten, its last candidate is
redundant: divide that multiplier by ten and advance the starting position. -/
theorem UniformBlockBound.drop_terminal_zero (k : ℕ) (v : ℤ) (t : ℕ) (ht : 0<t)
    (all : UniformBlockBound 10 k v (10*t)) : UniformBlockBound 10 k v (10*t-1) := by
  intro x irr
  obtain ⟨m,hm,hmM,often⟩ := all x irr
  by_cases top : m=10*t
  · subst m
    refine ⟨t,ht,by omega,?_⟩
    intro N
    obtain ⟨n,hn,hit⟩ := often N
    refine ⟨n+1,by omega,?_⟩
    rw [←radixBlock_mul_ten_shift]
    convert hit using 2; push_cast; ring
  · exact ⟨m,hm,by omega,often⟩

/-- Turning arbitrarily late hits over a finite list into one fixed multiplier
also works when the individual visits were obtained from different grids. -/
private theorem fixed_of_arbitrarily_late {k M : ℕ} {v : ℤ} {x : ℝ}
    (visit : ∀ N : ℕ, ∃ m : ℕ, 0<m ∧ m≤M ∧ ∃ n ≥ N, radixBlock 10 n k ((m:ℝ)*x)=v) :
    HasBlockMultiplier 10 k M v x := by
  classical
  by_contra fail
  have stop (i : Fin M) : ∃ N : ℕ, ∀ n ≥ N, radixBlock 10 n k (((i.val+1:ℕ):ℝ)*x) ≠ v := by
    by_contra! bad
    exact fail ⟨i.val+1,by omega,by omega,bad⟩
  choose cutoff after using stop
  let N := Finset.univ.sup cutoff
  obtain ⟨m,hm,hmM,n,hn,hit⟩ := visit N
  let i : Fin M := ⟨m-1,by omega⟩
  have hi : i.val+1=m := by dsimp [i]; omega
  have hN : cutoff i ≤ N := Finset.le_sup (Finset.mem_univ i)
  apply after i n (hN.trans hn)
  simpa only [hi] using hit

/-- Every specified decimal word of length k has one fixed multiplier at most
11·10^k−1 giving infinitely many, possibly overlapping, occurrences. -/
theorem uniformBlockBound_eleven (k v : ℕ) (hv : v < 10^k) :
    UniformBlockBound 10 k (v:ℤ) (11*10^k-1) := by
  cases k with
  | zero =>
    have hv0 : v=0 := by simp at hv; omega
    subst v
    intro x _
    refine ⟨1,by decide,by decide,?_⟩
    exact fun N => ⟨N,le_rfl,by simp [radixBlock]⟩
  | succ k =>
    let B := 10^(k+1)
    let D := 11*10^k
    have hB : 0<B := by dsimp [B]; positivity
    have hD : 0<D := by dsimp [D]; positivity
    have link : 10*D=11*B := by dsimp [D,B]; rw [pow_succ]; ring
    change UniformBlockBound 10 (k+1) (v:ℤ) (11*B-1)
    intro x irr
    apply fixed_of_arbitrarily_late
    intro N
    obtain ⟨n,hn,r,lo,hi,dist⟩ := decimalTail_linear_approximation D hD irr N
    have near : |decimalTail x n-(r.num:ℝ)/(r.den:ℝ)| ≤ 1/(11*(B:ℝ)*r.den) := by
      rw [Rat.cast_def,link] at dist
      push_cast at dist
      convert dist using 1; ring
    obtain ⟨m,hm,hmq,left,right⟩ := linearHit_eleven B v r.den r.num (decimalTail x n)
      hB hv (by omega) r.reduced near
    refine ⟨m,hm,by omega,n,hn,?_⟩
    apply (radixBlock_mul_eq_iff_tail 10 n (k+1) (by decide) (m:ℤ) (v:ℤ) x).mpr
    simpa [B,decimalTail] using And.intro left right

end DecimalBlocks
