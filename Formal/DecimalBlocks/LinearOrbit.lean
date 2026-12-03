import DecimalBlocks.LinearHit
import DecimalBlocks.ForcingCriterion
import DecimalBlocks.Complement
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic

namespace DecimalBlocks

noncomputable section

/-- A given irrational is uniformly separated from all rationals of bounded
denominator. Multiplication by D! puts every such rational on the integer grid. -/
theorem bounded_denominator_separation {a : ℝ} (ha : Irrational a) (D : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℚ, r.den ≤ D → ε ≤ |a-r| := by
  let F := D.factorial
  have hp : 0<F := Nat.factorial_pos _
  have hF : (0:ℝ)<F := by exact_mod_cast hp
  have irr : Irrational ((F:ℝ)*a) := ha.natCast_mul (Nat.ne_of_gt hp)
  let t := (F:ℝ)*a
  have hn : t ≠ (round t : ℤ) := irr.ne_int _
  refine ⟨|t-round t|/(F:ℝ),div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) hF,?_⟩
  intro r hr
  obtain ⟨u,hu⟩ := Nat.dvd_factorial r.den_pos hr
  change F=r.den*u at hu
  have d0 : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hcast : ((r.num*(u:ℤ):ℤ):ℝ) = (F:ℝ)*(r:ℝ) := by
    rw [Rat.cast_def,hu]
    push_cast
    field_simp
    ring
  have h := round_le t (r.num*(u:ℤ))
  rw [hcast, show t-(F:ℝ)*r = F*(a-r) by dsimp [t]; ring, abs_mul, abs_of_pos hF] at h
  exact (div_le_iff₀ hF).mpr (by simpa [mul_comm] using h)

/-- Normalized approximation error; no division is needed when pulling it back. -/
private def Accurate (Q : ℕ) (y : ℝ) (r : ℚ) : Prop :=
  (Q:ℝ)*(r.den:ℝ)*|y-r| ≤ 1

private theorem dirichlet_start (Q : ℕ) (hQ : 0<Q) (y : ℝ) :
    ∃ r : ℚ, r.den ≤ Q ∧ Accurate Q y r := by
  obtain ⟨r,err,hden⟩ := Real.exists_rat_abs_sub_le_and_den_le y hQ
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hQr : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have bound := (le_div_iff₀ (by positivity)).mp err
  refine ⟨r,hden,?_⟩
  unfold Accurate
  calc _ ≤ ((Q:ℝ)+1)*(r.den:ℝ)*|y-r| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hd.le) (abs_nonneg _)
       _ ≤ _ := by linarith only [bound]

/-- Pull back by one decimal digit. Reduction of the rational can decrease
the denominator and the normalized error. -/
private theorem pullback (Q : ℕ) (a : ℝ) (r : ℚ) (good : Accurate Q (Int.fract (10*a)) r) :
    ∃ s : ℚ, s.den ≤ 10*r.den ∧ Accurate Q a s ∧
      10*|a-s| = |Int.fract (10*a)-r| := by
  let d : ℤ := ⌊10*a⌋
  let s : ℚ := ((d:ℚ)+r)*(1/10)
  have ha := Rat.add_den_dvd (d:ℚ) r
  have hm := Rat.mul_den_dvd ((d:ℚ)+r) (1/10)
  have eqten : (1/10:ℚ).den=10 := by decide +kernel
  rw [Rat.den_intCast,one_mul] at ha
  rw [eqten] at hm
  have hs : s.den ≤ 10*r.den := by
    apply Nat.le_of_dvd (by have := r.den_pos; omega)
    exact hm.trans (by simpa [Nat.mul_comm] using Nat.mul_dvd_mul_right ha 10)
  have hdiff : 10*(a-(s:ℝ)) = Int.fract (10*a)-(r:ℝ) := by
    dsimp [s,d]
    push_cast
    unfold Int.fract
    ring
  have scale := congrArg abs hdiff
  rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(10:ℝ))] at scale
  refine ⟨s,hs,?_,scale⟩
  unfold Accurate at *
  have hsr : (s.den:ℝ) ≤ 10*r.den := by exact_mod_cast hs
  calc (Q:ℝ)*(s.den:ℝ)*|a-s| ≤ (Q:ℝ)*(10*r.den)*|a-s| :=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsr (by positivity)) (abs_nonneg _)
       _ = (Q:ℝ)*r.den * (10*|a-s|) := by ring
       _ ≤ _ := by rw [scale]; exact good

/-- A separation estimate at time N puts an explicit deadline on finding
a denominator in the packing range. -/
theorem decimalTail_approximation_between (D : ℕ) (hD : 0<D) (x : ℝ) (N T : ℕ)
    (sep : ∀ s : ℚ, s.den ≤ D → 1 < ((10*D:ℕ):ℝ) * ((10:ℝ)^T * |decimalTail x N-s|)) :
    ∃ n ≥ N, n ≤ N+T ∧ ∃ r : ℚ, D < r.den ∧ r.den ≤ 10*D ∧
      |decimalTail x n-r| ≤ 1/((10*D:ℕ):ℝ)/r.den := by
  let Q := 10*D
  have hQ : 0<Q := by dsimp [Q]; omega
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  by_contra fail
  have small {n : ℕ} (hn : N≤n) (hnT : n≤N+T) (r : ℚ) (upper : r.den ≤ Q)
      (good : Accurate Q (decimalTail x n) r) : r.den ≤ D := by
    by_contra! big
    apply fail
    refine ⟨n,hn,hnT,r,big,upper,?_⟩
    change |decimalTail x n-r| ≤ 1/(Q:ℝ)/r.den
    rw [div_div,le_div_iff₀ (by positivity : 0 < (Q:ℝ)*(r.den:ℝ))]
    simpa [Accurate,mul_comm] using good
  have descend (t : ℕ) (ht : t≤T) (r : ℚ) (hden : r.den ≤ D)
      (good : Accurate Q (decimalTail x (N+t)) r) :
      ∃ s : ℚ, s.den ≤ D ∧ (10:ℝ)^t * |decimalTail x N-s| = |decimalTail x (N+t)-r| := by
    induction t generalizing r with
    | zero => exact ⟨r,hden,by simp⟩
    | succ t ih =>
      rw [←Nat.add_assoc,decimalTail_step] at good ⊢
      obtain ⟨r',hd',good',sh⟩ := pullback Q _ r good
      have maxden : r'.den ≤ Q := hd'.trans (Nat.mul_le_mul_left 10 hden)
      obtain ⟨s,hs,he⟩ := ih (by omega) r' (small (by omega) (by omega) r' maxden good') good'
      refine ⟨s,hs,?_⟩
      calc _ = 10*((10:ℝ)^t*|decimalTail x N-s|) := by rw [pow_succ]; ring
           _ = _ := by rw [he,sh]
  obtain ⟨r,hd,good⟩ := dirichlet_start Q hQ (decimalTail x (N+T))
  obtain ⟨s,hs,he⟩ := descend T le_rfl r (small (by omega) le_rfl r hd good) good
  have one : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have bound : (Q:ℝ)*|decimalTail x (N+T)-r| ≤ 1 := by
    calc _ = (Q:ℝ)*1*|decimalTail x (N+T)-r| := by ring
         _ ≤ (Q:ℝ)*r.den*|decimalTail x (N+T)-r| :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left one hQr.le) (abs_nonneg _)
         _ ≤ _ := good
  have impossible := sep s hs
  rw [he] at impossible
  exact (not_lt_of_ge bound) impossible

/-- At arbitrarily late decimal shifts a reduced rational approximation exists
with denominator strictly between D and 10D (upper endpoint included). -/
theorem decimalTail_linear_approximation (D : ℕ) (hD : 0<D) {x : ℝ}
    (hirr : Irrational x) (N : ℕ) :
    ∃ n ≥ N, ∃ r : ℚ, D < r.den ∧ r.den ≤ 10*D ∧
      |decimalTail x n-r| ≤ 1/((10*D:ℕ):ℝ)/r.den := by
  obtain ⟨eps,ep,sep⟩ := bounded_denominator_separation (decimalTail_irrational hirr N) D
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (1/eps) (by norm_num : (1:ℝ)<10)
  obtain ⟨n,hn,_,r,hr⟩ := decimalTail_approximation_between D hD x N t (fun s hs =>
    ((div_lt_iff₀ ep).mp ht).trans_le
      ((mul_le_mul_of_nonneg_left (sep s hs) (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ 10*D by omega)))))
  exact ⟨n,hn,r,hr⟩

/-- An explicit linear multiplier bound for a prescribed k-place decimal word,
with the same multiplier witnessing arbitrarily late occurrences. -/
theorem uniformBlockBound_twenty (k v : ℕ) (hv : v < 10^k) :
    UniformBlockBound 10 k (v:ℤ) (20*10^k) := by
  classical
  intro x irr
  let B := 10^k
  have hB : 0<B := by dsimp [B]; positivity
  have visits (N : ℕ) : ∃ m : ℕ, 0<m ∧ m≤20*B ∧ ∃ n ≥ N,
      radixBlock 10 n k ((m:ℝ)*x) = (v:ℤ) := by
    obtain ⟨n,hn,r,lo,hi,dist⟩ := decimalTail_linear_approximation (2*B) (by omega) irr N
    have hq : r.den ≤ 20*B := by omega
    have close : |decimalTail x n-(r.num:ℝ)/(r.den:ℝ)| ≤ 1/(20*(B:ℝ)*r.den) := by
      rw [Rat.cast_def] at dist
      push_cast at dist
      convert dist using 1; ring
    obtain ⟨m,hm,hmq,left,right⟩ := linearHit_of_rational_approx B v r.den r.num
      (decimalTail x n) hB hv lo.le hq r.reduced close
    refine ⟨m,hm,hmq.trans hq,n,hn,?_⟩
    apply (radixBlock_mul_eq_iff_tail 10 n k (by decide) (m:ℤ) (v:ℤ) x).mpr
    simpa [B,decimalTail] using And.intro left right
  change HasBlockMultiplier 10 k (20*B) (v:ℤ) x
  by_contra fail
  have stop (i : Fin (20*B)) : ∃ N : ℕ, ∀ n ≥ N, radixBlock 10 n k (((i.val+1:ℕ):ℝ)*x) ≠ (v:ℤ) := by
    by_contra! bad
    exact fail ⟨i.val+1,by omega,by omega,bad⟩
  choose cutoff after using stop
  let N := Finset.univ.sup cutoff
  obtain ⟨m,hm,hmM,n,hn,hit⟩ := visits N
  let i : Fin (20*B) := ⟨m-1,by omega⟩
  have hi : i.val+1=m := by dsimp [i]; omega
  have hN : cutoff i ≤ N := Finset.le_sup (Finset.mem_univ i)
  apply after i n (hN.trans hn)
  simpa only [hi] using hit

end
end DecimalBlocks
