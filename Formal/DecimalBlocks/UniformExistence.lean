import DecimalBlocks.Complement
import DecimalBlocks.ForcingCriterion
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic

namespace DecimalBlocks.UniformExistence

/-- If the first two decimal digits are 00 or 99, the two digits agree. -/
private theorem end_digits_agree {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (h : decimalTail x n < 1/100 ∨ 99/100 < decimalTail x n) :
    decimalDigit x (n+1) = decimalDigit x n := by
  rw [decimalDigit_eq_tail_floor hx, decimalDigit_eq_tail_floor hx, decimalTail_step]
  let y := decimalTail x n
  have hy : 0 ≤ y := Int.fract_nonneg _
  have hy' : y < 1 := Int.fract_lt_one _
  change ⌊10*Int.fract (10*y)⌋₊ = ⌊10*y⌋₊
  change y < 1/100 ∨ 99/100 < y at h
  have h10 : 0 ≤ 10*y := by positivity
  rcases h with h | h
  · have hi : ⌊10*y⌋ = (0:ℤ) := Int.floor_eq_iff.mpr ⟨by simpa using h10,by norm_num; linarith⟩
    simp only [Int.fract,hi,Int.cast_zero,sub_zero]
    have h₁ : ⌊10*(10*y)⌋₊=0 := (Nat.floor_eq_iff (by positivity)).mpr ⟨by norm_num; positivity, by norm_num; linarith⟩
    have h₂ : ⌊10*y⌋₊=0 := (Nat.floor_eq_iff h10).mpr ⟨by simpa using h10,by norm_num; linarith⟩
    rw [h₁,h₂]
  · have hi : ⌊10*y⌋ = (9:ℤ) := Int.floor_eq_iff.mpr ⟨by norm_num; linarith,by norm_num; linarith⟩
    simp only [Int.fract,hi,Int.cast_ofNat]
    have h₁ : ⌊10*(10*y-9)⌋₊=9 := (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith,by norm_num; linarith⟩
    have h₂ : ⌊10*y⌋₊=9 := (Nat.floor_eq_iff h10).mpr ⟨by norm_num; linarith,by norm_num; linarith⟩
    rw [h₁,h₂]

/-- An irrational decimal returns arbitrarily late to this fixed closed middle interval. -/
theorem arbitrarily_late_middle {x : ℝ} (hx : 0 ≤ x) (hirr : Irrational x) (N : ℕ) :
    ∃ n ≥ N, 1/100 ≤ decimalTail x n ∧ decimalTail x n ≤ 99/100 := by
  by_contra h
  have same (n : ℕ) (hn : N ≤ n) : decimalDigit x (n+1)=decimalDigit x n := by
    apply end_digits_agree hx
    by_contra! hc
    exact h ⟨n,hn,hc⟩
  apply not_irrational_of_eventuallyConstant_decimalDigit hx _ hirr
  refine ⟨N,decimalDigit x N,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (same n hn).trans ih

private theorem middle_away {y : ℝ} (lo : 1/100 ≤ Int.fract y)
    (hi : Int.fract y ≤ 99/100) (a : ℤ) : 1/100 ≤ |y-a| := by
  simp only [Int.fract] at lo hi
  by_cases h : a ≤ ⌊y⌋
  · have hc : (a:ℝ) ≤ ⌊y⌋ := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : 0 ≤ y-a)]
    linarith
  · have hc : ((⌊y⌋:ℤ):ℝ)+1 ≤ a := by exact_mod_cast (show ⌊y⌋+1 ≤ a by omega)
    rw [abs_of_nonpos (by linarith : y-a ≤ 0)]
    linarith

/-- A positive grid step can enter any interval wider than the step with a
uniformly bounded positive index, even when the left endpoint is zero. -/
private theorem walk {d t : ℝ} {C : ℕ} (hd : 0 < d) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hC : 1 ≤ C*d) : ∃ l : ℕ, 1 ≤ l ∧ l ≤ C+1 ∧ t < l*d ∧ l*d ≤ t+d := by
  let l := ⌊t/d⌋₊
  have low : (l:ℝ) ≤ t/d := Nat.floor_le (div_nonneg ht hd.le)
  have high : t/d < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have small : (l:ℝ) ≤ C := low.trans ((div_le_iff₀ hd).mpr (ht1.trans hC))
  refine ⟨l+1,by omega,by exact Nat.succ_le_succ (by exact_mod_cast small),?_,?_⟩
  · push_cast; exact (div_lt_iff₀ hd).mp high
  · push_cast; have := (le_div_iff₀ hd).mp low; linarith

private theorem fract_add_integer {z u : ℝ} (p : ℤ) (hz : z=u+p)
    (h0 : 0≤u) (h1 : u<1) : Int.fract z=u := by
  rw [hz,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨h0,h1⟩]

/-- One middle return gives a bounded multiplier entering any requested
decimal interval. The bound is elementary and no optimality is asserted. -/
theorem finite_cover {B v : ℕ} (hv : v < B) (y : ℝ)
    (lo : 1/100 ≤ Int.fract ((B.factorial:ℝ)*y))
    (hi : Int.fract ((B.factorial:ℝ)*y) ≤ 99/100) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ B*(100*B.factorial+1) ∧
      (v:ℝ)/B ≤ Int.fract (m*y) ∧ Int.fract (m*y) < ((v:ℝ)+1)/B := by
  let Q := B.factorial
  have hB : 0<B := by omega
  have hBr : (0:ℝ)<B := by exact_mod_cast hB
  obtain ⟨u,hu,huB,he⟩ := Real.exists_nat_abs_mul_sub_round_le y hB
  let p : ℤ := round ((u:ℝ)*y)
  let e := (u:ℝ)*y-p
  change |e| ≤ 1/((B:ℝ)+1) at he
  have esmall : |e| < 1/(B:ℝ) := he.trans_lt (one_div_lt_one_div_of_lt hBr (by linarith))
  obtain ⟨s,hs⟩ := Nat.dvd_factorial hu huB
  change Q=u*s at hs
  have hsQ : s ≤ Q := by rw [hs]; exact Nat.le_mul_of_pos_left _ hu
  have sep := middle_away lo hi ((s:ℤ)*p)
  have eq : (Q:ℝ)*y - ((s:ℤ)*p:ℤ) = s*e := by dsimp [e]; rw [hs]; push_cast; ring
  change 1/100 ≤ |(Q:ℝ)*y-((s:ℤ)*p:ℤ)| at sep
  rw [eq, abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at sep
  have ep : 0 < |e| := by
    by_contra! hh
    have hz : |e|=0 := le_antisymm hh (abs_nonneg e)
    rw [hz] at sep
    norm_num at sep
  have hQt : (s:ℝ)*|e| ≤ Q*|e| := mul_le_mul_of_nonneg_right (by exact_mod_cast hsQ) ep.le
  have hC : 1 ≤ ((100*Q:ℕ):ℝ)*|e| := by push_cast; linarith
  let L := (v:ℝ)/B
  let R := ((v:ℝ)+1)/B
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hR : R ≤ 1 := by dsimp [R]; rw [div_le_iff₀ hBr,one_mul]; exact_mod_cast (show v+1≤B by omega)
  have gap : R=L+1/B := by dsimp [R,L]; ring
  have width : L<R := by rw [gap]; exact lt_add_of_pos_right _ (one_div_pos.mpr hBr)
  by_cases hepos : 0 ≤ e
  · obtain ⟨l,hl,hlC,hlo,hhi⟩ := walk ep hL (width.le.trans hR) hC
    rw [abs_of_nonneg hepos] at hlo hhi esmall
    refine ⟨u*l,Nat.mul_pos hu hl, Nat.mul_le_mul huB hlC,?_⟩
    have hlR : (l:ℝ)*e<R := by rw [gap]; exact hhi.trans_lt (add_lt_add_left esmall L)
    have eq' : ((u*l:ℕ):ℝ)*y = (l:ℝ)*e + ((l:ℤ)*p:ℤ) := by dsimp [e]; push_cast; ring
    rw [fract_add_integer _ eq' (hL.trans hlo.le) (hlR.trans_le hR)]
    exact ⟨hlo.le,hlR⟩
  · have ht : 0 ≤ 1-R := by linarith
    have ht' : 1-R ≤ 1 := by linarith
    obtain ⟨l,hl,hlC,hlo,hhi⟩ := walk ep ht ht' hC
    rw [abs_of_neg (lt_of_not_ge hepos)] at hlo hhi esmall
    refine ⟨u*l,Nat.mul_pos hu hl,Nat.mul_le_mul huB hlC,?_⟩
    have step_lt : -e < R-L := by rw [gap]; simpa using esmall
    rw [mul_neg] at hlo hhi
    have valL : L < 1+l*e := by linarith only [step_lt,hhi]
    have valR : 1+l*e < R := by linarith
    have eq' : ((u*l:ℕ):ℝ)*y = (1+(l:ℝ)*e) + ((l:ℤ)*p-1:ℤ) := by dsimp [e]; push_cast; ring
    rw [fract_add_integer _ eq' (hL.trans valL.le) (valR.trans_le hR)]
    exact ⟨valL.le,valR⟩

/-- Every prescribed k-place word has a uniform finite forcing bound, for
every irrational real input. The multiplier is fixed across infinitely many starts. -/
theorem factorial_uniform_bound (k v : ℕ) (hv : v < 10^k) :
    UniformBlockBound 10 k (v:ℤ) ((10^k)*(100*(10^k).factorial+1)) := by
  classical
  apply (uniformBlockBound_iff_unitInterval ..).mpr
  intro x hx0 _ hirr
  let B := 10^k
  let Q := B.factorial
  let M := B*(100*Q+1)
  have hQ : 0<Q := Nat.factorial_pos _
  have hz : Irrational ((Q:ℝ)*x) := hirr.natCast_mul (Nat.ne_of_gt hQ)
  have hpos : 0 ≤ (Q:ℝ)*x := mul_nonneg (Nat.cast_nonneg _) hx0.le
  have visits (N : ℕ) : ∃ m : ℕ, 0<m ∧ m≤M ∧ ∃ n ≥ N, radixBlock 10 n k ((m:ℝ)*x) = (v:ℤ) := by
    obtain ⟨n,hn,lo,hi⟩ := arbitrarily_late_middle hpos hz N
    let y := (10:ℝ)^n*x
    have eq : (10:ℝ)^n*(Q*x)=Q*y := by dsimp [y]; ring
    simp only [decimalTail,eq] at lo hi
    obtain ⟨m,hm,hmM,left,right⟩ := finite_cover (B:=B) hv y lo hi
    refine ⟨m,hm,hmM,n,hn,?_⟩
    apply (radixBlock_mul_eq_iff 10 n k (by decide) (m:ℤ) (v:ℤ) x).mpr
    have eq' : (10:ℝ)^n*(m*x)=m*y := by dsimp [y]; ring
    simpa [eq',B] using And.intro left right
  change HasBlockMultiplier 10 k M (v:ℤ) x
  by_contra fail
  have stop (i : Fin M) : ∃ N : ℕ, ∀ n ≥ N, radixBlock 10 n k (((i.val+1:ℕ):ℝ)*x) ≠ (v:ℤ) := by
    by_contra! bad
    exact fail ⟨i.val+1,by omega,by omega,bad⟩
  choose cutoff after using stop
  let N := Finset.univ.sup cutoff
  obtain ⟨m,hm,hmM,n,hn,hit⟩ := visits N
  let i : Fin M := ⟨m-1,by omega⟩
  have hi : i.val+1=m := by dsimp [i]; omega
  have hN : cutoff i ≤ N := Finset.le_sup (Finset.mem_univ i)
  apply after i n (hN.trans hn)
  simpa only [hi] using hit

theorem exists_uniform_bound (k v : ℕ) (hv : v < 10^k) :
    ∃ M : ℕ, UniformBlockBound 10 k (v:ℤ) M := ⟨_,factorial_uniform_bound k v hv⟩

end DecimalBlocks.UniformExistence
