import DecimalBlocks.HammingSeparation

namespace DecimalBlocks.CriticalStages

open HammingSeparation

/-- Infinitely often the next nonempty stage has length at least half the
prefix already written. This uses that stage j has a multiple of 2^(j+1) letters. -/
theorem large_stages (start count : ℕ → ℕ)
    (step : ∀ j, start (j+1)=start j+count j*2^(j+1))
    (often : ∀ M, ∃ j ≥ M, 0<count j) (M : ℕ) :
    ∃ j ≥ M, 0<count j ∧ start j ≤ 2*(count j*2^(j+1)) := by
  by_contra! fail
  let rank (j : ℕ) := start j / 2^j
  have down (j : ℕ) (hj : M≤j) : rank (j+1) ≤ rank j := by
    have small : count j*2^(j+1) ≤ start j := by
      by_cases z : count j=0
      · simp [z]
      · have := fail j hj (by omega); omega
    have cap : start (j+1) ≤ 2*start j := by rw [step]; omega
    dsimp [rank]
    rw [pow_succ']
    exact (Nat.div_le_div_right cap).trans_eq (Nat.mul_div_mul_left _ _ (by decide))
  have strict (j : ℕ) (hj : M≤j) (pos : 0<count j) : rank (j+1) < rank j := by
    have short := fail j hj pos
    have one : 2^(j+1) ≤ count j*2^(j+1) := by
      simpa using Nat.mul_le_mul_right (2^(j+1)) (show 1≤count j from pos)
    have cap : start (j+1)+2^(j+1) ≤ 2*start j := by rw [step]; omega
    have le := Nat.div_le_div_right (c:=2^(j+1)) cap
    rw [Nat.add_div_right _ (by positivity),pow_succ',Nat.mul_div_mul_left _ _ (by decide)] at le
    simpa [rank,pow_succ'] using le
  have mono (i j : ℕ) (hi : M ≤ i) (ij : i≤j) : rank j ≤ rank i := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ u hu ih => exact (down u (hi.trans hu)).trans ih
  classical
  have ex : ∃ v, ∃ j ≥ M, rank j=v := ⟨_,M,le_rfl,rfl⟩
  obtain ⟨i,hi,eq⟩ := Nat.find_spec ex
  obtain ⟨j,hj,p⟩ := often i
  have mn := Nat.find_min' ex (show ∃ k≥M, rank k = rank (j+1) from ⟨_,by omega,rfl⟩)
  have rel := (strict j (hi.trans hj) p).trans_le (mono i j hi hj)
  omega

private theorem large_half_stages (start count : ℕ → ℕ)
    (step : ∀ j, start (j+1)=start j+count j*2^j)
    (often : ∀ M, ∃ j ≥ M, 0<count j) (M : ℕ) :
    ∃ j ≥ M, 0<count j ∧ start j ≤ 2*(count j*2^j) := by
  have tail (u : ℕ) : ∃ j ≥ u, 0 < count (j+1) := by
    obtain ⟨k,hk,p⟩ := often (u+1)
    exact ⟨k-1,by omega,by rwa [Nat.sub_add_cancel (by omega : 1≤k)]⟩
  obtain ⟨j,hj,p,cap⟩ := large_stages (fun j => start (j+1)) (fun j => count (j+1))
    (fun j => step (j+1)) tail M
  exact ⟨j+1,by omega,p,cap⟩

/-- The first half is the shifted Thue–Morse prefix; the second half is its complement. -/
def letter (t : ℕ → Bool) (j i : ℕ) : Bool :=
  if i<2^j then t (i+1) else !(t (i-2^j+1))

/-- Any infinite concatenation of the critical stages has linearly early repeats.
The dyadic complement rule specifies the Thue–Morse word up to reflection.
Stages may end after an odd half-block, and may start with either reflection. -/
theorem stages_force_early_repeats {α : Type*} (s : ℕ → α) (t : ℕ → Bool)
    (flip : ∀ j i, i<2^j → t (2^j+i) = !(t i))
    (start count : ℕ → ℕ) (step : ∀ j, start (j+1)=start j+count j*2^j)
    (often : ∀ M, ∃ j ≥ M, 0<count j)
    (shape : ∀ j, ∃ f : Bool → α, ∀ i<count j*2^j,
      s (start j+i)=f (letter t j (i%2^(j+1)))) :
    ¬ NoEarlyRepeat s := by
  intro input
  obtain ⟨N,sep⟩ := input 36
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt N (by decide : 1<(2:ℕ))
  obtain ⟨j,big,pos,prior⟩ := large_half_stages start count step often (r+2)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
  let k := 2+a
  let U := 2^a
  let P := 2^(k+1)
  have u0 : 0<U := by dsimp [U]; positivity
  have uN : N ≤ U := hr.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have half : 2^k=4*U := by dsimp [k,U]; rw [pow_add]; norm_num
  have full : P=8*U := by dsimp [P]; rw [pow_succ,half]; ring
  change 0<count k at pos
  change start k ≤ 2*(count k*2^k) at prior
  obtain ⟨f,read⟩ := shape k
  change ∀ i<count k*2^k, s (start k+i)=f (letter t k (i%P)) at read
  by_cases small : count k≤3
  · have contained : 2^k ≤ count k*2^k := by
      simpa using Nat.mul_le_mul_right (2^k) (show 1≤count k from pos)
    have cap := Nat.mul_le_mul_right (2^k) small
    have ij : start k+(U-1)<start k+(2*U-1) := by omega
    obtain ⟨v,hv,mismatch⟩ := sep U uN _ _ ij (by omega)
    simp only [Nat.add_assoc] at mismatch
    have off1 : U-1+v < 2^k := by omega
    have off2 : 2*U-1+v < 2^k := by omega
    rw [read _ (by omega),read _ (by omega),
      Nat.mod_eq_of_lt (by omega : U-1+v<P),Nat.mod_eq_of_lt (by omega : 2*U-1+v<P)] at mismatch
    simp only [letter,if_pos off1,if_pos off2] at mismatch
    have one := flip a v hv
    have two := flip (a+1) v (by rw [pow_succ]; change v<U*2; omega)
    rw [pow_succ] at two
    change t (U+v)=_ at one
    change t (U*2+v)=_ at two
    rw [show U-1+v+1=U+v by omega,show 2*U-1+v+1=U*2+v by omega,one,two] at mismatch
    exact mismatch rfl
  · let h := (count k/4)*P
    have hpos : P ≤ h := by
      dsimp [h]
      simpa using Nat.mul_le_mul_right P (show 1≤count k/4 by omega)
    have period : P=2*2^k := by omega
    have twice : 2*h ≤ count k*2^k := by
      dsimp [h]; rw [period,←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have quad : count k*2^k ≤ 4*h := by
      dsimp [h]; rw [period,←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨v,hv,mismatch⟩ := sep h (by omega) (start k) (start k+h) (by omega) (by omega)
    rw [Nat.add_assoc,read _ (by omega),read _ (by omega)] at mismatch
    have modEq : (h+v)%P=v%P := by dsimp [h]; simp
    exact mismatch (by rw [modEq])

/-- Uniformly over finite stages, windows of length at least one twelfth of
an advance force its size to be small relative to the current position.
The natural number D specifies any desired reciprocal relative bound. -/
theorem finite_advance_control {α : Type*} (s : ℕ → α) (sep : NoEarlyRepeat s) (D : ℕ) :
    ∃ A : ℕ, ∀ S u : ℕ, (u ≤ 6 ∨ ∃ h i j : ℕ,
      u ≤ 12*h ∧ i < j ∧ j ≤ S+12*h ∧ ∀ t < h, s (i+t)=s (j+t)) → D*u ≤ S+A := by
  obtain ⟨N,bound⟩ := sep (12*D+12)
  refine ⟨D*6+12*D*N,?_⟩
  intro S u advance
  rcases advance with small | ⟨h,i,j,hu,ij,jle,eq⟩
  · have := Nat.mul_le_mul_left D small
    omega
  have scaled := Nat.mul_le_mul_left D hu
  rw [←Nat.mul_assoc,Nat.mul_comm D 12] at scaled
  by_cases big : N≤h
  · have late : ¬ j ≤ (12*D+12)*h := by
      intro early
      obtain ⟨t,ht,ne⟩ := bound h big i j ij early
      exact ne (eq t ht)
    rw [Nat.add_mul] at late
    omega
  · have := Nat.mul_le_mul_left (12*D) (show h≤N by omega)
    omega

/-- Multiplying the successive finite-stage inequalities gives the growth
bound used for a hit-free interval, with an arbitrary additive offset. -/
theorem iterate_advance_control (pos : ℕ → ℕ) (D A k : ℕ)
    (growth : ∀ j < k, D*(pos (j+1)+A) ≤ (D+1)*(pos j+A)) :
    D^k*(pos k+A) ≤ (D+1)^k*(pos 0+A) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun j hj => growth j (by omega))
    calc
      D^(k+1)*(pos (k+1)+A) = D^k*(D*(pos (k+1)+A)) := by ring
      _ ≤ D^k*((D+1)*(pos k+A)) := Nat.mul_le_mul_left _ (growth k (by omega))
      _ = (D+1)*(D^k*(pos k+A)) := by ring
      _ ≤ (D+1)*((D+1)^k*(pos 0+A)) := Nat.mul_le_mul_left _ prev
      _ = (D+1)^(k+1)*(pos 0+A) := by ring

end DecimalBlocks.CriticalStages
