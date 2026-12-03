import Mathlib.Data.Int.GCD
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

namespace DecimalBlocks

/-- Positive representatives in 1,...,q of the inverse multiplication map
modulo q; the numerator may have either sign. -/
private theorem residue_multiplier (p j : ℤ) (q : ℕ) (hq : 0<q)
    (cop : p.natAbs.Coprime q) :
    ∃ m : ℕ, 1≤m ∧ m≤q ∧ ∃ z : ℤ, (m:ℤ)*p=j+(q:ℤ)*z := by
  let a := Int.gcdA p (q:ℤ)
  let b := Int.gcdB p (q:ℤ)
  have g : p.gcd (q:ℤ) = 1 := by simpa [Int.gcd] using cop
  have bez : p*a+(q:ℤ)*b=1 := by
    have h := (Int.gcd_eq_gcd_ab p (q:ℤ)).symm
    rw [g] at h
    exact h
  let Z := j*a-1
  let r := Z % (q:ℤ)
  have hq' : (0:ℤ)<q := by exact_mod_cast hq
  have hr : 0≤r := Int.emod_nonneg _ (ne_of_gt hq')
  have hlt : r<(q:ℤ) := Int.emod_lt_of_pos _ hq'
  let m := r.toNat+1
  have hm : (m:ℤ)=r+1 := by simp [m,Int.toNat_of_nonneg hr]
  refine ⟨m,by dsimp [m]; omega,by omega,-((Z/(q:ℤ))*p+j*b),?_⟩
  have div := Int.emod_add_ediv Z (q:ℤ)
  change r + (q:ℤ)*(Z/(q:ℤ))=j*a-1 at div
  have hrep : (m:ℤ)=j*a-(q:ℤ)*(Z/(q:ℤ)) := by linarith only [hm,div]
  rw [hrep]
  linear_combination j*bez

/-- A grid spacing of at most 9/(10B) leaves enough room for the rational
approximation error on both sides of a specified cell. -/
theorem linearHit_of_rational_approx_core (B v q : ℕ) (p : ℤ) (y : ℝ)
    (hB : 0<B) (hv : v<B) (hlo : 10*B≤9*q)
    (cop : p.natAbs.Coprime q) (close : |y-(p:ℝ)/(q:ℝ)| ≤ 1/(20*(B:ℝ)*(q:ℝ))) :
    ∃ m : ℕ, 1≤m ∧ m≤q ∧
      (v:ℝ)/(B:ℝ) ≤ Int.fract ((m:ℝ)*y) ∧
      Int.fract ((m:ℝ)*y) < ((v:ℝ)+1)/(B:ℝ) := by
  have hq : 0<q := by omega
  have rb : (0:ℝ)<B := by exact_mod_cast hB
  have rq : (0:ℝ)<q := by exact_mod_cast hq
  have rv : (v:ℝ)+1≤B := by exact_mod_cast hv
  have room : 10*(B:ℝ)≤9*q := by exact_mod_cast hlo
  let left := ((v:ℝ)+1/20)/(B:ℝ)
  let j : ℤ := ⌈left*(q:ℝ)⌉
  have gridLo : left ≤ (j:ℝ)/(q:ℝ) :=
    (le_div_iff₀ rq).mpr (Int.le_ceil _)
  have gridHi : (j:ℝ)/(q:ℝ) < left+1/(q:ℝ) := by
    apply (div_lt_iff₀ rq).mpr
    calc (j:ℝ) < left*(q:ℝ)+1 := Int.ceil_lt_add_one _
         _ = _ := by field_simp
  obtain ⟨m,hm,hM,z,cong⟩ := residue_multiplier p j q hq cop
  have rM : (m:ℝ)≤q := by exact_mod_cast hM
  have eq : (m:ℝ)*((p:ℝ)/(q:ℝ)) = (j:ℝ)/(q:ℝ)+(z:ℝ) := by
    have h : (m:ℝ)*(p:ℝ) = (j:ℝ)+(q:ℝ)*(z:ℝ) := by exact_mod_cast cong
    field_simp
    linarith only [h]
  let err := (m:ℝ)*(y-(p:ℝ)/(q:ℝ))
  have eb : |err| ≤ (1/20)/(B:ℝ) := by
    dsimp [err]
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    calc _ ≤ (q:ℝ)*(1/(20*(B:ℝ)*(q:ℝ))) := mul_le_mul rM close (abs_nonneg _) (le_of_lt rq)
         _ = _ := by field_simp; ring
  obtain ⟨elo,ehi⟩ := abs_le.mp eb
  let t := (j:ℝ)/(q:ℝ)+err
  have spacing : 1/(q:ℝ) ≤ (9/10)/(B:ℝ) := by
    apply (div_le_div_iff₀ rq rb).mpr
    linarith only [room]
  have positive : 0 < (B:ℝ)⁻¹ := inv_pos.mpr rb
  have lo : (v:ℝ)/(B:ℝ) ≤ t := by
    dsimp only [t]
    dsimp only [left] at gridLo
    simp only [div_eq_mul_inv] at gridLo elo ⊢
    norm_num at gridLo elo ⊢
    linarith only [gridLo,elo,positive]
  have hi : t < ((v:ℝ)+1)/(B:ℝ) := by
    dsimp only [t]
    dsimp only [left] at gridHi
    simp only [div_eq_mul_inv] at gridHi spacing ehi ⊢
    norm_num at gridHi spacing ehi ⊢
    linarith only [gridHi,spacing,ehi,positive]
  have f : Int.fract ((m:ℝ)*y)=t := by
    have split : (m:ℝ)*y=t+(z:ℝ) := by dsimp [t,err]; linarith only [eq]
    rw [split,Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨(div_nonneg (Nat.cast_nonneg _) rb.le).trans lo,
      hi.trans_le ((div_le_one rb).mpr rv)⟩
  exact ⟨m,hm,hM,f ▸ lo,f ▸ hi⟩

/-- Specialization to the denominator interval supplied by the orbit argument. -/
theorem linearHit_of_rational_approx (B v q : ℕ) (p : ℤ) (y : ℝ)
    (hB : 0<B) (hv : v<B) (hlo : 2*B≤q) (_hhi : q≤20*B)
    (cop : p.natAbs.Coprime q) (close : |y-(p:ℝ)/(q:ℝ)| ≤ 1/(20*(B:ℝ)*(q:ℝ))) :
    ∃ m : ℕ, 1≤m ∧ m≤q ∧
      (v:ℝ)/(B:ℝ) ≤ Int.fract ((m:ℝ)*y) ∧
      Int.fract ((m:ℝ)*y) < ((v:ℝ)+1)/(B:ℝ) :=
  linearHit_of_rational_approx_core B v q p y hB hv (by omega) cop close

/-- The perturbations have a common sign for all positive multipliers. Reserve
one strip of width 1/(11B) on that side, then use a nonzero residue strictly
inside the cell. This also rules out the multiplier q. -/
theorem linearHit_eleven (B v q : ℕ) (p : ℤ) (y : ℝ)
    (hB : 0<B) (hv : v<B) (hlo : 11*B<10*q)
    (cop : p.natAbs.Coprime q) (close : |y-(p:ℝ)/(q:ℝ)| ≤ 1/(11*(B:ℝ)*(q:ℝ))) :
    ∃ m : ℕ, 1≤m ∧ m<q ∧
      (v:ℝ)/(B:ℝ) ≤ Int.fract ((m:ℝ)*y) ∧
      Int.fract ((m:ℝ)*y) < ((v:ℝ)+1)/(B:ℝ) := by
  have hq : 0<q := by omega
  have rb : (0:ℝ)<B := by exact_mod_cast hB
  have rq : (0:ℝ)<q := by exact_mod_cast hq
  have rv : (v:ℝ)+1≤B := by exact_mod_cast hv
  have room : 11*(B:ℝ)<10*q := by exact_mod_cast hlo
  let delta := y-(p:ℝ)/(q:ℝ)
  let eps : ℝ := (1/11)/(B:ℝ)
  let offset := if delta<0 then eps else 0
  have ep : 0≤eps := by dsimp [eps]; positivity
  have ofb : 0≤offset ∧ offset≤eps := by
    dsimp only [offset]
    split_ifs <;> simp [ep]
  have spacing : 1/(q:ℝ)<(10/11)/(B:ℝ) := by
    apply (div_lt_div_iff₀ rq rb).mpr
    linarith only [room]
  have width : eps+1/(q:ℝ)<1/(B:ℝ) := by
    calc _ < eps+(10/11)/(B:ℝ) := add_lt_add_left spacing eps
         _ = _ := by dsimp [eps]; ring
  let a := (v:ℝ)/(B:ℝ)+offset
  let j : ℤ := ⌊a*(q:ℝ)⌋+1
  have gl : a<(j:ℝ)/(q:ℝ) := by
    apply (lt_div_iff₀ rq).mpr
    simp [j]
  have gu : (j:ℝ)/(q:ℝ)≤a+1/(q:ℝ) := by
    apply (div_le_iff₀ rq).mpr
    calc (j:ℝ) ≤ a*(q:ℝ)+1 := by simpa [j] using add_le_add_right (Int.floor_le (a*(q:ℝ))) 1
         _ = _ := by field_simp
  have zl : (0:ℝ)≤(v:ℝ)/(B:ℝ) := by positivity
  have endcell : (v:ℝ)/(B:ℝ)+1/(B:ℝ) = ((v:ℝ)+1)/(B:ℝ) := by ring
  have last := (div_le_one rb).mpr rv
  have jlo : (0:ℤ)<j := by
    have jr : (0:ℝ)<(j:ℝ)/(q:ℝ) := by dsimp [a] at gl; linarith only [gl,zl,ofb.1]
    have jp : (0:ℝ)*q < (j:ℝ) := (lt_div_iff₀ rq).mp jr
    have jp' : (0:ℝ)<(j:ℝ) := by simpa using jp
    exact_mod_cast jp'
  have jhi : j<(q:ℤ) := by
    have jr : (j:ℝ)/(q:ℝ)<1 := by dsimp [a] at gu; linarith only [gu,width,ofb.2,endcell,last]
    exact_mod_cast (div_lt_one rq).mp jr
  obtain ⟨m,hm,hM,z,cong⟩ := residue_multiplier p j q hq cop
  have strict : m<q := by
    apply lt_of_le_of_ne hM
    intro same
    rw [same] at cong
    have dvd : (q:ℤ) ∣ j := ⟨p-z,by linear_combination -cong⟩
    exact (not_le_of_gt jhi) (Int.le_of_dvd jlo dvd)
  have rM : (m:ℝ)≤q := by exact_mod_cast hM
  have eq : (m:ℝ)*((p:ℝ)/(q:ℝ)) = (j:ℝ)/(q:ℝ)+(z:ℝ) := by
    have h : (m:ℝ)*(p:ℝ) = (j:ℝ)+(q:ℝ)*(z:ℝ) := by exact_mod_cast cong
    field_simp
    linarith only [h]
  let err := (m:ℝ)*delta
  have eb : |err|≤eps := by
    dsimp [err,delta,eps]
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    calc _ ≤ (q:ℝ)*(1/(11*(B:ℝ)*(q:ℝ))) := mul_le_mul rM close (abs_nonneg _) rq.le
         _ = _ := by field_simp; ring
  have side : -offset≤err ∧ err≤eps-offset := by
    obtain ⟨lo,hi⟩ := abs_le.mp eb
    dsimp only [offset]
    split_ifs with h
    · have sign : err≤0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le
      exact ⟨lo,by simpa using sign⟩
    · have sign : 0≤err := mul_nonneg (Nat.cast_nonneg _) (le_of_not_gt h)
      exact ⟨by simpa using sign,by simpa using hi⟩
  let t := (j:ℝ)/(q:ℝ)+err
  have lo : (v:ℝ)/(B:ℝ)≤t := by dsimp [t]; dsimp [a] at gl; linarith only [gl,side.1]
  have hi : t<((v:ℝ)+1)/(B:ℝ) := by dsimp [t]; dsimp [a] at gu; linarith only [gu,side.2,width,endcell]
  have f : Int.fract ((m:ℝ)*y)=t := by
    have split : (m:ℝ)*y=t+(z:ℝ) := by dsimp [t,err,delta]; linarith only [eq]
    rw [split,Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨zl.trans lo,hi.trans_le last⟩
  exact ⟨m,hm,strict,f ▸ lo,f ▸ hi⟩

end DecimalBlocks
