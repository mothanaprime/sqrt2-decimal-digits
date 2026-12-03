import DecimalBlocks.LinearOrbit
import Mathlib.Data.Int.Interval

namespace DecimalBlocks

/-- In any H consecutive multipliers, a suitably approximable tail puts at most
eleven points of the multiplier orbit into a cell of width 1/H. -/
theorem cell_packing (H a : ℕ) (r : ℚ) (y l : ℝ) (hH : 0<H)
    (lo : H<r.den) (hi : r.den≤10*H) (close : |y-r|≤1/(10*(H:ℝ))/r.den)
    (S : Finset ℕ) (valid : ∀ i ∈ S, i<H ∧ l ≤ Int.fract (((a+i:ℕ):ℝ)*y) ∧
      Int.fract (((a+i:ℕ):ℝ)*y) < l+1/(H:ℝ)) : S.card ≤ 11 := by
  let q := r.den
  let p := r.num
  have hq : (0:ℝ)<q := by exact_mod_cast r.den_pos
  have hR : (0:ℝ)<H := by exact_mod_cast hH
  let f (i : ℕ) : ℤ := ⌊((a+i:ℕ):ℝ)*y⌋
  let z (i : ℕ) : ℤ := (i:ℤ)*p-(q:ℤ)*f i
  let lower := (q:ℝ)*l-q*(a:ℝ)*y-1/10
  let base : ℤ := ⌈lower⌉
  have tight (i : ℕ) (ih : i < H) : |(i:ℝ)*(q*(y-r))| ≤ 1/10 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos hq]
    have bound := mul_le_mul_of_nonneg_left close hq.le
    have small : (q:ℝ)*|y-r|≤1/(10*(H:ℝ)) := by
      simpa [q, mul_div_cancel₀ _ (ne_of_gt hq)] using
        (show (q:ℝ)*|y-r|≤q*(1/(10*(H:ℝ))/q) from bound)
    calc _ ≤ (H:ℝ)*(1/(10*(H:ℝ))) :=
              mul_le_mul (by exact_mod_cast ih.le) small (by positivity) hR.le
         _ = _ := by field_simp; ring
  have relation (i : ℕ) : (z i:ℝ) = q*Int.fract (((a+i:ℕ):ℝ)*y) -
      q*(a:ℝ)*y - (i:ℝ)*(q*(y-r)) := by
    have rat : (q:ℝ)*(r:ℝ)=p := by rw [Rat.cast_def]; dsimp [q,p]; field_simp
    simp only [z,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.fract,f,Nat.cast_add]
    linear_combination -(i:ℝ)*rat
  have maps (i : ℕ) (h : i ∈ S) : z i ∈ Finset.Ico base (base+11) := by
    obtain ⟨ih, left, right⟩ := valid i h
    obtain ⟨el,er⟩ := abs_le.mp (tight i ih)
    have width : (q:ℝ)*(1/(H:ℝ))≤10 := by
      rw [mul_one_div,div_le_iff₀ hR]; exact_mod_cast hi
    have zl : lower ≤ (z i:ℝ) := by
      dsimp only [lower]; rw [relation]; linarith only [mul_le_mul_of_nonneg_left left hq.le, er]
    have zu : (z i:ℝ) < lower+11 := by
      dsimp only [lower]; rw [relation]
      linarith only [mul_lt_mul_of_pos_left right hq,el,width]
    refine Finset.mem_Ico.mpr ⟨Int.ceil_le.mpr zl,?_⟩
    have bb : lower ≤ (base:ℝ) := Int.le_ceil _
    exact_mod_cast (show (z i:ℝ) < (base:ℝ)+11 by linarith)
  have inj : (S:Set ℕ).InjOn z := by
    intro i h j k eq
    have ip := (valid i h).1
    have jp := (valid j k).1
    have cong : (q:ℤ) ∣ ((i:ℤ)-j)*p := by
      refine ⟨f i-f j,?_⟩
      change (i:ℤ)*p-q*f i=(j:ℤ)*p-q*f j at eq
      linear_combination eq
    have cop : (q:ℤ).gcd p=1 := by simpa [q,p,Int.gcd] using r.reduced.symm.gcd_eq_one
    have dj := Int.dvd_of_dvd_mul_left_of_gcd_one cong cop
    have modEq := Int.modEq_iff_dvd.mpr dj
    change (j:ℤ) % q = (i:ℤ) % q at modEq
    have il : (i:ℤ)<q := by exact_mod_cast (lt_trans ip lo)
    have jl : (j:ℤ)<q := by exact_mod_cast (lt_trans jp lo)
    rw [Int.emod_eq_of_lt (by positivity) jl,Int.emod_eq_of_lt (by positivity) il] at modEq
    omega
  have size := Finset.card_le_card_of_injOn z maps inj
  simpa using size

end DecimalBlocks
