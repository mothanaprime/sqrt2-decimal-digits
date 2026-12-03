import DecimalBlocks.GeneralCleanSuffix

namespace DecimalBlocks.Cluster202

open Finset SparseCopies

private theorem clean_of_low (n r : ℕ) (size : n<10^r)
    (digits : ∀ j : Fin r, n/10^j.val%10 ≠ 7) : clean n := by
  intro j
  by_cases h : j<r
  · exact digits ⟨j,h⟩
  · have cap := Nat.pow_le_pow_right (by decide : 0<10) (show r≤j by omega)
    simp [Nat.div_eq_of_lt (size.trans_le cap)]

/-- Every sufficiently isolated unit digit copies all three digits of 202.
In particular the two endpoints are consecutive occurrences of the digit 2. -/
theorem recurrent_pair {y : ℝ} (hy : 0≤y) (pulse : UnitPulses y) (T : ℕ) :
    ∃ n ≥ T, decimalDigit (202*y) n=2 ∧ decimalDigit (202*y) (n+1)=0 ∧
      decimalDigit (202*y) (n+2)=2 := by
  obtain ⟨b,bin⟩ := pulse.binary
  obtain ⟨s,g⟩ := pulse.gaps 8
  obtain ⟨p,hp,hit⟩ := pulse.frequent (max (max T b) s+8)
  have get (n j : ℕ) (hj : j≤2) (eq : n+j=p) :
      decimalDigit (202*y) n=202/10^j%10 := by
    apply SparseCopies.copy_at_digit y hy 202 n j 3 1 (by decide)
    · intro i ni ip
      rcases bin i (by omega) with z|h
      · exact z
      · have := g i (by omega) p (by omega) h hit; omega
    · rwa [eq]
    · intro i lo hi
      rcases bin i (by omega) with z|h
      · exact z
      · have := g p (by omega) i (by omega) hit h; omega
  exact ⟨p-2,by omega,get _ 2 (by decide) (by omega),get _ 1 (by decide) (by omega),
    get _ 0 (by decide) (by omega)⟩

theorem cluster_exception_iff {y : ℝ} (hy : 0≤y) (pulse : UnitPulses y) (m : ℕ) :
    (∃ N, ∀ n ≥ N, decimalDigit ((m:ℝ)*(202*y)) n ≠ 7) ↔ clean (202*m) := by
  have eq : ((202*m:ℕ):ℝ)*y=(m:ℝ)*(202*y) := by push_cast; ring
  simpa only [eq] using eventually_avoids_iff y hy pulse (202*m) 7

/-- A four-place suffix free of seven corrects every even residue mod 202. -/
private theorem correction (u : ℕ) :
    ∃ v < 10000, clean v ∧ (10000*u+v)%202=0 := by
  have table : ∀ z : Fin 101, ∃ b : Fin 6, ∀ j : Fin 4,
      (2*z.val+202*b.val)/10^j.val%10≠7 := by decide +kernel
  let z := (101-(5000*u)%101)%101
  obtain ⟨b,ok⟩ := table ⟨z,Nat.mod_lt _ (by decide)⟩
  have hz : z<101 := Nat.mod_lt _ (by decide)
  have hb := b.isLt
  let v := 2*z+202*b.val
  have hv : v<10000 := by dsimp [v]; omega
  refine ⟨v,hv,clean_of_low v 4 hv ok,?_⟩
  dsimp [v,z]
  omega

/-- Each seven-free k-place suffix gives a different exceptional multiplier
in the decade window starting at 10^(k+4) for the repeated cluster 202. -/
theorem cluster_exception_count {y : ℝ} (hy : 0≤y) (pulse : UnitPulses y) (k : ℕ) :
    9^k ≤ (badOffsets (202*y) (10^(k+4)) (k+4)).card := by
  classical
  choose v small free fixed using correction
  let off := fun u : ℕ => (10000*u+v u)/202
  let H := 10^(k+4)
  have Hform : H=10000*10^k := by dsimp [H]; rw [pow_add]; ring
  have he (u : ℕ) : 202 * off u=10000*u+v u := by
    dsimp [off]
    have rec := Nat.mod_add_div (10000*u+v u) 202
    rw [fixed,zero_add] at rec
    exact rec
  rw [←clean_count k]
  apply card_le_card_of_injOn off
  · intro u hu
    obtain ⟨inR,cu⟩ := mem_filter.mp hu
    have ur := mem_range.mp inR
    have identity := he u
    have vs := small u
    have offlt : off u<H := by rw [Hform]; omega
    apply mem_filter.mpr ⟨mem_range.mpr offlt,?_⟩
    have c202 : clean 202 := clean_of_low 202 3 (by decide) (by decide +kernel)
    have inside := clean_append (10^k*202+u) (v u) 4 vs (clean_append 202 u k ur c202 cu) (free u)
    have eq : 202*(H+off u) = 10^4*(10^k*202+u)+v u := by
      rw [Nat.mul_add,identity,Hform]
      ring
    exact (cluster_exception_iff hy pulse (H+off u)).2 (eq ▸ inside)
  · intro a _ b _ eq
    have idA := he a
    have idB := he b
    have sa := small a
    have sb := small b
    omega

end DecimalBlocks.Cluster202
