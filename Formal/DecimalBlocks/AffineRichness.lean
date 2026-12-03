import DecimalBlocks.PeriodicTargets
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic

namespace DecimalBlocks.DecimalOrbit
open Set

/-- Lifts to the real line of the decimal orbit starting after position N. -/
def lifts (x : ℝ) (N : ℕ) : Set ℝ :=
  {t | ∃ n ≥ N, ∃ z : ℤ, t = 10^n*x+z}

/-- The decimal orbit is dense modulo one after every finite cutoff. -/
def DenseTails (x : ℝ) : Prop := ∀ N, Dense (lifts x N)

private def hit (m : ℕ) (j : ℕ) (U : Set ℝ) : Set ℝ :=
  ⋃ n : ℕ, ⋃ z : ℤ, (fun y : ℝ => 10^n*((y-j)/m)+z) ⁻¹' U

private theorem hit_open {U : Set ℝ} (hU : IsOpen U) (m j : ℕ) :
    IsOpen (hit m j U) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => hU.preimage (by fun_prop)

private theorem hit_dense {U : Set ℝ} (hU : U.Nonempty) {m : ℕ} (hm : 0<m) (j : ℕ) :
    Dense (hit m j U) := by
  obtain ⟨t,ht⟩ := hU
  refine Metric.dense_iff.mpr fun a ε hε => ?_
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((m:ℝ)/ε) (by norm_num : (1:ℝ)<10)
  let P : ℝ := 10^n
  have hP : 0<P := by dsimp [P]; positivity
  have hsmall : (m:ℝ)<P*ε := (div_lt_iff₀ hε).mp hn
  let A : ℝ := (a-j)*P/m-t
  let z : ℤ := ⌊A⌋
  let y : ℝ := a-(A-z)*m/P
  refine ⟨y,?_,mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨-z,?_⟩⟩⟩
  · rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have frac0 : 0≤A-z := sub_nonneg.mpr (Int.floor_le _)
    have frac1 : A-z<1 := Int.fract_lt_one A
    have pos := mul_nonneg frac0 hm'.le
    have bound := mul_lt_mul_of_pos_right frac1 hm'
    have sm : (A-z)*m/P < ε := (div_lt_iff₀ hP).mpr (by linarith)
    have nn := div_nonneg pos hP.le
    dsimp only [y]
    constructor <;> linarith
  · change P*((y-j)/m)+((-z:ℤ):ℝ)∈U
    have eq : P*((y-j)/m)+((-z:ℤ):ℝ)=t := by
      dsimp only [y,A]
      push_cast
      field_simp
      ring
    rwa [eq]

theorem nat_mul_iff (m : ℕ) (hm : 0<m) (x : ℝ) :
    DenseTails ((m:ℝ)*x) ↔ DenseTails x := by
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  constructor
  · intro dense N
    apply dense_iff_inter_open.mpr
    intro U op nonempty
    let V := ⋂ j : Fin m, hit m j.val U
    have vo : IsOpen V := isOpen_iInter_of_finite fun _ => hit_open op _ _
    have vd : Dense V := dense_iInter_of_isOpen (fun _ => hit_open op _ _)
      (fun _ => hit_dense nonempty hm _)
    obtain ⟨y,hy,n,nN,z,eq⟩ := (dense N).inter_open_nonempty V vo vd.nonempty
    let r := z%(m:ℤ)
    have rp : 0≤r := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
    have rl : r<(m:ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
    let j : Fin m := ⟨r.toNat,by omega⟩
    have jr : (j.val:ℤ)=r := by exact Int.toNat_of_nonneg rp
    obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter.mp hy j)
    obtain ⟨p,hp⟩ := mem_iUnion.mp hk
    let q := z/(m:ℤ)
    have split : (z:ℝ)=(j.val:ℝ)+(m:ℝ)*(q:ℝ) := by
      exact_mod_cast (jr ▸ (Int.emod_add_ediv z m).symm : z=(j.val:ℤ)+(m:ℤ)*q)
    have shift : (y-j.val)/m=(10:ℝ)^n*x+q := by
      rw [eq,split]
      field_simp
      ring
    change 10^k*((y-j.val)/m)+(p:ℝ) ∈ U at hp
    rw [shift] at hp
    refine ⟨_,hp,n+k,by omega,10^k*q+p,?_⟩
    push_cast
    rw [pow_add]
    ring
  · intro dense N
    apply dense_iff_inter_open.mpr
    intro U op nonempty
    let V := (fun t : ℝ => (m:ℝ)*t) ⁻¹' U
    have vo : IsOpen V := op.preimage (by fun_prop)
    obtain ⟨t,ht⟩ := nonempty
    have vn : V.Nonempty := ⟨t/m,by change (m:ℝ)*(t/m)∈U; rwa [show (m:ℝ)*(t/m)=t by field_simp]⟩
    obtain ⟨y,hy,n,nN,z,eq⟩ := (dense N).inter_open_nonempty V vo vn
    refine ⟨_,hy,n,nN,(m:ℤ)*z,?_⟩
    rw [eq]
    push_cast
    ring

/-- Density of lifted decimal tails is equivalent to repeated visits to every
finite word, including words that begin in zero. -/
theorem denseTails_iff_rich (x : ℝ) : DenseTails x ↔ PeriodicTargets.Rich x := by
  constructor
  · intro dense k w valid N
    let B := (10:ℝ)^k
    have bp : 0<B := by dsimp [B]; positivity
    have hi : (w:ℝ)+1 ≤ B := by dsimp [B]; exact_mod_cast valid
    have ne : (Ioo ((w:ℝ)/B) ((w+1:ℝ)/B)).Nonempty :=
      nonempty_Ioo.mpr ((div_lt_div_iff_of_pos_right bp).mpr (by linarith))
    obtain ⟨y,⟨lo,up⟩,n,hn,z,eq⟩ := (dense N).inter_open_nonempty _ isOpen_Ioo ne
    have y0 : 0≤y := (div_nonneg (Nat.cast_nonneg w) bp.le).trans lo.le
    have y1 : y<1 := up.trans_le ((div_le_one bp).mpr hi)
    have fr := Int.fract_eq_self.mpr ⟨y0,y1⟩
    rw [eq,Int.fract_add_intCast] at fr
    refine ⟨n,hn,?_⟩
    rw [radixBlock_eq_floor_fract]
    change ⌊B*Int.fract ((10:ℝ)^n*x)⌋ = (w:ℤ)
    rw [←eq] at fr
    rw [fr,Int.floor_eq_iff]
    push_cast
    constructor <;> linarith only [(div_lt_iff₀ bp).mp lo,(lt_div_iff₀ bp).mp up]
  · intro rich N
    refine Metric.dense_iff.mpr fun a ε he => ?_
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ)<10)
    let B := (10:ℝ)^k
    let j := ⌊B*Int.fract a⌋
    have bp : 0<B := by dsimp [B]; positivity
    have j0 : 0≤j := Int.floor_nonneg.mpr (mul_nonneg bp.le (Int.fract_nonneg _))
    have jb : (j:ℝ)<B := (Int.floor_le _).trans_lt (by
      simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one a) bp)
    have valid : j.toNat<10^k := by
      change (j:ℝ) < (10:ℝ)^k at jb
      have hj : j<(↑((10:ℕ)^k):ℤ) := by exact_mod_cast jb
      exact Int.ofNat_lt.mp ((Int.toNat_of_nonneg j0).symm ▸ hj)
    obtain ⟨n,hn,block⟩ := rich k j.toNat valid N
    rw [radixBlock_eq_floor_fract,Int.toNat_of_nonneg j0] at block
    change ⌊B*Int.fract ((10:ℝ)^n*x)⌋=j at block
    obtain ⟨lo,up⟩ := Int.floor_eq_iff.mp block
    have l := Int.floor_le (B*Int.fract a)
    have u := Int.lt_floor_add_one (B*Int.fract a)
    change (j:ℝ) ≤ _ at l
    change _ < (j:ℝ)+1 at u
    let z := ⌊a⌋-⌊(10:ℝ)^n*x⌋
    refine ⟨10^n*x+(z:ℝ),?_,n,hn,z,rfl⟩
    rw [Metric.mem_ball,Real.dist_eq]
    have diff : 10^n*x+(z:ℝ)-a=Int.fract ((10:ℝ)^n*x)-Int.fract a := by
      simp only [z,Int.cast_sub,Int.fract]
      ring
    rw [diff,abs_lt]
    have eps : 1<B*ε := (div_lt_iff₀ he).mp hk
    constructor
    · apply lt_of_mul_lt_mul_left (a:=B) _ bp.le
      linarith
    · apply lt_of_mul_lt_mul_left (a:=B) _ bp.le
      linarith

/-- Integer shifts preserve each orbit lift as a set. -/
private theorem integer_add (x : ℝ) (a : ℤ) : DenseTails (x+a) ↔ DenseTails x := by
  have eq (N : ℕ) : lifts (x+a) N=lifts x N := by
    ext y
    constructor
    · rintro ⟨n,hn,z,rfl⟩
      refine ⟨n,hn,(10:ℤ)^n*a+z,?_⟩
      push_cast
      ring
    · rintro ⟨n,hn,z,rfl⟩
      refine ⟨n,hn,z-(10:ℤ)^n*a,?_⟩
      push_cast
      ring
  simp only [DenseTails,eq]

private theorem neg_orbit (x : ℝ) : DenseTails (-x) ↔ DenseTails x := by
  have go (a : ℝ) (h : DenseTails a) : DenseTails (-a) := by
    intro N
    apply dense_iff_inter_open.mpr
    intro U op nonempty
    let V := (fun t : ℝ => -t) ⁻¹' U
    have vo : IsOpen V := op.preimage continuous_neg
    obtain ⟨t,ht⟩ := nonempty
    have vn : V.Nonempty := ⟨-t,by simpa [V] using ht⟩
    obtain ⟨y,hy,n,nN,z,eq⟩ := (h N).inter_open_nonempty V vo vn
    refine ⟨-y,hy,n,nN,-z,?_⟩
    rw [eq]
    push_cast
    ring
  exact ⟨fun h => by simpa using go (-x) h,go x⟩

private theorem int_mul_iff (m : ℤ) (hm : m≠0) (x : ℝ) :
    DenseTails ((m:ℝ)*x) ↔ DenseTails x := by
  cases m with
  | ofNat a => exact nat_mul_iff a (Nat.pos_of_ne_zero (fun h => hm (by simp [h]))) x
  | negSucc a =>
    have eq : ((Int.negSucc a:ℤ):ℝ)*x = -(((a+1:ℕ):ℝ)*x) := by
      push_cast
      simp [Int.negSucc_eq]
      ring
    rw [eq,neg_orbit]
    exact nat_mul_iff (a+1) (by omega) x

private theorem rat_mul_iff (s : ℚ) (hs : s≠0) (x : ℝ) :
    DenseTails ((s:ℝ)*x) ↔ DenseTails x := by
  rw [←nat_mul_iff s.den s.pos ((s:ℝ)*x)]
  have eq : (s.den:ℝ)*((s:ℝ)*x)=(s.num:ℝ)*x := by
    rw [Rat.cast_def]
    have nz : (s.den:ℝ)≠0 := by exact_mod_cast s.den_nz
    field_simp
  rw [eq]
  exact int_mul_iff _ (by exact Rat.num_ne_zero.mpr hs) _

/-- Rational affine equivalence preserves the property that every word occurs
at arbitrarily late decimal positions. -/
theorem rich_rat_affine (x : ℝ) (s t : ℚ) (hs : s≠0) :
    PeriodicTargets.Rich ((s:ℝ)*x+t) ↔ PeriodicTargets.Rich x := by
  rw [←denseTails_iff_rich,←denseTails_iff_rich]
  let y := (s:ℝ)*x
  change DenseTails (y+t) ↔ DenseTails x
  rw [←nat_mul_iff t.den t.pos (y+t)]
  have eq : (t.den:ℝ)*(y+(t:ℝ))=(t.den:ℝ)*y+(t.num:ℝ) := by
    rw [mul_add,Rat.cast_def]
    have nz : (t.den:ℝ)≠0 := by exact_mod_cast t.den_nz
    field_simp
  rw [eq,integer_add,nat_mul_iff _ t.pos]
  exact rat_mul_iff s hs x

end DecimalBlocks.DecimalOrbit
